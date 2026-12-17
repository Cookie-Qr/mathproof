import Batch
import Iteration.Placement

namespace Iteration

inductive NumeratorReady (B : Board) (a b : P) : Nat → Nat → Prop
  | diagonal (same : a=b) : NumeratorReady B a b 1 0
  | forward {u : Nat} (U : P) (j : Jump B b a U) (eq : U.val=2*u) :
      NumeratorReady B a b 2 u

inductive ContinuationReady (B : Board) (a b : P) : Nat → Nat → Prop
  | single : ContinuationReady B a b 1 0
  | joined {y : Nat} (Y : P) (j : Jump B (mul a b) (add a b) Y)
      (eq : Y.val=2*y) :
      ContinuationReady B a b (q ((a.val+b.val)*(a.val*b.val))) y

theorem numerator_paid {B E : Board} {a b x w : P} {d u : Nat}
    (ext : Ext B E) (ready : NumeratorReady B a b d u)
    (jw : Jump E a b w) (jx : Jump E (add a b) (mul a b) x)
    (pay : 2*w.val+2*d*u=d*q (a.val*b.val)*x.val) : Done E a b := by
  cases ready with
  | diagonal same =>
    subst b
    refine ⟨w,w,x,jw,jw,jx,?_⟩
    simp only [one_mul, Nat.mul_zero, Nat.add_zero] at pay
    omega
  | forward U ju eq =>
    refine ⟨w,U,x,jw,liftJump ext ju,jx,?_⟩
    rw [eq]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
      calc
        2*(w.val+2*u) = 2*w.val+2*2*u := by ring
        _ = 2*q (a.val*b.val)*x.val := pay
        _ = 2*(q (a.val*b.val)*x.val) := by ring)

theorem continuation_paid {B E : Board} {a b x z : P} {g y : Nat}
    (ext : Ext B E) (ready : ContinuationReady B a b g y) (ng : g≠1)
    (jx : Jump E (add a b) (mul a b) x)
    (jz : Jump E (add (add a b) (mul a b)) (mul (add a b) (mul a b)) z)
    (pay : x.val+2*y=g*z.val) : Done E (add a b) (mul a b) := by
  cases ready with
  | single => exact False.elim (ng rfl)
  | joined Y jy eq =>
    exact ⟨x,Y,z,jx,liftJump ext jy,jz,by simpa only [eq] using pay⟩

def EmptySlot (B : Board) (s : Slot) : Prop := ∀ x, ¬ B x s

structure TicketSlots (B : Board) (a b : P) (g : Nat) (sx sw sz : Slot) : Prop where
  forX : ProtectedAddress B (add a b) (mul a b) sx
  forW : ProtectedAddress B a b sw
  forZ : g≠1 → ProtectedAddress B (add (add a b) (mul a b)) (mul (add a b) (mul a b)) sz
  emptyX : EmptySlot B sx
  emptyW : EmptySlot B sw
  emptyZ : g≠1 → EmptySlot B sz

theorem TicketSlots.distinct {B : Board} {a b : P} {g : Nat} {sx sw sz : Slot}
    (gb : Good B) (sep : LabelsSeparated B) (S : TicketSlots B a b g sx sw sz) :
    sx≠sw ∧ (g≠1 → sz≠sx ∧ sz≠sw) := by
  have ha := a.property
  have hb := b.property
  have hp := (mul a b).property
  refine ⟨?_,fun ng => ⟨?_,?_⟩⟩
  · intro e
    have h := congrArg Subtype.val (protected_address_inj gb sep S.forX (e ▸ S.forW)).1
    change a.val+b.val=a.val at h
    omega
  · intro e
    have h := congrArg Subtype.val (protected_address_inj gb sep (S.forZ ng) (e ▸ S.forX)).1
    change (a.val+b.val)+(mul a b).val=a.val+b.val at h
    omega
  · intro e
    have h := congrArg Subtype.val (protected_address_inj gb sep (S.forZ ng) (e ▸ S.forW)).1
    change (a.val+b.val)+(mul a b).val=a.val at h
    omega

theorem toBoard_append (l writes : List Entry) :
    toBoard (l++writes) = writeBoard (toBoard l) writes := by
  funext x s
  exact propext List.mem_append

theorem apply_fresh_writes {l writes : List Entry} {N : Nat}
    (good : Good (toBoard l)) (vals : (writes.map Prod.fst).Nodup)
    (slots : (writes.map Prod.snd).Nodup)
    (oldSmall : ∀ x s, toBoard l x s → x.val ≤ N)
    (newLarge : ∀ x ∈ writes, N < x.1)
    (slotsFree : ∀ x ∈ writes, EmptySlot (toBoard l) x.2) :
    Ext (toBoard l) (toBoard (l++writes)) ∧ Good (toBoard (l++writes)) := by
  rw [toBoard_append]
  refine ⟨write_ext,write_good good (board_good vals slots) ?_ ?_⟩
  · intro x s t hs ht
    exact Nat.not_lt_of_ge (oldSmall x s hs) (newLarge (x.val,t) ht)
  · intro x y s oldj newj
    exact slotsFree (y.val,s) newj x oldj

theorem choose_and_pay_ticket {l : List Entry} {a b : P}
    {g y d u N : Nat} {sx sw sz : Slot} {K : List Stamp}
    (good : Good (toBoard l)) (sep : LabelsSeparated (toBoard l))
    (small : ∀ x s, toBoard l x s → x.val ≤ N)
    -- W=F(a,b), so its depth controls the successor of b first.
    (ticket : Ticket b.val a.val g y d u sx.2 sw.2 K)
    (whereTo : TicketSlots (toBoard l) a b g sx sw sz)
    (nReady : NumeratorReady (toBoard l) a b d u)
    (cReady : ContinuationReady (toBoard l) a b g y) :
    ∃ writes : List Entry, ∃ Z X W : Nat,
      writes = (if g=1 then [(X,sx),(W,sw)] else [(Z,sz),(X,sx),(W,sw)]) ∧
      BatchResult a.val b.val g y d u sx.2 sw.2 N K Z X W ∧
      Ext (toBoard l) (toBoard (l++writes)) ∧ Good (toBoard (l++writes)) ∧
      Done (toBoard (l++writes)) a b ∧
        (g≠1 → Done (toBoard (l++writes)) (add a b) (mul a b)) := by
  obtain ⟨Z,X,W,res'⟩ := choose_ticket ticket N
  have res : BatchResult a.val b.val g y d u sx.2 sw.2 N K Z X W :=
    ⟨res'.right,by simpa only [Nat.mul_comm a.val b.val] using res'.left,
      res'.zOK,res'.xOK,res'.wOK,res'.zfree,res'.xfree,res'.wfree,res'.xw,res'.joined⟩
  let x : P := ⟨X, Nat.zero_lt_of_lt res.xOK.1⟩
  let w : P := ⟨W, Nat.zero_lt_of_lt res.wOK.1⟩
  let z : P := ⟨Z, Nat.zero_lt_of_lt res.zOK.1⟩
  have xw : X≠W := by have h := res.xw.gap; omega
  obtain ⟨slxw,slz⟩ := whereTo.distinct good sep
  have makeXW {writes : List Entry} (hx : (X,sx) ∈ writes) (hw : (W,sw) ∈ writes) :
      Jump (toBoard (l++writes)) (add a b) (mul a b) x ∧
        Jump (toBoard (l++writes)) a b w := by
    rw [toBoard_append]
    exact ⟨write_jump whereTo.forX hx,write_jump whereTo.forW hw⟩
  by_cases noJoin : g=1
  · let L : List Entry := [(X,sx),(W,sw)]
    obtain ⟨ex,gg⟩ := apply_fresh_writes (writes:=L) good
      (by simp [L,xw]) (by simp [L,slxw]) small
      (by
        rintro k hk
        simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl|rfl
        · exact res.xOK.1
        · exact res.wOK.1)
      (by
        rintro k hk
        simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl|rfl
        · exact whereTo.emptyX
        · exact whereTo.emptyW)
    obtain ⟨jx,jw⟩ := makeXW (writes:=L) (by simp [L]) (by simp [L])
    exact ⟨L,Z,X,W,by simp [L,noJoin],res,ex,gg,numerator_paid ex nReady jw jx res.left,
      fun ng => False.elim (ng noJoin)⟩
  · have sepZ := res.joined.resolve_left (fun h => noJoin h.1)
    have zx : Z≠X := by have h := sepZ.2.1.gap; omega
    have zw : Z≠W := by have h := sepZ.2.2.gap; omega
    have hz := slz noJoin
    let L : List Entry := [(Z,sz),(X,sx),(W,sw)]
    obtain ⟨ex,gg⟩ := apply_fresh_writes (writes:=L) good
      (by simp [L,zx,zw,xw]) (by simp [L,hz.1,hz.2,slxw]) small
      (by
        rintro k hk
        simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl|rfl|rfl
        · exact res.zOK.1
        · exact res.xOK.1
        · exact res.wOK.1)
      (by
        rintro k hk
        simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl|rfl|rfl
        · exact whereTo.emptyZ noJoin
        · exact whereTo.emptyX
        · exact whereTo.emptyW)
    obtain ⟨jx,jw⟩ := makeXW (writes:=L) (by simp [L]) (by simp [L])
    have jz : Jump (toBoard (l++L)) (add (add a b) (mul a b)) (mul (add a b) (mul a b)) z := by
      rw [toBoard_append]
      apply write_jump (whereTo.forZ noJoin)
      exact List.mem_cons_self
    exact ⟨L,Z,X,W,by simp [L,noJoin],res,ex,gg,numerator_paid ex nReady jw jx res.left,
      fun ng => continuation_paid ex cReady ng jx jz res.right⟩

end Iteration

#print axioms Iteration.choose_and_pay_ticket

