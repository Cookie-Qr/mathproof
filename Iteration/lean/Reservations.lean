import Iteration.Placement
import Arithmetic

namespace Iteration

-- Roles of persistent, prescribed cells. Filler is outside the protected
-- future region; a root's free first numerator is staged locally.
def OrientedParent (a b x y : P) : Prop := add a b = x ∧ mul a b = y

inductive Prescribed (D Wait : Rel2) (x y : P) : Prop where
  | numerator : D x y → Prescribed D Wait x y
  | output (a b : P) : OrientedParent a b x y → D a b → Prescribed D Wait x y
  | reverse (a b : P) : OrientedParent a b y x → Wait a b → Prescribed D Wait x y

def SymmetricPairs (D : Rel2) : Prop := ∀ a b, D a b → D b a

theorem oriented_parent_unique {a b c d x y : P}
    (h : OrientedParent a b x y) (k : OrientedParent c d x y) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  obtain ⟨hs,hp⟩ := h
  obtain ⟨ks,kp⟩ := k
  have es := congrArg Subtype.val (hs.trans ks.symm)
  have ep := congrArg Subtype.val (hp.trans kp.symm)
  exact (pair_unique _ _ _ _ es ep).imp
    (fun ⟨p,q⟩ => ⟨Subtype.eq p,Subtype.eq q⟩)
    (fun ⟨p,q⟩ => ⟨Subtype.eq p,Subtype.eq q⟩)

theorem oriented_fact {D : Rel2} (sym : SymmetricPairs D) {a b c d x y : P}
    (h : OrientedParent a b x y) (k : OrientedParent c d x y)
    (p : D c d) : D a b := by
  rcases oriented_parent_unique h k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact sym _ _ p

theorem opposed_parents_paid {D : Rel2} (sym : SymmetricPairs D)
    (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    {a b c d x y : P} (h : OrientedParent a b x y)
    (k : OrientedParent c d y x) : D x y := by
  obtain ⟨hs,hp⟩ := h
  obtain ⟨ks,kp⟩ := k
  have as : a.val+b.val=x.val := congrArg Subtype.val hs
  have ap : a.val*b.val=y.val := congrArg Subtype.val hp
  have cs : c.val+d.val=y.val := congrArg Subtype.val ks
  have cp : c.val*d.val=x.val := congrArg Subtype.val kp
  rcases Nat.lt_trichotomy x.val y.val with lt|eq|gt
  · have e := two_parents a.val b.val c.val d.val a.property b.property
      (as.trans cp.symm) (ap.trans cs.symm) (by omega)
    have hx : x = pos 5 := Subtype.eq (by change x.val = 5; omega)
    have hy : y = pos 6 := Subtype.eq (by change y.val = 6; omega)
    rwa [hx,hy]
  · have e := same_coords a.val b.val a.property b.property (by omega)
    have hx : x = pos 4 := Subtype.eq (by change x.val = 4; omega)
    have hy : y = pos 4 := Subtype.eq (by change y.val = 4; omega)
    rwa [hx,hy]
  · have e := two_parents c.val d.val a.val b.val c.property d.property
      (cs.trans ap.symm) (cp.trans as.symm) (by omega)
    have hx : x = pos 6 := Subtype.eq (by change x.val = 6; omega)
    have hy : y = pos 5 := Subtype.eq (by change y.val = 5; omega)
    rw [hx,hy]
    exact sym _ _ p56

-- An unpaid parent's output cannot be a pre-existing persistent prescription.
theorem fresh_prescribed_output {Old : P → Prop} {D Wait : Rel2}
    (H : History Old D Wait) (sym : SymmetricPairs D)
    (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    {a b : P} (openP : ¬ D a b) :
    ¬ Prescribed D Wait (add a b) (mul a b) := by
  have openChild : ¬ child D a b := fun p => openP (H.back a b p)
  have h : OrientedParent a b (add a b) (mul a b) := ⟨rfl,rfl⟩
  intro res
  cases res with
  | numerator p => exact openChild p
  | output c d k p => exact openP (oriented_fact sym h k p)
  | reverse c d k _ => exact openChild (opposed_parents_paid sym p56 p44 h k)

-- When creating a wait, the reverse of its child has no earlier prescription.
theorem fresh_prescribed_reverse {Old : P → Prop} {D Wait : Rel2}
    (H : History Old D Wait) (sym : SymmetricPairs D) (symW : SymmetricPairs Wait)
    (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    {a b : P} (openP : ¬ D a b) (notWaiting : ¬ Wait a b) :
    ¬ Prescribed D Wait (mul a b) (add a b) := by
  have openChild : ¬ child D a b := fun p => openP (H.back a b p)
  have h : OrientedParent a b (add a b) (mul a b) := ⟨rfl,rfl⟩
  intro res
  cases res with
  | numerator p => exact openChild (sym _ _ p)
  | output c d k _ => exact openChild (opposed_parents_paid sym p56 p44 h k)
  | reverse c d k p => exact notWaiting (oriented_fact symW h k p)

theorem fresh_prescribed_root {D Wait : Rel2} {x y : P}
    (openP : ¬ D x y)
    (forward : ∀ a b, ¬ OrientedParent a b x y)
    (backward : ∀ a b, ¬ OrientedParent a b y x) :
    ¬ Prescribed D Wait x y := by
  intro res
  cases res with
  | numerator p => exact openP p
  | output a b h _ => exact forward a b h
  | reverse a b h _ => exact backward a b h

def ProtectedReservations (B : Board) (cut : Nat) (D Wait : Rel2) : Prop :=
  ∀ v cell, B v cell → cut ≤ cell.2 →
    ∃ a b, ProtectedAddress B a b cell ∧ Prescribed D Wait a b

theorem empty_unprescribed_address {B : Board} {cut : Nat} {D Wait : Rel2}
    (good : Good B) (sep : LabelsSeparated B)
    (reserve : ProtectedReservations B cut D Wait) {x y : P} {cell : Slot}
    (addr : ProtectedAddress B x y cell) (future : cut ≤ cell.2)
    (unprescribed : ¬ Prescribed D Wait x y) :
    ∀ v, ¬ B v cell := by
  intro v used
  obtain ⟨a,b,old,claimed⟩ := reserve v cell used future
  obtain ⟨rfl,rfl⟩ := protected_address_inj good sep addr old
  exact unprescribed claimed

-- A wait is only ever created upon seeing its sum. This is kept separately
-- from History, whose fields by themselves do not imply the converse of rev.
def WaitSeen (Old : P → Prop) (Wait : Rel2) : Prop :=
  ∀ a b, Wait a b → Old (add a b)

theorem wait_fresh_at_new_sum {Old : P → Prop} {Wait : Rel2}
    (seen : WaitSeen Old Wait) {a b n : P}
    (active : add a b = n) (fresh : ¬ Old n) : ¬ Wait a b := by
  intro h
  exact fresh (active ▸ seen a b h)

theorem wait_seen_after_round {Old : P → Prop} {D' Wait New : Rel2} {n : P}
    (old : WaitSeen Old Wait) (new : ∀ a b, New a b → add a b = n) :
    WaitSeen (Seen Old n) (Remaining D' Wait New) := by
  intro a b h
  exact h.1.elim (fun w => Or.inl (old a b w)) (fun w => Or.inr (new a b w))

theorem promote_prescribed {Old plain : P → Prop} {D D' Wait New : Rel2} {n : P}
    (round : Round Old D Wait n D' New plain) (sym : SymmetricPairs D')
    {x y : P} (old : Prescribed D Wait x y) :
    Prescribed D' (Remaining D' Wait New) x y := by
  classical
  cases old with
  | numerator p => exact .numerator (round.keep _ _ p)
  | output a b h p => exact .output a b h (round.keep _ _ p)
  | reverse a b h w =>
    by_cases paid : D' a b
    · have p : child D' a b := round.join a b (Or.inl w) paid
      have px := sym _ _ p
      exact .numerator (show D' x y from h.2 ▸ h.1 ▸ px)
    · exact .reverse a b h ⟨Or.inl w,paid⟩

theorem lift_protected_address {B E : Board} (e : Ext B E)
    {a b : P} {cell : Slot} (h : ProtectedAddress B a b cell) :
    ProtectedAddress E a b cell := by
  obtain ⟨sx,sy,v,p,q,r,small,eq⟩ := h
  exact ⟨sx,sy,v,e p,e q,e r,small,eq⟩

theorem grow_protected_reservations {B E : Board} {cut cut' : Nat} {D W F V : Rel2}
    (e : Ext B E) (le : cut ≤ cut') (old : ProtectedReservations B cut D W)
    (promote : ∀ a b, Prescribed D W a b → Prescribed F V a b)
    (added : ∀ v cell, E v cell → ¬ B v cell → cut' ≤ cell.2 →
      ∃ a b, ProtectedAddress E a b cell ∧ Prescribed F V a b) :
    ProtectedReservations E cut' F V := by
  classical
  intro v cell pos deep
  by_cases h : B v cell
  · obtain ⟨a,b,addr,role⟩ := old v cell h (Nat.le_trans le deep)
    exact ⟨a,b,lift_protected_address e addr,promote a b role⟩
  · exact added v cell pos h deep


end Iteration

#print axioms Iteration.opposed_parents_paid
#print axioms Iteration.fresh_prescribed_output
#print axioms Iteration.fresh_prescribed_reverse
#print axioms Iteration.empty_unprescribed_address
#print axioms Iteration.wait_seen_after_round
#print axioms Iteration.promote_prescribed
#print axioms Iteration.grow_protected_reservations


namespace Iteration

def seedPaidList : List (Nat × Nat) :=
  [(1,1),(1,2),(2,1),(2,3),(3,2),(1,5),(5,1),(5,6),(6,5),(2,2),(4,4)]
def SeedPaid : Rel2 := fun a b => (a.val,b.val) ∈ seedPaidList
def SeedNoWait : Rel2 := fun _ _ => False

theorem seed_paid_symmetric : SymmetricPairs SeedPaid := by
  intro a b h
  simp only [SeedPaid,seedPaidList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|
    ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [SeedPaid,seedPaidList,ha,hb]

theorem seed_paid_done {a b : P} (h : SeedPaid a b) : Done seed a b := by
  have verify (u v : Nat) (h : (u,v) ∈ seedPaidList) : Done seed (pos u) (pos v) := by
    simp only [seedPaidList,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact seed_1_1
    · exact seed_1_2
    · exact flipDone seed_1_2
    · exact seed_2_3
    · exact flipDone seed_2_3
    · exact seed_1_5
    · exact flipDone seed_1_5
    · exact seed_5_6
    · exact flipDone seed_5_6
    · exact seed_2_2
    · exact seed_4_4
  have ea : pos a.val = a := Subtype.eq (Nat.max_eq_right a.property)
  have eb : pos b.val = b := Subtype.eq (Nat.max_eq_right b.property)
  simpa only [ea,eb] using verify a.val b.val h

theorem seed_paid_back {a b : P} (h : child SeedPaid a b) : SeedPaid a b := by
  change (a.val+b.val,a.val*b.val) ∈ seedPaidList at h
  have bound : ∀ p ∈ seedPaidList, p.1 ≤ 6 := by decide +kernel
  have small := bound _ h
  have checks : (List.range 7).all (fun x => (List.range 7).all (fun y =>
    decide (0 < x → 0 < y → (x+y,x*y) ∈ seedPaidList → (x,y) ∈ seedPaidList))) = true := by
    decide +kernel
  have aa : a.val ∈ List.range 7 := List.mem_range.mpr (by omega)
  have bb : b.val ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hh := List.all_eq_true.mp (List.all_eq_true.mp checks a.val aa) b.val bb
  exact of_decide_eq_true hh a.property b.property h

theorem seed_history : History (fun _ => False) SeedPaid SeedNoWait := by
  refine ⟨fun _ _ h _ => h.elim,fun _ _ h => h.elim,fun _ _ h => h.elim,
    fun _ _ h => seed_paid_back h,fun _ _ h => h.elim,fun _ _ h => h.elim⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seed_table_reservation (a b w : Nat) (row : (a,b,w) ∈ table) :
    ProtectedAddress seed (pos a) (pos b) (a,C b) ∧
      Prescribed SeedPaid SeedNoWait (pos a) (pos b) := by
  have size : ∀ t ∈ table, 0 < t.1 ∧ 0 < t.2.1 := by decide +kernel
  obtain ⟨ha,hb⟩ := size (a,b,w) row
  have ha' : (pos a).val = a := Nat.max_eq_right ha
  have hb' : (pos b).val = b := Nat.max_eq_right hb
  have hc : 0 < C b := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
  have hc' : (pos (C b)).val = C b := Nat.max_eq_right hc
  have roots : ∀ t ∈ table, (t.1,(t.1,0)) ∈ baseEntries ∧
      (t.2.1,(t.2.1,0)) ∈ baseEntries ∧ (C t.2.1,(t.2.1,1)) ∈ baseEntries := by
    decide +kernel
  obtain ⟨ax,bx,cv⟩ := roots (a,b,w) row
  refine ⟨⟨(a,0),(b,0),pos (C b),?_,?_,?_,?_,?_⟩,?_⟩
  · exact List.mem_append_left _ (ha'.symm ▸ ax)
  · exact List.mem_append_left _ (hb'.symm ▸ bx)
  · exact List.mem_append_left _ (hc'.symm ▸ cv)
  · simpa only [hc'] using hc
  · simp [down,hc']
  have check : ∀ t ∈ table, (t.1,t.2.1) ∈ seedPaidList ∨
      (t.1,t.2.1)=(11,30) ∨ (t.1,t.2.1)=(8,16) := by decide +kernel
  rcases check (a,b,w) row with h|h|h
  · exact .numerator (show ((pos a).val,(pos b).val) ∈ seedPaidList by simpa only [ha',hb'] using h)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .output (pos 5) (pos 6) (by unfold OrientedParent; decide) (by unfold SeedPaid; decide)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact .output (pos 4) (pos 4) (by unfold OrientedParent; decide) (by unfold SeedPaid; decide)

theorem seed_protected_reservations :
    ProtectedReservations seed 2 SeedPaid SeedNoWait := by
  intro v cell hv deep
  change (v.val,cell) ∈ baseEntries ++ table.map (fun (a,b,w) => (w*scale,(a,C b))) at hv
  rcases List.mem_append.mp hv with h|h
  · obtain ⟨i,_,hs⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    rcases hs with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact False.elim (by omega)
  · obtain ⟨⟨a,b,w⟩,hw,eq⟩ := List.mem_map.mp h
    obtain rfl := congrArg Prod.snd eq
    exact ⟨pos a,pos b,seed_table_reservation a b w hw⟩

end Iteration

#print axioms Iteration.seed_history
#print axioms Iteration.seed_paid_done
#print axioms Iteration.seed_protected_reservations
