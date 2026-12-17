import StockCarry
import NewDeferrals

namespace Iteration

def WritesOnlyTo (B E : Board) (cells : List Slot) : Prop :=
  ∀ x s, E x s → ¬ B x s → s ∈ cells

theorem one_new_slot {l : List Entry} {v : P} {s : Slot} :
    WritesOnlyTo (toBoard l) (toBoard (l++[(v.val,s)])) [s] := by
  intro x t post old
  rw [toBoard_append] at post
  rcases post with p|p
  · exact False.elim (old p)
  · rw [(singleton_member p).2]
    exact List.mem_cons_self

theorem reverse_wait_lift {B E : Board} {a b : P} (e : Ext B E) :
    reverse_wait_value B a b → reverse_wait_value E a b := by
  rintro ⟨Y,read,big⟩
  exact ⟨Y,liftJump e read,big⟩

theorem insert_stock_deferral {B : Board} {cut : Nat} {c n a b : P}
    (S : StockBook) (layer : Layer B S.board cut c n) (sum : add a b=n)
    (productHead : S.board (mul a b) ((mul a b).val,0))
    (slotEmpty : EmptySlot S.board (deferralSlot c (a,b))) :
    ∃ E : StockBook,
      StockCarry S E ∧ Layer B E.board cut c n ∧ reverse_wait_value E.board a b ∧
      WritesOnlyTo S.board E.board [deferralSlot c (a,b)] := by
  let s := deferralSlot c (a,b)
  let floor := (2*(q (a.val*b.val)*q ((a.val+b.val)*(a.val*b.val))))^2
  have root : S.board (pos s.1) (s.1,0) := by
    change S.board (pos (mul a b).val) ((mul a b).val,0)
    rwa [canon_head]
  obtain ⟨Y,T,k,ext,stock,atS,big,above,_⟩ :=
    fill_stock_above_with_carry (s:=s) floor S.valid c.property root slotEmpty
  let E : StockBook := ⟨S.entries++[(Y.val,s)],T,S.marks++[k],stock⟩
  obtain ⟨t,nt,ct⟩ := layer.active
  have head : ProtectedAddress S.board (mul a b) (add a b) s :=
    ⟨((mul a b).val,0),t,c,productHead,sum.symm ▸ nt,ct,c.property,by simp [s,deferralSlot,down]⟩
  have exceed : c.val<Y.val := above _ _ ct
  exact ⟨E,ext,singleton_layer_grow layer stock.good (Or.inl exceed),
    ⟨Y,protected_address_jump ext.grow head atS,big⟩,one_new_slot⟩

theorem insert_deferral_list {B : Board} {cut : Nat} {c n : P}
    (S : StockBook) (layer : Layer B S.board cut c n) (L : List (P×P))
    (distinct : (L.map (deferralSlot c)).Nodup)
    (sums : ∀ p ∈ L, add p.1 p.2=n)
    (heads : ∀ p ∈ L, S.board (mul p.1 p.2) ((mul p.1 p.2).val,0))
    (empty : ∀ p ∈ L, EmptySlot S.board (deferralSlot c p)) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (∀ p ∈ L, reverse_wait_value E.board p.1 p.2) ∧
      WritesOnlyTo S.board E.board (L.map (deferralSlot c)) := by
  classical
  induction L generalizing S with
  | nil =>
    exact ⟨S,BoardCarry.refl,layer,by simp,fun _ _ h no => False.elim (no h)⟩
  | cons p ps ih =>
    have hp : p ∈ p::ps := List.mem_cons_self
    have d := List.nodup_cons.mp distinct
    obtain ⟨Q,e,LQ,pw,one⟩ := insert_stock_deferral S layer (sums p hp) (heads p hp) (empty p hp)
    have rest {u : P×P} (hu : u ∈ ps) : u ∈ p::ps := List.mem_cons_of_mem _ hu
    have free : ∀ u ∈ ps, EmptySlot Q.board (deferralSlot c u) := by
      intro u hu v h
      have occupied := one v _ h (empty u (rest hu) v)
      have eq : deferralSlot c u=deferralSlot c p := List.mem_singleton.mp occupied
      exact d.1 (eq ▸ List.mem_map.mpr ⟨u,hu,rfl⟩)
    obtain ⟨E,g,LE,pDone,all⟩ :=
      ih Q LQ d.2 (fun u hu => sums u (rest hu)) (fun u hu => e.grow (heads u (rest hu))) free
    refine ⟨E,e.trans g,LE,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact reverse_wait_lift g.grow pw
      · exact pDone u hu
    · intro x s h no
      by_cases now : Q.board x s
      · exact List.mem_cons.mpr (Or.inl (List.mem_singleton.mp (one x s now no)))
      · exact List.mem_cons_of_mem _ (all x s h now)

theorem sweep_new_deferrals {B : Board} {cut : Nat} {c n : P}
    (S : StockBook) (layer : Layer B S.board cut c n) (eligible : Rel2)
    (sym : SymmetricPairs eligible)
    (heads : ∀ p ∈ newDeferrals n eligible, S.board (mul p.1 p.2) ((mul p.1 p.2).val,0))
    (empty : ∀ p ∈ newDeferrals n eligible, EmptySlot S.board (deferralSlot c p)) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (∀ a b, add a b=n → eligible a b → reverse_wait_value E.board a b) ∧
      WritesOnlyTo S.board E.board ((newDeferrals n eligible).map (deferralSlot c)) := by
  obtain ⟨E,e,layer',records,writes⟩ := insert_deferral_list S layer (newDeferrals n eligible)
    (newDeferralSlots_nodup n c eligible) (fun _ h => (mem_newDeferrals.mp h).2.1) heads empty
  refine ⟨E,e,layer',?_,writes⟩
  intro a b sum h
  rcases newDeferrals_cover sym sum h with ordered|reversed
  · exact records (a,b) ordered
  · have rr := records (b,a) reversed
    have m : mul b a = mul a b := Subtype.eq (Nat.mul_comm _ _)
    have plus := add_input_comm b a
    obtain ⟨Y,read,big⟩ := rr
    exact ⟨Y,by simpa only [m,plus] using read,
      by simpa only [Nat.mul_comm b.val a.val,Nat.add_comm b.val a.val] using big⟩

end Iteration

#print axioms Iteration.sweep_new_deferrals

