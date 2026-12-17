import BirthBlock
import Reservations
import RoundOrder

namespace Iteration

def LabelValues (B : Board) : Prop :=
  ∀ v, Label B v → (2∣v.val) ∧ ∀ j : Nat, v.val≠j^2

theorem jump_is_label {B : Board} {a b v : P} (j : Jump B a b v) : Label B v := by
  obtain ⟨s,t,c,_,_,_,hv⟩ := j
  apply label_of_pos_slot hv
  change 0 < s.2+c.val
  exact Nat.add_pos_right _ c.property

theorem readable_numerator {B : Board} {a b U : P}
    (labels : LabelValues B) (j : Jump B b a U) :
    ∃ u, NumeratorReady B a b 2 u ∧ ∀ k : Nat, 2*u≠k^2 := by
  obtain ⟨⟨u,eq⟩,noSquare⟩ := labels _ (jump_is_label j)
  exact ⟨u,.forward U j eq,fun k h => noSquare k (eq.trans h)⟩

theorem ready_incoming {B : Board} {D : Rel2} {a b x y : P}
    (ready : ReadyFor D a b) (live : ∀ x y, D x y → Done B x y)
    (labels : LabelValues B) (incoming : OrientedParent x y b a) :
    ∃ u, NumeratorReady B a b 2 u ∧ ∀ k : Nat, 2*u≠k^2 := by
  have solved : Done B x y := live _ _ (ready x y (Or.inr incoming))
  obtain ⟨_,_,U,_,_,j,_⟩ := solved
  have jU : Jump B b a U := incoming.1 ▸ incoming.2 ▸ j
  exact readable_numerator labels jU

theorem open_diagonal_no_parent {D : Rel2} {a x y : P}
    (paid44 : D (pos 4) (pos 4)) (stillOpen : ¬ D a a) :
    ¬ OrientedParent x y a a := by
  intro h
  have e := same_coords x.val y.val x.property y.property
    (congrArg Subtype.val (h.1.trans h.2.symm))
  have hh := congrArg Subtype.val h.1
  change x.val+y.val=a.val at hh
  have ea : pos 4=a := by
    apply Subtype.eq
    change 4=a.val
    omega
  exact stillOpen (ea ▸ paid44)

theorem q_ge_three {n : Nat} (n2 : 2≤n) : 3≤q n := by
  unfold q
  have h := Nat.pow_le_pow_right (by decide : 0<2) n2
  change 4≤2^n at h
  omega

theorem q_diag_ge_five {a : P} (h : 2≤a.val) : 5≤q (a.val*a.val) := by
  have sq : 4≤a.val*a.val := Nat.mul_le_mul h h
  have g := Nat.pow_le_pow_right (by decide : 0<2) sq
  change 16 ≤ 2^(a.val*a.val) at g
  unfold q
  omega

theorem ready_diag_mode {B : Board} {D : Rel2} {a : P}
    (paid11 : D (pos 1) (pos 1)) (stillOpen : ¬ D a a) :
    NumeratorReady B a a 1 0 ∧ 5≤q (a.val*a.val) := by
  have not1 : a.val≠1 := by
    intro hv
    have eq : a=pos 1 := Subtype.eq hv
    subst a
    exact stillOpen paid11
  have ap := a.property
  exact ⟨.diagonal rfl,q_diag_ge_five (by omega)⟩

theorem off_diag_mode {a b : P} (dif : a≠b) : 3≤q (a.val*b.val) := by
  apply q_ge_three
  rcases lt_or_gt_of_ne (fun h => dif (Subtype.eq h)) with h|h
  · have ap := a.property
    have bp : 2≤b.val := by omega
    exact bp.trans (Nat.le_mul_of_pos_left _ ap)
  · have bp := b.property
    have ap : 2≤a.val := by omega
    exact ap.trans (Nat.le_mul_of_pos_right _ bp)

theorem smaller_link_before_block {B : Board} {a v c : P}
    (sep : LabelsSeparated B) (L : Link B a v) (labC : Label B c) (small : v.val<c.val) :
    2*v.val≤c.val := by
  obtain ⟨s,_,hs⟩ := L
  rcases sep v c ⟨s,hs⟩ labC with e|lt|gt
  · have p := congrArg Subtype.val e
    omega
  · exact lt
  · omega

theorem early_numerator_slot {B : Board} {a v c : P} {s : Slot}
    (sep : LabelsSeparated B) (L : Link B a v) (labC : Label B c)
    (small : v.val<c.val) (sd : 10*s.2<c.val) :
    (down s v.val).2<c.val := by
  have h := smaller_link_before_block sep L labC small
  change s.2+v.val<c.val
  omega

-- Individual reverse reservation for a newly deferred edge. It writes
-- exactly one marked label and records the concrete value required by
-- ContinuationReady.
theorem place_deferral {l : List Entry} {a b : P} {s : Slot} {N : Nat}
    (g : Good (toBoard l))
    (cap : ∀ x t, toBoard l x t → x.val≤N)
    (empty : EmptySlot (toBoard l) s)
    (address : ProtectedAddress (toBoard l) (mul a b) (add a b) s) (K : List Stamp) :
    ∃ Y : P, ∃ y : Nat,
      Y.val=2*y ∧ (∀ j : Nat, 2*y≠j^2) ∧
      (2*(q (a.val*b.val)*q ((a.val+b.val)*(a.val*b.val))))^2 < 2*y ∧
      LabelsOK N Y.val ∧ (∀ k ∈ K, ¬ k.r∣Y.val) ∧
      let E := toBoard (l++[(Y.val,s)])
      Good E ∧ Ext (toBoard l) E ∧
        ContinuationReady E a b (q ((a.val+b.val)*(a.val*b.val))) y := by
  let H := (2*(q (a.val*b.val)*q ((a.val+b.val)*(a.val*b.val))))^2
  obtain ⟨Y,veryLarge,free,ex,gg,res⟩ := singleton_fill (N:=max N H) g
    (fun x t p => (cap x t p).trans (Nat.le_max_left _ _)) empty K
  obtain ⟨y,eq⟩ := veryLarge.2.2.1
  have lesser : LabelsOK N Y.val := by
    obtain ⟨big,⟨e,r,he,hr,hm⟩,low⟩ := veryLarge
    exact ⟨(Nat.le_max_left N H).trans_lt big,
      ⟨e,r,(Nat.le_max_left N H).trans_lt he,(Nat.le_max_left N H).trans_lt hr,hm⟩,low⟩
  have big : H<Y.val := (Nat.le_max_right _ _).trans_lt veryLarge.1
  exact ⟨Y,y,eq,fun j h => marked_nonsquare lesser.2.1 j (eq.trans h),by simpa only [←eq] using big,
    lesser,free,gg,ex,.joined Y (protected_address_jump ex address res) eq⟩

end Iteration

#print axioms Iteration.ready_incoming
#print axioms Iteration.early_numerator_slot
#print axioms Iteration.place_deferral

