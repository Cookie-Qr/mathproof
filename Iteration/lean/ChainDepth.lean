import AddressFacts
import ProductDepth
import Bookkeeping

namespace Iteration

def pointInputs (p : P × P) : List P := [p.1,p.2,add p.1 p.2,mul p.1 p.2]

noncomputable def corePlanInputs (plan : Finset (P × P)) : List P := plan.toList.flatMap pointInputs

theorem pointInput_in_all {plan : Finset (P × P)} {a b v : P}
    (m : (a,b) ∈ plan) (h : v ∈ pointInputs (a,b)) : v ∈ corePlanInputs plan :=
  List.mem_flatMap.mpr ⟨(a,b),Finset.mem_toList.mpr m,h⟩

theorem Reaches.firstChild {a b x y : P} (h : Reaches a b x y) :
    SameChainPair a b x y ∨ Reaches (add a b) (mul a b) x y := by
  induction h with
  | here => exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  | next _ ih =>
    rcases ih with first|rest
    · exact Or.inr (Reaches.by_pair (Or.inl (chain_pair_child_eq first)))
    · exact Or.inr (.next rest)
  | swap _ ih => exact ih.imp SameChainPair.flip Reaches.swap

theorem product_anchor_next_heads {B : Board} {O : P → Prop} {a b : P}
    (iso : OrdinaryIsolated B O) (ordinary : O (mul a b)) {s t : Slot}
    (sumRow : B (add (add a b) (mul a b)) s)
    (productRow : B (mul (add a b) (mul a b)) t) : s.2=0 ∧ t.2=0 := by
  have sp := (add a b).property
  have pp := (mul a b).property
  have ap := a.property
  have bp := b.property
  constructor
  · by_contra hs
    have lx := label_of_pos_slot sumRow (by omega)
    have eq := iso a b (mul a b) (add (add a b) (mul a b)) ordinary lx
      (Or.inr rfl) (Or.inr (Or.inl rfl))
    have v := congrArg Subtype.val eq
    change (mul a b).val=(add a b).val+(mul a b).val at v
    omega
  · by_contra ht
    have lx := label_of_pos_slot productRow (by omega)
    have eq := iso a b (mul a b) (mul (add a b) (mul a b)) ordinary lx
      (Or.inr rfl) (Or.inr (Or.inr rfl))
    have v := congrArg Subtype.val eq
    change (mul a b).val=(a.val+b.val)*(mul a b).val at v
    have lg := Nat.mul_lt_mul_of_pos_right (show 1<a.val+b.val by omega) pp
    rw [Nat.one_mul] at lg
    omega

theorem sum_anchor_next_heads {B : Board} {O : P → Prop} {a b : P}
    (iso : OrdinaryIsolated B O) (large : ∀ x, O x → 6<x.val)
    (ordinary : O (add a b)) {s t : Slot}
    (sumRow : B (add (add a b) (mul a b)) s)
    (productRow : B (mul (add a b) (mul a b)) t) : s.2=0 ∧ t.2=0 := by
  have sp := (add a b).property
  have pp := prod_bound a.val b.val a.property b.property
  have ll := large _ ordinary
  change 6<a.val+b.val at ll
  constructor
  · by_contra hs
    have lx := label_of_pos_slot sumRow (by omega)
    have eq := iso a b (add a b) (add (add a b) (mul a b)) ordinary lx
      (Or.inl rfl) (Or.inr (Or.inl rfl))
    have v := congrArg Subtype.val eq
    change a.val+b.val=(a.val+b.val)+(a.val*b.val) at v
    omega
  · by_contra ht
    have lx := label_of_pos_slot productRow (by omega)
    have eq := iso a b (add a b) (mul (add a b) (mul a b)) ordinary lx
      (Or.inl rfl) (Or.inr (Or.inr rfl))
    have v := congrArg Subtype.val eq
    change (add a b).val=(add a b).val*(a.val*b.val) at v
    have lg := Nat.mul_lt_mul_of_pos_left (show 1<a.val*b.val by omega) sp
    rw [Nat.mul_one] at lg
    omega

theorem ordinary_product_ancestor_local_inputs {S : RoundState}
    (kept : Ext seed (toBoard S.entries)) {a b x y w v : P} {s : Slot} {c : Nat}
    (anc : Reaches x y a b) (pOrd : S.clock.ordinary (mul a b))
    (link : Link (toBoard S.entries) (mul a b) v) (block : v.val≤c)
    (required : w ∈ pointInputs (x,y)) (placed : toBoard S.entries w s) :
    s.2+1<c := by
  have boundC : 1<c := by
    obtain ⟨r,_,hv⟩ := link
    have t := S.depth v (down r 1) hv (by simp [down])
    change 100*(r.2+1+1)<v.val at t
    omega
  simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at required
  rcases required with rfl|rfl|rfl|rfl
  · have h := ordinary_product_divisor_is_shallow kept pOrd link block placed anc.coordinates_dvd.1
    omega
  · have h := ordinary_product_divisor_is_shallow kept pOrd link block placed anc.coordinates_dvd.2
    omega
  · rcases anc.firstChild with h|h
    · have eq := (chain_pair_child_eq h).1
      rw [eq] at placed
      have z := ordinary_product_has_head_sum S.geometricIsolation S.ordinaryMin pOrd placed
      omega
    · have d := ordinary_product_divisor_is_shallow kept pOrd link block placed h.coordinates_dvd.1
      omega
  · rcases anc.firstChild with h|h
    · have eq := (chain_pair_child_eq h).2
      rw [eq] at placed
      have d := ordinary_product_divisor_is_shallow kept pOrd link block placed (dvd_refl _)
      omega
    · have d := ordinary_product_divisor_is_shallow kept pOrd link block placed h.coordinates_dvd.2
      omega

end Iteration

#print axioms Iteration.Reaches.firstChild
#print axioms Iteration.ordinary_product_ancestor_local_inputs

