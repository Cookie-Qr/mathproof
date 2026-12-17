import HeadPreparation
import RoundPlan

namespace Iteration

theorem inputs_bounded_by_product {a b x : P} {M : Nat}
    (bound : a.val*b.val≤M) (q : x ∈ inputsFor (a,b)) : x.val≤(M+2)^2 := by
  have ha := a.property
  have hb := b.property
  have sum := prod_bound a.val b.val ha hb
  have sa : a.val≤M := (Nat.le_mul_of_pos_right _ hb).trans bound
  have sb : b.val≤M := (Nat.le_mul_of_pos_left _ ha).trans bound
  have sab : a.val+b.val≤M+1 := by omega
  have prod : (a.val+b.val)*(a.val*b.val) ≤ (M+1)*M := Nat.mul_le_mul sab bound
  simp only [inputsFor,List.mem_cons,List.not_mem_nil,or_false] at q
  rcases q with rfl|rfl|rfl|rfl|rfl|rfl
  · nlinarith
  · nlinarith
  · change a.val+b.val≤(M+2)^2
    nlinarith
  · change a.val*b.val≤(M+2)^2
    nlinarith
  · change (a.val+b.val)+(a.val*b.val)≤(M+2)^2
    nlinarith
  · change (a.val+b.val)*(a.val*b.val)≤(M+2)^2
    nlinarith

theorem anchor_product_bound {a b n : P} (activates : add a b=n ∨ mul a b=n) :
    (a.val+b.val)*(a.val*b.val)+2 ≤ (n.val+2)^3 := by
  have ha := a.property
  have hb := b.property
  rcases activates with hs|hp
  · have e : a.val+b.val=n.val := congrArg Subtype.val hs
    have p : a.val*b.val≤n.val^2 := by nlinarith
    rw [e]
    have bound := Nat.mul_le_mul_left n.val p
    nlinarith
  · have e : a.val*b.val=n.val := congrArg Subtype.val hp
    have s : a.val+b.val≤n.val+1 := by have := prod_bound a.val b.val ha hb; omega
    rw [e]
    have bound := Nat.mul_le_mul_right n.val s
    nlinarith [Nat.zero_le (n.val^3)]

-- In the sum/product-triggered structural part of a layer, every input
-- named by an ancestor (including either descendant jump) is within
-- the fixed numerical neighborhood of the triggering head.
theorem anchor_candidate_bound {a b n x y v : P}
    (act : add a b=n ∨ mul a b=n) (anc : Reaches x y (add a b) (mul a b))
    (input : v ∈ inputsFor (x,y)) : v.val≤(n.val+2)^6 := by
  let M := (a.val+b.val)*(a.val*b.val)
  have posM : 0<M := (mul (add a b) (mul a b)).property
  have dvdM : x.val*y.val∣M := anc.product_dvd
  have xyM := Nat.le_of_dvd posM dvdM
  have first := inputs_bounded_by_product xyM input
  have last : M+2≤(n.val+2)^3 := anchor_product_bound act
  have final := Nat.pow_le_pow_left last 2
  rw [←pow_mul] at final
  exact first.trans final

end Iteration

#print axioms Iteration.inputs_bounded_by_product
#print axioms Iteration.anchor_candidate_bound

