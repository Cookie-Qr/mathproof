import FrontierPrep
import Iteration.SeedProperties

namespace Iteration
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seed_headed : Headed seed := by
  intro x s hx
  have check : ∀ e ∈ entries, ((pos e.2.1).val,(e.2.1,0)) ∈ entries := by
    decide +kernel
  exact check (x.val,s) hx

theorem seed_shallow : ShallowLabels seed := by
  intro x s hx positive
  let p : Slot := (s.1,s.2-1)
  have ep : down p 1 = s := Prod.ext rfl (by simp [p,down]; omega)
  have h : seed x (down p 1) := ep.symm ▸ hx
  simpa only [ep] using (seed_label_bounds h).2.1

theorem seed_labels_separated : LabelsSeparated seed :=
  fun _ _ h k => seed_label_separation h k

theorem seed_frontier : Frontier seed 1 := by
  constructor
  intro v _ small
  have := v.property
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seed_first_label : Label seed (pos (C 1)) := by
  refine ⟨(1,0),?_⟩
  change ((pos (C 1)).val,(1,1)) ∈ entries
  decide +kernel

theorem seed_pending : ∃ c : P, 1 ≤ c.val ∧ Label seed c :=
  ⟨pos (C 1),by decide,seed_first_label⟩

theorem seed_start_inventory :
    Good seed ∧ Headed seed ∧ ShallowLabels seed ∧ LabelsSeparated seed ∧
      Frontier seed 1 ∧ (∃ c : P, 1 ≤ c.val ∧ Label seed c) :=
  ⟨seed_valid,seed_headed,seed_shallow,seed_labels_separated,seed_frontier,seed_pending⟩

end Iteration

#print axioms Iteration.seed_headed
#print axioms Iteration.seed_shallow
#print axioms Iteration.seed_labels_separated
#print axioms Iteration.seed_start_inventory

