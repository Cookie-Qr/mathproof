import Iteration
import Arithmetic
import Necessary
import Geometry
import Complete
namespace Iteration

-- Existence of a concrete machine carrying the infinite construction.
def ConstructionGoal : Prop := ∃ S : Type, Nonempty (Machine S)

theorem conditional_answer (completion : ConstructionGoal) :
    ∃ f : P → P, Ratio f ∧ Function.Injective f := by
  obtain ⟨S,⟨M⟩⟩ := completion
  obtain ⟨f,eq,inj⟩ := machine_suffices M
  exact ⟨f,(exact_ratio f).mpr eq,fun {x y} => inj x y⟩

theorem checked_four : ∃ f : P → P, Function.Injective f ∧ ∀ a b : P,
    a.val ≤ 4 → b.val ≤ 4 →
    ((F f a b).val + (F f b a).val : ℚ) /
    (F f (add a b) (mul a b)).val = (2 : ℚ)^(a.val * b.val) - 1 := by
  obtain ⟨f,inj,h⟩ := actual_function_four
  refine ⟨f,fun {x y} => inj x y,?_⟩
  intro a b ha hb
  have hz : ((F f (add a b) (mul a b)).val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (denominator_positive f a b).ne'
  have he := h a b ha hb
  unfold HoldsAt q at he
  apply (div_eq_iff hz).mpr
  have hc := congrArg (fun t : ℕ => (t : ℚ)) he
  simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (Nat.pow_pos (by decide : 0<2)),
    Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using hc

#check checked_four
#print axioms checked_four
#print axioms complete_finite
#print axioms third_block
#print axioms fourth_block
#print axioms one_fixed_batch
#print axioms avoid_related
#check cannot_extend_python
#print axioms cannot_extend_python
#print axioms lower22
#print axioms diagonal
#print axioms unbounded
#print axioms no_period
#print axioms same_batch
#print axioms neighborhood
#print axioms residue
#print axioms select_batch
#print axioms binary_choice
#print axioms joint_choice
#print axioms old_marker_safe
#print axioms w_admissible
#print axioms fresh_output
#print axioms fresh_reverse
#print axioms joined_output
#print axioms round_history
#print axioms freeze
#print axioms next_frontier
#print axioms layer_advance
#print Ratio
#print Machine
#print ConstructionGoal
#check conditional_answer
#print axioms exact_ratio
#print axioms commute
#print axioms no_global_table_injection
#print axioms protected_slots
#print axioms seed_valid
#print axioms seed_1_1
#print axioms seed_1_2
#print axioms seed_2_3
#print axioms seed_1_5
#print axioms seed_5_6
#print axioms seed_2_2
#print axioms seed_4_4
#print axioms first_block
#print axioms second_block
#print axioms pair_unique
#print axioms same_coords
#print axioms two_parents
#print axioms large_marker
#print axioms affine_batch
#print axioms marked_nonsquare
#print axioms from_local
#print axioms machine_suffices
#print axioms conditional_answer
-- The prior reduction is retained to exhibit the interface of the construction.
theorem construction_goal_from_concrete_round (r : RoundExtension) : ConstructionGoal :=
  ⟨RoundState,machine_of_roundExtension r⟩

#check RoundExtension
#print axioms construction_goal_from_concrete_round

theorem construction_goal_complete : ConstructionGoal :=
  ⟨RoundState,machine_complete⟩

theorem original_problem : ∃ f : P → P, Ratio f ∧ Function.Injective f := original_complete

#print Ratio
#print F
#check original_problem
#print axioms construction_goal_complete
#print axioms original_problem
end Iteration





