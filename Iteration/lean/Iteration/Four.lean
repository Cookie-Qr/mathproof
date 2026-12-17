import Iteration.Finite
namespace Iteration
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def extra : List (Nat × Nat × Nat) :=
 [(3,1,10^40),
  (4,3,10^44),
  (1,3,7*10^44-10^40),
  (7,12,10^48),
  (3,4,4095*10^48-10^44),
  (6,9,2*10^55),
  (3,3,511*10^55),
  (4,1,10^64),
  (5,4,10^68),
  (1,4,15*10^68-10^64),
  (9,20,10^74),
  (4,5,(2^20-1)*10^74-10^68),
  (4,2,10^86),
  (6,8,10^90),
  (2,4,255*10^90-10^86)]
def full := table ++ extra
def list4 : List Entry := baseEntries ++ full.map fun (a,b,v) => (v*scale,(a,C b))
def board4 := toBoard list4
theorem good4 : Good board4 := by
  apply board_good <;> decide +kernel

theorem grows : Ext seed board4 := by
  intro x s h
  change (x.val,s) ∈ entries at h
  change (x.val,s) ∈ list4
  simp only [entries,list4,full,List.map_append,List.mem_append] at *
  exact h.imp_right Or.inl
theorem witness (a b v : Nat) (h : (a,b,v) ∈ full) :
    Jump board4 (pos a) (pos b) (pos (v*scale)) := by
  have check : ∀ t ∈ full,
      (max 1 t.1,(t.1,0)) ∈ baseEntries ∧
      (max 1 t.2.1,(t.2.1,0)) ∈ baseEntries ∧
      (max 1 (C t.2.1),(t.2.1,1)) ∈ baseEntries ∧
      max 1 (C t.2.1) = C t.2.1 ∧ max 1 (t.2.2*scale) = t.2.2*scale := by
    decide +kernel
  obtain ⟨ha,hb,hc,e,g⟩ := check (a,b,v) h
  refine ⟨(a,0),(b,0),pos (C b),List.mem_append_left _ ha,
    List.mem_append_left _ hb,List.mem_append_left _ hc,List.mem_append_right _ ?_⟩
  apply List.mem_map.mpr
  refine ⟨(a,b,v),h,?_⟩
  change (v*scale,(a,C b)) = (max 1 (v*scale),(a,0+max 1 (C b)))
  change max 1 (C b) = C b at e
  change max 1 (v*scale) = v*scale at g
  rw [e,g,Nat.zero_add]


theorem check_1_3 : Done board4 (pos 1) (pos 3) := by
  refine ⟨_,_,_,witness 1 3 (7*10^44-10^40) (by decide +kernel),
    witness 3 1 (10^40) (by decide +kernel),
    witness 4 3 (10^44) (by decide +kernel), ?_⟩
  decide +kernel

theorem check_3_4 : Done board4 (pos 3) (pos 4) := by
  refine ⟨_,_,_,witness 3 4 (4095*10^48-10^44) (by decide +kernel),
    witness 4 3 (10^44) (by decide +kernel),
    witness 7 12 (10^48) (by decide +kernel), ?_⟩
  decide +kernel

theorem check_3_3 : Done board4 (pos 3) (pos 3) := by
  refine ⟨_,_,_,witness 3 3 (511*10^55) (by decide +kernel),
    witness 3 3 (511*10^55) (by decide +kernel),
    witness 6 9 (2*10^55) (by decide +kernel), ?_⟩
  decide +kernel

theorem check_1_4 : Done board4 (pos 1) (pos 4) := by
  refine ⟨_,_,_,witness 1 4 (15*10^68-10^64) (by decide +kernel),
    witness 4 1 (10^64) (by decide +kernel),
    witness 5 4 (10^68) (by decide +kernel), ?_⟩
  decide +kernel

theorem check_4_5 : Done board4 (pos 4) (pos 5) := by
  refine ⟨_,_,_,witness 4 5 ((2^20-1)*10^74-10^68) (by decide +kernel),
    witness 5 4 (10^68) (by decide +kernel),
    witness 9 20 (10^74) (by decide +kernel), ?_⟩
  decide +kernel

theorem check_2_4 : Done board4 (pos 2) (pos 4) := by
  refine ⟨_,_,_,witness 2 4 (255*10^90-10^86) (by decide +kernel),
    witness 4 2 (10^86) (by decide +kernel),
    witness 6 8 (10^90) (by decide +kernel), ?_⟩
  decide +kernel

theorem cases4 (x : P) (h : x.val ≤ 4) :
    x=pos 1 ∨ x=pos 2 ∨ x=pos 3 ∨ x=pos 4 := by
  have p := x.property
  have : x.val=1 ∨ x.val=2 ∨ x.val=3 ∨ x.val=4 := by omega
  rcases this with h|h|h|h
  · exact Or.inl (Subtype.eq h)
  · exact Or.inr (Or.inl (Subtype.eq h))
  · exact Or.inr (Or.inr (Or.inl (Subtype.eq h)))
  · exact Or.inr (Or.inr (Or.inr (Subtype.eq h)))

theorem rectangle4 (a b : P) (ha : a.val ≤ 4) (hb : b.val ≤ 4) : Done board4 a b := by
  rcases cases4 a ha with rfl|rfl|rfl|rfl <;> rcases cases4 b hb with rfl|rfl|rfl|rfl
  · exact (liftDone grows seed_1_1)
  · exact (liftDone grows seed_1_2)
  · exact check_1_3
  · exact check_1_4
  · exact flipDone (liftDone grows seed_1_2)
  · exact (liftDone grows seed_2_2)
  · exact (liftDone grows seed_2_3)
  · exact check_2_4
  · exact flipDone check_1_3
  · exact flipDone (liftDone grows seed_2_3)
  · exact check_3_3
  · exact check_3_4
  · exact flipDone check_1_4
  · exact flipDone check_2_4
  · exact flipDone check_3_4
  · exact (liftDone grows seed_4_4)

theorem actual_function_four : ∃ f : P → P, (∀ x y, f x = f y → x = y) ∧
    ∀ a b : P, a.val ≤ 4 → b.val ≤ 4 → HoldsAt f a b := by
  obtain ⟨f,inj,h⟩ := complete_finite good4 (bounded_list list4)
  exact ⟨f,inj,fun a b ha hb => h a b (rectangle4 a b ha hb)⟩
end Iteration
