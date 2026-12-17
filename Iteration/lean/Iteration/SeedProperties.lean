import Iteration.History
namespace Iteration

-- Finite arithmetic certificates for the exact seed from Seed.lean.
-- None of these checks assumes primality of the Mersenne factor in scale.
def SquareObstruction (n m : Nat) : Bool :=
  (List.range m).all fun k => decide ((k*k)%m ≠ n%m)

theorem squareObstruction_nonsquare {n m : Nat} (hm : 0 < m)
    (h : SquareObstruction n m = true) : ∀ x : Nat, n ≠ x^2 := by
  intro x hx
  have hb := List.all_eq_true.mp h _ (List.mem_range.mpr (Nat.mod_lt x hm))
  have he := of_decide_eq_true hb
  apply he
  rw [← Nat.mul_mod, hx, Nat.pow_succ, Nat.pow_one]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem scaled_table_nonsquare (a b v : Nat) (h : (a,b,v) ∈ table) :
    ∀ x : Nat, v*scale ≠ x^2 := by
  let checks : List Nat := [3,5,7,9,11]
  have check : table.all (fun t => checks.any fun m => SquareObstruction (t.2.2*scale) m) = true := by
    decide +kernel
  obtain ⟨m, hm, hbad⟩ := List.any_eq_true.mp (List.all_eq_true.mp check (a,b,v) h)
  have hp : 0 < m := by
    simp only [checks, List.mem_cons, List.not_mem_nil, or_false] at hm
    omega
  exact squareObstruction_nonsquare hp hbad

theorem base_label_nonsquare (i : Nat) : ∀ x : Nat, C i ≠ x^2 := by
  apply squareObstruction_nonsquare (m := 7) (by decide)
  have h4 : 4^i % 7 = 1 ∨ 4^i % 7 = 4 ∨ 4^i % 7 = 2 := by
    induction i with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ, Nat.mul_mod]
      rcases ih with h|h|h <;> rw [h] <;> decide
  have hc : C i % 7 = 6 ∨ C i % 7 = 3 ∨ C i % 7 = 5 := by
    unfold C
    rw [Nat.mul_mod]
    rcases h4 with h|h|h <;> rw [h] <;> decide
  unfold SquareObstruction
  rcases hc with h|h|h <;> simp only [h] <;> decide
theorem seed_label_origin {v : P} {s : Slot} (h : seed v (down s 1)) :
    (∃ i : Nat, i < 30 ∧ v.val = C (i+1) ∧ (down s 1).2 = 1) ∨
      ∃ a b w : Nat, (a,b,w) ∈ table ∧ v.val = w*scale ∧ (down s 1).2 = C b := by
  change (v.val,down s 1) ∈ baseEntries ++ table.map (fun (a,b,w) => (w*scale,(a,C b))) at h
  rcases List.mem_append.mp h with h|h
  · obtain ⟨i,hi,hs⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
    rcases hs with ⟨_,he⟩|⟨hv,he⟩
    · exact False.elim (by have e := congrArg Prod.snd he; simp [down] at e)
    · exact Or.inl ⟨i,List.mem_range.mp hi,hv,congrArg Prod.snd he⟩
  · obtain ⟨⟨a,b,w⟩,hw,e⟩ := List.mem_map.mp h
    exact Or.inr ⟨a,b,w,hw,(congrArg Prod.fst e).symm,(congrArg (fun u : Entry => u.2.2) e).symm⟩

theorem seed_label_nonsquare {v : P} (h : Label seed v) : ∀ x : Nat, v.val ≠ x^2 := by
  obtain ⟨s,hs⟩ := h
  rcases seed_label_origin hs with ⟨i,_,eqv,_⟩|⟨a,b,w,hw,eqv,_⟩
  · rw [eqv]
    exact base_label_nonsquare _
  · rw [eqv]
    exact scaled_table_nonsquare a b w hw

-- Values paired with their actual positive depth, with no free multiplier.
def seedLabelPairs : List (Nat × Nat) :=
  (List.range 30).map (fun i => (C (i+1),1)) ++
  table.map (fun (_,b,w) => (w*scale,C b))

theorem seed_label_pair_mem {v : P} {s : Slot} (h : seed v (down s 1)) :
    (v.val,(down s 1).2) ∈ seedLabelPairs := by
  rcases seed_label_origin h with ⟨i,hi,hv,hd⟩|⟨a,b,w,hw,hv,hd⟩
  · rw [hv,hd]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
  · rw [hv,hd]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(a,b,w),hw,rfl⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seed_label_bounds {v : P} {s : Slot} (h : seed v (down s 1)) :
    2 ∣ v.val ∧ 100*((down s 1).2+1) < v.val ∧ (down s 1).2 ≤ C 30 := by
  have check : ∀ p ∈ seedLabelPairs, 2 ∣ p.1 ∧ 100*(p.2+1) < p.1 ∧ p.2 ≤ C 30 := by
    decide +kernel
  exact check _ (seed_label_pair_mem h)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
theorem seed_label_separation {v w : P} (hv : Label seed v) (hw : Label seed w) :
    v = w ∨ 2*v.val ≤ w.val ∨ 2*w.val ≤ v.val := by
  let good (p r : Nat × Nat) : Bool := decide (p.1 = r.1 ∨ 2*p.1 ≤ r.1 ∨ 2*r.1 ≤ p.1)
  have check : seedLabelPairs.all (fun p => seedLabelPairs.all (good p)) = true := by
    decide +kernel
  obtain ⟨s,hs⟩ := hv
  obtain ⟨t,ht⟩ := hw
  have d := List.all_eq_true.mp (List.all_eq_true.mp check _ (seed_label_pair_mem hs)) _ (seed_label_pair_mem ht)
  change decide (v.val = w.val ∨ 2*v.val ≤ w.val ∨ 2*w.val ≤ v.val) = true at d
  exact (of_decide_eq_true d).imp_left Subtype.eq

set_option maxRecDepth 8000 in
set_option maxHeartbeats 5000000 in
set_option exponentiation.threshold 100000 in
theorem seed_special_large {a b w : Nat} (h : (a,b,w) ∈ table) :
    (C 30)^20 < w*scale := by
  have check : ∀ t ∈ table, (C 30)^20 < t.2.2*scale := by decide +kernel
  exact check (a,b,w) h

set_option maxRecDepth 8000 in
theorem seed_head_successor_large {i : Nat} (h : i < 30) :
    (i+3)^6 < C (i+1) := by
  exact (show ∀ j ∈ List.range 30, (j+3)^6 < C (j+1) by decide +kernel) _ (List.mem_range.mpr h)


end Iteration

