import Iteration.InitialBlocks
namespace Iteration

-- Every finite consistent partial board has a total injective realization.
-- This does not ensure any further equations after the board has been completed.
def code (s : Slot) := (s.1+s.2)*(s.1+s.2)+s.1

theorem code_lt {s t : Slot} (h : s.1+s.2<t.1+t.2) : code s < code t := by
  let m := s.1+s.2
  let n := t.1+t.2
  have le : m+1 ≤ n := h
  have e := Nat.mul_le_mul le le
  rw [Nat.mul_succ,Nat.succ_mul] at e
  change m*m+s.1 < n*n+t.1
  have : s.1 ≤ m := Nat.le_add_right _ _
  omega

theorem code_inj {s t : Slot} (e : code s = code t) : s = t := by
  have eq : s.1+s.2=t.1+t.2 := by
    have n1 := mt (@code_lt s t) (Nat.not_lt.mpr (Nat.le_of_eq e.symm))
    have n2 := mt (@code_lt t s) (Nat.not_lt.mpr (Nat.le_of_eq e))
    omega
  unfold code at e
  rw [eq] at e
  apply Prod.ext <;> omega

def Bounded (B : Board) := ∃ m : Nat, ∀ x s, B x s → x.val ≤ m

theorem bounded_list (l : List Entry) : Bounded (toBoard l) := by
  induction l with
  | nil => exact ⟨0,by intro x s h; cases h⟩
  | cons a l ih =>
    obtain ⟨m,hm⟩ := ih
    refine ⟨max m a.1,?_⟩
    intro x s h
    rcases List.mem_cons.mp h with eq | h
    · rw [← show x.val = a.1 from congrArg Prod.fst eq]; omega
    · exact Nat.le_trans (hm x s h) (Nat.le_max_left _ _)

def HoldsAt (f : P → P) (a b : P) : Prop :=
  (F f a b).val + (F f b a).val = q (a.val*b.val) * (F f (add a b) (mul a b)).val

theorem complete_finite {B : Board} (g : Good B) (bd : Bounded B) :
    ∃ f : P → P, (∀ x y, f x = f y → x = y) ∧ ∀ a b, Done B a b → HoldsAt f a b := by
  classical
  obtain ⟨m,hm⟩ := bd
  let v (s : Slot) : P :=
    if h : ∃ x, B x s then Classical.choose h else ⟨m+code s+1, by omega⟩
  have fixed {x s} (hx : B x s) : v s = x := by
    have h : ∃ y, B y s := ⟨x,hx⟩
    unfold v
    rw [dif_pos h]
    exact g.disjoint (Classical.choose_spec h) hx
  have vi {s t} (e : v s = v t) : s = t := by
    unfold v at e
    split at e <;> split at e
    · rename_i h k
      have h1 := Classical.choose_spec h
      rw [e] at h1
      exact g.unique h1 (Classical.choose_spec k)
    · rename_i h k
      have w := hm _ _ (Classical.choose_spec h)
      rw [e] at w
      simp at w; omega
    · rename_i h k
      have w := hm _ _ (Classical.choose_spec k)
      rw [← e] at w
      simp at w; omega
    · apply code_inj
      simpa using congrArg Subtype.val e
  let f (x : P) := if h : ∃ s, v s = x then v (down (Classical.choose h) 1) else x
  have step (s : Slot) : f (v s) = v (down s 1) := by
    have h : ∃ t, v t = v s := ⟨s,rfl⟩
    unfold f
    rw [dif_pos h,vi (Classical.choose_spec h)]
  have walk (s k) : iter f (v s) k = v (down s k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iter,ih,step]; rfl
  have read {a b x} (j : Jump B a b x) : F f a b = x := by
    obtain ⟨s,t,w,ha,hb,hw,hx⟩ := j
    unfold F
    rw [← fixed ha,← fixed hb,step,fixed hw,walk,fixed hx]
  refine ⟨f,?_,?_⟩
  · intro x y e
    by_cases hx : ∃ s, v s = x
    · obtain ⟨s,rfl⟩ := hx
      rw [step] at e
      by_cases hy : ∃ t, v t = y
      · obtain ⟨t,rfl⟩ := hy
        rw [step] at e
        have : s=t := by simpa [down,Prod.ext_iff] using vi e
        rw [this]
      · unfold f at e; rw [dif_neg hy] at e
        exact False.elim (hy ⟨_,e⟩)
    · unfold f at e; rw [dif_neg hx] at e
      split at e
      · exact False.elim (hx ⟨_,e.symm⟩)
      · exact e
  · intro a b d
    obtain ⟨u,w,z,hu,hw,hz,eq⟩ := d
    unfold HoldsAt
    rw [read hu,read hw,read hz,eq]
end Iteration

