import Iteration
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
namespace Iteration

theorem diagonal {f} (h : Solves f) (x : P) :
    q (x.val*x.val) ∣ (F f x x).val := by
  have p : 0 < x.val*x.val := Nat.mul_pos x.property x.property
  have co : (q (x.val*x.val)).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    generalize x.val*x.val = k at *
    cases k with
    | zero => omega
    | succ n =>
      refine ⟨2^n-1,?_⟩
      have : 0 < 2^n := Nat.pow_pos (by decide)
      unfold q
      rw [pow_succ]
      omega
  apply co.dvd_of_dvd_mul_left
  rw [two_mul,h x x]
  exact dvd_mul_right _ _

theorem lower22 {f} (h : Solves f) : 983025 ≤ (F f (pos 2) (pos 2)).val := by
  have h2 := h (pos 2) (pos 2)
  have h4 := h (pos 4) (pos 4)
  change (F f (pos 2) (pos 2)).val + (F f (pos 2) (pos 2)).val =
      15 * (F f (pos 4) (pos 4)).val at h2
  change (F f (pos 4) (pos 4)).val + (F f (pos 4) (pos 4)).val =
      65535 * (F f (pos 8) (pos 16)).val at h4
  have := (F f (pos 8) (pos 16)).property
  have d : 983025 ∣ (F f (pos 2) (pos 2)).val := by
    apply Nat.Coprime.dvd_of_dvd_mul_left (m := 4) (by decide)
    exact ⟨(F f (pos 8) (pos 16)).val,by omega⟩
  exact Nat.le_of_dvd (F f (pos 2) (pos 2)).property d

-- Three of the Python search's assignments already rule out any extension.
theorem cannot_extend_python {f : P → P} (a : f (pos 2) = pos 3)
    (b : f (pos 3) = pos 6) (c : f (pos 6) = pos 15) : ¬ Solves f := by
  intro h
  have e : F f (pos 2) (pos 2) = pos 15 := by
    unfold F
    rw [a]
    change f (f (f (pos 2))) = _
    rw [a,b,c]
  have k := lower22 h
  rw [e] at k
  exact (by decide : ¬ 983025 ≤ (pos 15).val) k

theorem no_fixed_one {f} (h : Solves f) : f (pos 1) ≠ pos 1 := by
  intro e
  have a := h (pos 1) (pos 1)
  unfold F at a
  rw [e,show mul (pos 1) (pos 1) = pos 1 from rfl,e] at a
  change (f (pos 1)).val + (f (pos 1)).val = 1 * (f (pos 2)).val at a
  rw [e] at a
  have eq : f (pos 2) = pos 2 := by
    apply Subtype.eq
    change 1+1=1*(f (pos 2)).val at a
    change _ = 2
    omega
  have b := lower22 h
  unfold F at b
  rw [eq] at b
  change 983025 ≤ (f (f (pos 2))).val at b
  rw [eq,eq] at b
  exact (by decide : ¬ 983025 ≤ (pos 2).val) b

theorem diagonal_growth {f} (h : Solves f) (x : P) (hx : 2 ≤ x.val) :
    x.val < (F f x x).val := by
  have hi : x.val+1 ≤ x.val*x.val := by nlinarith
  have p := Nat.lt_two_pow_self (n := x.val*x.val)
  have d := Nat.le_of_dvd (F f x x).property (diagonal h x)
  unfold q at d
  omega

theorem unbounded {f} (h : Solves f) (x : P) (N : ℕ) :
    ∃ k, N < (iter f x k).val := by
  induction N with
  | zero => exact ⟨0,x.property⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    let y := iter f x k
    change n < y.val at hk
    by_cases e : y.val = 1
    · have he : y = pos 1 := Subtype.eq e
      have hn := no_fixed_one h
      have hg : (f y).val ≠ 1 := fun p => hn ((congrArg f he.symm).trans (Subtype.eq p))
      have hp := (f y).property
      exact ⟨k+1,show n+1 < (f y).val by omega⟩
    · have d := diagonal_growth h y (by omega)
      refine ⟨k+(f y).val,?_⟩
      rw [← iter_add]
      exact show n+1 < (F f y y).val by omega

theorem no_period {f} (h : Solves f) (x : P) {p : ℕ} (hp : 0 < p) :
    iter f x p ≠ x := by
  intro e
  have periodic (n : ℕ) : iter f x (p*n) = x := by
    induction n with
    | zero => rw [Nat.mul_zero]; rfl
    | succ n ih => rw [Nat.mul_succ,← iter_add,ih,e]
  have bound (n : ℕ) : ∃ M : ℕ, ∀ i, i ≤ n → (iter f x i).val ≤ M := by
    induction n with
    | zero => exact ⟨x.val,by intro i hi; have : i=0 := (by omega); subst i; exact Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨M,b⟩ := ih
      refine ⟨max M (iter f x (n+1)).val,?_⟩
      intro i hi
      by_cases he : i=n+1
      · subst i; exact Nat.le_max_right _ _
      · exact Nat.le_trans (b i (by omega)) (Nat.le_max_left _ _)
  obtain ⟨M,b⟩ := bound p
  obtain ⟨k,hk⟩ := unbounded h x M
  have r := b (k%p) (Nat.mod_lt k hp).le
  have eq : iter f x k = iter f x (k%p) := by
    conv => lhs; rw [← Nat.mod_add_div k p,Nat.add_comm,← iter_add,periodic]
  rw [eq] at hk
  omega
end Iteration

