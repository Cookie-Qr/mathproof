import Selection
namespace Iteration

-- All pairs within the same batch satisfy d*v+B=H*l.
-- For the diagonal d=2 and H is odd, otherwise d=1.
def InterceptOK (d H B : ℕ) :=
  (d=2 ∧ Odd H) ∨ (d=1 ∧ ((∀ k : ℕ, B ≠ k^2) ∨ (2*H)^2 < B))

theorem exclude_slope (l v d H B i j : ℕ)
    (ok : InterceptOK d H B) (small : B<l) (eq : d*v+B=H*l)
    (size : d*j^2 < l) (jlim : j ≤ 2*H)
    (bad : v+j^2=i*l) : False := by
  have e : d*v+d*j^2=d*i*l := by rw [← mul_add,bad,mul_assoc]
  have b := intercept_unique l (d*v) H (d*i) B (d*j^2) small size eq e
  have slope : H = d*i := Nat.eq_of_mul_eq_mul_right (show 0<l by omega)
    (by rw [← eq,← e,b])
  rcases ok with ⟨rfl,a,ha⟩ | ⟨rfl,ns|gt⟩
  · omega
  · exact ns j (by simpa using b)
  · have h := Nat.pow_le_pow_left jlim 2
    simp only [one_mul] at b
    omega

theorem same_batch (l v d H B : ℕ) (ok : InterceptOK d H B)
    (small : B<l) (eq : d*v+B=H*l) (large : 2*(2*H)^2<l) :
    (¬l ∣ v) ∧ ∀ a b : ℕ, a+b=l → v ≠ a*b ∧ v ≠ a+b+a*b := by
  have dd : d=1 ∨ d=2 := ok.elim (fun z => .inr z.1) (fun z => .inl z.1)
  constructor
  · rintro ⟨i,hi⟩
    apply exclude_slope l v d H B i 0 ok small eq
    · simp; omega
    · omega
    · simp [hi,mul_comm]
  have aux (i j k : ℕ) (le : j ≤ k) (s : j+k=l) (p : v=i*l+j*k) : False := by
    have vbound : v ≤ H*l := by rcases dd with rfl|rfl <;> omega
    have jl : j ≤ 2*H := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<l by omega)
      nlinarith
    have sq := Nat.pow_le_pow_left jl 2
    apply exclude_slope l v d H B (i+j) j ok small eq _ jl
    · rw [p,← s]; ring
    · rcases dd with rfl|rfl <;> omega
  intro a b s
  constructor
  · intro e
    rcases le_total a b with ab|ba
    · exact aux 0 a b ab s (by simpa using e)
    · exact aux 0 b a ba (by omega) (by simpa [mul_comm] using e)
  · intro e
    rcases le_total a b with ab|ba
    · exact aux 1 a b ab s (by simpa [s] using e)
    · exact aux 1 b a ba (by omega) (by simpa [s,mul_comm] using e)

-- Cross-batch scale separation. All four related numbers are bounded
-- by a fixed polynomial of either the sum or the product.
theorem neighborhood (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    let s := a+b
    let p := a*b
    ∀ x ∈ [s,p], ∀ y ∈ [s,p,s+p,s*p], y ≤ (x+2)^4 ∧ x ≤ (y+2)^4 := by
  dsimp only
  have f (x : ℕ) : (x+2)^2 ≤ (x+2)^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have small := prod_bound a b ha hb
  have hp := Nat.mul_pos ha hb
  have q : a*b ≤ (a+b)^2 := by nlinarith
  have a1 : a+b ≤ (a+b+2)^2 := by nlinarith
  have a2 : a*b ≤ (a+b+2)^2 := by nlinarith
  have b1 : a+b ≤ (a*b+2)^2 := by nlinarith
  have b2 : a*b ≤ (a*b+2)^2 := by nlinarith
  have top (x : ℕ) (l : a+b ≤ (x+2)^2) (r : a*b ≤ (x+2)^2) :
      (a+b)*(a*b) ≤ (x+2)^4 := by
    rw [show 4=2+2 by decide,pow_add]
    exact Nat.mul_le_mul l r
  have bot1 : a*b ≤ (a+b)*(a*b) := Nat.le_mul_of_pos_left _ (by omega)
  have bot2 : a+b ≤ (a+b)*(a*b) := Nat.le_mul_of_pos_right _ hp
  have sq (x : ℕ) : 2*x ≤ (x+2)^2 := by nlinarith
  have s1 := top _ a1 a2
  have s2 := top _ b1 b2
  have s3 := f (a+b)
  have s4 := f (a*b)
  have s5 := f (a+b+a*b)
  have s6 := f ((a+b)*(a*b))
  have s7 := sq (a+b+a*b)
  have s8 := sq ((a+b)*(a*b))
  have s9 : a+b+a*b ≤ (a+b+2)^2 := by nlinarith
  have s10 : a+b+a*b ≤ (a*b+2)^2 := by nlinarith
  intro x hx y hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;> omega
end Iteration
