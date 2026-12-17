import Iteration.Grid
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
namespace Iteration

def Ratio (f : P → P) : Prop :=
  ∀ a b : P, ((F f a b).val + (F f b a).val : ℚ) /
    (F f (add a b) (mul a b)).val = (2 : ℚ)^(a.val * b.val) - 1

theorem exact_ratio (f : P → P) : Ratio f ↔ Solves f := by
  unfold Ratio Solves
  apply forall_congr'
  intro a
  apply forall_congr'
  intro b
  have h : ((F f (add a b) (mul a b)).val : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (denominator_positive f a b).ne'
  rw [div_eq_iff h, ← Nat.cast_inj (R := ℚ) (m := (F f a b).val + (F f b a).val)]
  unfold q
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.pow_pos (by decide : 0 < 2)),
    Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

theorem prod_bound (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a+b ≤ a*b+1 := by
  nlinarith

theorem pair_unique (a b x y : ℕ) (hs : a+b=x+y) (hp : a*b=x*y) :
    (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  have h : (a:ℤ)+b=x+y := by exact_mod_cast hs
  have k : (a:ℤ)*b=x*y := by exact_mod_cast hp
  have z : ((a:ℤ)-x)*(a-y) = 0 := by
    have hmul := congrArg (fun t : ℤ => (a:ℤ)*t) h
    simp only at hmul
    nlinarith
  rcases mul_eq_zero.mp z with e | e
  · left; omega
  · right; omega

theorem same_coords (x y : ℕ) (hx : 0<x) (hy : 0<y) (h : x+y=x*y) :
    x=2 ∧ y=2 := by
  have h1 : 2 ≤ x := by by_contra! e; have : x=1 := (by omega); subst x; simp at h
  have h2 : 2 ≤ y := by by_contra! e; have : y=1 := (by omega); subst y; simp at h
  constructor <;> nlinarith

theorem two_parents (a b x y : ℕ) (ha : 0<a) (hb : 0<b)
    (hs : a+b=x*y) (hp : a*b=x+y) (lt : a+b<a*b) :
    a+b=5 ∧ a*b=6 := by
  have B := prod_bound x y (by by_contra! h; have : x=0 := (by omega); subst x; simp at hs; omega)
    (by by_contra! h; have : y=0 := (by omega); subst y; simp at hs; omega)
  have e : a*b = a+b+1 := by omega
  have ha2 : 2 ≤ a := by by_contra! h; have : a=1 := (by omega); subst a; simp at e; omega
  have hb2 : 2 ≤ b := by by_contra! h; have : b=1 := (by omega); subst b; simp at e; omega
  by_cases p : a = 2
  · subst a; omega
  by_cases r : b = 2
  · subst b; omega
  have : 3 ≤ a := by omega
  have : 3 ≤ b := by omega
  nlinarith

theorem cast_dvd (p n : ℕ) : (n : ZMod p) = 0 ↔ p ∣ n := by
  simpa [Nat.dvd_iff_mod_eq_zero] using ZMod.natCast_eq_natCast_iff' n 0 p

-- Prime markers in §6.1.
theorem marker (e : ℕ) : ∃ r : ℕ, r.Prime ∧ orderOf (2 : ZMod r) = 2^(e+1) ∧
    ∀ j, r ∣ q j ↔ 2^(e+1) ∣ j := by
  have hpos : 0 < 2^(2^e) := Nat.pow_pos (by decide)
  obtain ⟨r,pr,hr⟩ := Nat.exists_prime_and_dvd (show 2^(2^e)+1 ≠ 1 by omega)
  have h2 : ¬ r ∣ 2 := by
    intro d
    have dd : r ∣ 2^(2^e) := dvd_pow d (Nat.pow_pos (by decide : 0 < 2) |>.ne')
    have := Nat.dvd_sub hr dd
    simp at this
    exact pr.ne_one this
  have hz := (cast_dvd r _).mpr hr
  push_cast at hz
  have hn : (2:ZMod r)^(2^e) ≠ 1 := by
    intro h
    rw [h, one_add_one_eq_two] at hz
    exact h2 ((cast_dvd r 2).mp (by simpa using hz))
  have he : (2:ZMod r)^(2^e) = -1 := eq_neg_of_add_eq_zero_left hz
  have hh : (2:ZMod r)^(2^(e+1)) = 1 := by
    rw [pow_succ (2:ℕ) e, pow_mul, he]; norm_num
  have ho := orderOf_eq_prime_pow hn hh
  refine ⟨r,pr,ho,fun j => ?_⟩
  rw [← ho, orderOf_dvd_iff_pow_eq_one, ← cast_dvd]
  unfold q
  rw [Nat.cast_sub (Nat.pow_pos (by decide : 0<2)), Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]




-- Stronger variant of §6: prescribe exactly one copy of r, ruling out a square.
def Marked (e0 z : ℕ) : Prop :=
  ∃ e r : ℕ, e0 < e ∧ e0 < r ∧ r.Prime ∧
    (∀ j, r ∣ q j ↔ 2^e ∣ j) ∧ r ∣ z ∧ ¬ r^2 ∣ z

theorem marked_nonsquare {e z : ℕ} (h : Marked e z) (x : ℕ) : z ≠ x^2 := by
  obtain ⟨_,r,_,_,pr,_,hz,hn⟩ := h
  rintro rfl
  exact hn (pow_dvd_pow_of_dvd (pr.dvd_of_dvd_pow hz) 2)

theorem large_marker (N : ℕ) : ∃ r : ℕ, N < r ∧ r.Prime ∧
    ∀ j, r ∣ q j ↔ 2^(N+1) ∣ j := by
  obtain ⟨r,pr,h,eq⟩ := marker N
  letI : NeZero r := ⟨pr.ne_zero⟩
  have le : orderOf (2 : ZMod r) ≤ Fintype.card (ZMod r) := orderOf_le_card_univ
  rw [h,ZMod.card] at le
  exact ⟨r,lt_trans (Nat.lt_succ_self _) (lt_of_lt_of_le Nat.lt_two_pow_self le),pr,eq⟩

theorem prescribe (a b r : ℕ) (pr : r.Prime) (ha : 0<a) (har : a<r) :
    ∃ x : ℕ, a*x ≡ b+r [MOD r^2] := by
  letI : NeZero (r^2) := ⟨pow_ne_zero _ pr.ne_zero⟩
  have co : a.Coprime (r^2) := pr.coprime_pow_of_not_dvd
    (fun d => (not_le.mpr har) (Nat.le_of_dvd ha d))
  let z : ZMod (r^2) := (a:ZMod (r^2))⁻¹ * (↑(b+r) : ZMod (r^2))
  refine ⟨z.val, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  rw [Nat.cast_mul,ZMod.natCast_zmod_val]
  unfold z
  rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ co,one_mul]

theorem exact_factor (u b r : ℕ) (pr : r.Prime) (h : b ≤ u)
    (e : u ≡ b+r [MOD r^2]) : r ∣ (u-b) ∧ ¬ r^2 ∣ (u-b) := by
  have k : u-b ≡ r [MOD r^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_sub h,(ZMod.natCast_eq_natCast_iff _ _ _).mpr e,Nat.cast_add,add_sub_cancel_left]
  have lt : r < r^2 := by nlinarith [pr.two_le]
  exact ⟨(k.dvd_iff (dvd_pow_self r (by decide : 2 ≠ 0))).mpr (dvd_refl _),
    fun d => (not_le.mpr lt) (Nat.le_of_dvd pr.pos ((k.dvd_iff (dvd_refl _)).mp d))⟩

-- Every finite batch of affine expressions a*t-b with a>0 can be made
-- simultaneously large, marked and nonsquare in any prescribed progression.
theorem affine_batch (l : List (ℕ × ℕ)) (pos : ∀ u ∈ l, 0 < u.1)
    (N m c : ℕ) (hm : 0<m) :
    ∃ t : ℕ, N < t ∧ t ≡ c [MOD m] ∧
      ∀ u ∈ l, N < u.1*t-u.2 ∧ Marked N (u.1*t-u.2) := by
  induction l generalizing N m c with
  | nil =>
    refine ⟨c+(N+1)*m, ?_, ?_, by simp⟩
    · nlinarith
    · show (c+(N+1)*m)%m=c%m
      simp [Nat.add_mul_mod_self_right]
  | cons u l ih =>
    obtain ⟨a,b⟩ := u
    have ha : 0<a := pos _ List.mem_cons_self
    let K := N+m+a+b
    obtain ⟨r,hr,pr,hq⟩ := large_marker K
    obtain ⟨x,hx⟩ := prescribe a b r pr ha (by unfold K at hr; omega)
    have co : m.Coprime (r^2) := pr.coprime_pow_of_not_dvd
      (fun d => (not_le.mpr hr) (le_trans (Nat.le_of_dvd hm d) (by unfold K; omega)))
    obtain ⟨w,hw,hw'⟩ := Nat.chineseRemainder co c x
    obtain ⟨t,ht,modt,out⟩ := ih (fun z hz => pos z (List.mem_cons_of_mem _ hz))
      r (m*r^2) w (Nat.mul_pos hm (pow_pos pr.pos _))
    have m1 := (modt.of_dvd (dvd_mul_right m (r^2))).trans hw
    have m2 := (modt.of_dvd (dvd_mul_left (r^2) m)).trans hw'
    have nr : N < r := by unfold K at hr; omega
    refine ⟨t,by omega,m1,?_⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · have big : N+b < a*t := by
        have := Nat.le_mul_of_pos_left t ha
        unfold K at hr; omega
      have ef := exact_factor (a*t) b r pr (by omega) ((m2.mul_left a).trans hx)
      exact ⟨show N < a*t-b by omega,K+1,r,by unfold K; omega,nr,pr,hq,ef⟩
    · obtain ⟨lt,e,p,he,hp,pp,eq,d,nd⟩ := out u hu
      exact ⟨by omega,e,p,by omega,by omega,pp,eq,d,nd⟩
end Iteration
-- §6.3: replace the limiting argument about integral slopes by explicit bounds.
namespace Iteration
theorem intercept_unique (u v h k b c : ℕ) (hb : b < u) (hc : c < u)
    (e : v+b=h*u) (f : v+c=k*u) : b=c := by
  rcases lt_trichotomy h k with lt|rfl|lt
  · have := Nat.mul_le_mul_right u (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega
  · omega
  · have := Nat.mul_le_mul_right u (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at this
    omega

theorem avoid_related (u v h b : ℕ) (hb : b<u) (large : (2*h)^2 < u)
    (eq : v+b=h*u) (ns : ∀ k : ℕ, b ≠ k^2)
    (x y : ℕ) (sum : x+y=u) :
    v ≠ x*y ∧ v ≠ x+y+x*y := by
  have aux (i j k : ℕ) (le : j ≤ k) (s : j+k=u)
      (p : v=i*u+j*k) : False := by
    have le1 : j*u ≤ 2*(h*u) := by nlinarith
    have le2 : j ≤ 2*h := by
      apply Nat.le_of_mul_le_mul_right _ (show 0<u by omega)
      nlinarith
    have sq := Nat.mul_le_mul le2 le2
    have small : j^2 < u := by nlinarith
    have e : v+j^2=(i+j)*u := by rw [p,← s]; ring
    exact ns j (intercept_unique u v h (i+j) b (j^2) hb small eq e)
  constructor
  · intro e
    rcases le_total x y with hxy|hyx
    · exact aux 0 x y hxy sum (by simpa using e)
    · exact aux 0 y x hyx (by omega) (by simpa [mul_comm] using e)
  · intro e
    rcases le_total x y with hxy|hyx
    · exact aux 1 x y hxy sum (by simpa [sum] using e)
    · exact aux 1 y x hyx (by omega) (by simpa [sum,mul_comm] using e)

-- A common step in the construction with an already fixed numerator U.
theorem one_fixed_batch (p U N m c : ℕ) (hm : 0<m) (hp : 2 ≤ p)
    (unsq : ∀ j : ℕ, U ≠ j^2) :
    ∃ X W : ℕ, X ≡ c [MOD m] ∧ N<X ∧ 2*X<W ∧
      W+U=q p*X ∧ Marked N X ∧ Marked N W ∧
      (¬X ∣ W) ∧ ∀ x y : ℕ, x+y=X → W ≠ x*y ∧ W ≠ x+y+x*y := by
  have hq : 3 ≤ q p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp
    unfold q; omega
  let B := N+U+(2*q p)^2
  have hp' : ∀ z ∈ ([(1,0),(q p,U)] : List (ℕ × ℕ)), 0 < z.1 := by
    simp; omega
  obtain ⟨X,hX,r,a⟩ := affine_batch _ hp' B m c hm
  have hx : Marked B X := by simpa using (a (1,0) (by simp)).2
  have hw : Marked B (q p*X-U) := (a (q p,U) (by simp)).2
  have weaken {z} (k : Marked B z) : Marked N z := by
    obtain ⟨e,d,he,hd,rest⟩ := k
    exact ⟨e,d,by unfold B at he; omega,by unfold B at hd; omega,rest⟩
  let W := q p*X-U
  unfold B at hX
  have big : 3*X ≤ q p*X := Nat.mul_le_mul_right X hq
  have e : W+U = q p*X := by unfold W; omega
  refine ⟨X,W,r,by omega,by omega,e,weaken hx,weaken hw,?_,
    avoid_related X W (q p) U (by omega) (by omega) e unsq⟩
  rintro ⟨k,hk⟩
  have hu := intercept_unique X W (q p) k U 0 (by omega) (by omega) e
    (by simpa [mul_comm] using hk)
  exact unsq 0 (by simpa using hu)
end Iteration
