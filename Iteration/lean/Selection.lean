import Arithmetic
namespace Iteration
-- Linear forms are evaluated as a*t-b, with t sufficiently large.
abbrev Form := ℕ × ℕ
def Admissible (p : ℕ) (f : Form) := ¬ p ∣ f.1 ∨ ¬ p ∣ f.2

theorem residue (p : ℕ) (hp : p.Prime) (L : List Form)
    (short : L.length < p) (ok : ∀ f ∈ L, Admissible p f) :
    ∃ x : ℕ, ∀ f ∈ L, ¬ f.1*x ≡ f.2 [MOD p] := by
  classical
  let root (f : Form) := if e : ∃ x : ℕ, x<p ∧ f.1*x ≡ f.2 [MOD p] then
    Classical.choose e else 0
  have un : ∃ x ∈ Finset.range p, x ∉ (L.map root).toFinset := by
    by_contra! hh
    have h : Finset.range p ⊆ (L.map root).toFinset := fun _ h => hh _ h
    have le := (Finset.card_le_card h).trans (List.toFinset_card_le (L.map root))
    simp only [Finset.card_range,List.length_map] at le
    omega
  obtain ⟨x,hx,out⟩ := un
  have lt := Finset.mem_range.mp hx
  refine ⟨x,?_⟩
  intro f hf bad
  have co : p.Coprime f.1 := by
    apply hp.coprime_iff_not_dvd.mpr
    intro d
    exact (ok f hf).resolve_left (not_not.mpr d)
      ((bad.dvd_iff (dvd_refl p)).mp (dvd_mul_of_dvd_left d x))
  have ex : ∃ y : ℕ, y<p ∧ f.1*y ≡ f.2 [MOD p] := ⟨x,lt,bad⟩
  obtain ⟨small,eq⟩ := Classical.choose_spec ex
  have ee := (Nat.ModEq.cancel_left_of_coprime co (eq.trans bad.symm)).eq_of_lt_of_lt small lt
  apply out
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨f,hf,by unfold root; rw [dif_pos ex,ee]⟩

structure FilterRule where
  p : ℕ
  forms : List Form
  prime : p.Prime
  short : forms.length < p
  ok : ∀ f ∈ forms, Admissible p f

def Avoids (r : FilterRule) (t : ℕ) : Prop :=
  ∀ f ∈ r.forms, ¬ f.1*t ≡ f.2 [MOD r.p]

theorem select_batch (R : List FilterRule) (uniq : (R.map FilterRule.p).Nodup)
    (L : List Form) (pos : ∀ f ∈ L, 0<f.1)
    (N m c : ℕ) (hm : 0<m) (co : ∀ r ∈ R, r.p.Coprime m) :
    ∃ t : ℕ, N<t ∧ t ≡ c [MOD m] ∧
      (∀ r ∈ R, Avoids r t) ∧
      ∀ f ∈ L, N < f.1*t-f.2 ∧ Marked N (f.1*t-f.2) := by
  induction R generalizing m c with
  | nil =>
    obtain ⟨t,h,e,out⟩ := affine_batch L pos N m c hm
    exact ⟨t,h,e,by simp,out⟩
  | cons r rs ih =>
    rw [List.map_cons,List.nodup_cons] at uniq
    obtain ⟨x,hx⟩ := residue r.p r.prime r.forms r.short r.ok
    obtain ⟨w,hw,hxw⟩ := Nat.chineseRemainder (co r List.mem_cons_self).symm c x
    have cop : ∀ s ∈ rs, s.p.Coprime (m*r.p) := by
      intro s hs
      exact (co s (List.mem_cons_of_mem _ hs)).mul_right
        ((Nat.coprime_primes s.prime r.prime).mpr
          (fun e => uniq.1 (List.mem_map.mpr ⟨s,hs,e⟩)))
    obtain ⟨t,ht,modt,rest,res⟩ := ih uniq.2 _ w (Nat.mul_pos hm r.prime.pos) cop
    have tx := (modt.of_dvd (dvd_mul_left _ _)).trans hxw
    refine ⟨t,ht,(modt.of_dvd (dvd_mul_right _ _)).trans hw,?_,res⟩
    intro s hs
    rcases List.mem_cons.mp hs with rfl|h
    · intro f hf bad
      exact hx f hf (((tx.mul_left f.1).symm).trans bad)
    · exact rest s h
end Iteration
namespace Iteration
-- A single t works both when a pending successor exists (g=q_{sp}, 2y=Y)
-- and without one (g=1, y=0).  X=2*(g*t-y), Z=2*t.
-- Normal case W=2*(h*(g*t-y)-u). Diagonal W=h*(g*t-y).
def Low (v : ℕ) := 2 ∣ v ∧ ¬ 128 ∣ v

theorem binary_choice (h g y u : ℕ) (hh : Odd h) (hg : Odd g) :
    ∃ c : ℕ, ∀ t : ℕ, t ≡ c [MOD 16] → ∀ x : ℕ, x+y=g*t →
      Low (2*t) ∧ Low (2*x) ∧ Low (h*x) ∧
      (∀ w : ℕ, w+u=h*x → Low (2*w)) := by
  let k := if u%4 = 2 then 4 else 2
  have kg : g.Coprime 8 := by
    have a := (Nat.coprime_two_right.mpr hg).pow_right 3
    exact a
  let z := (g:ZMod 8)⁻¹ * ((y+k : ℕ) : ZMod 8)
  have ez : g*z.val ≡ y+k [MOD 8] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    unfold z
    rw [← mul_assoc,ZMod.coe_mul_inv_eq_one _ kg,one_mul]
  -- Shift by 8, keeping t away from zero modulo 16.
  refine ⟨z.val + 8,?_⟩
  intro t ht x he
  have lim := ZMod.val_lt z
  change t%16 = (z.val+8)%16 at ht
  have zero : ¬128 ∣ 2*t := by omega
  have ht8 : t ≡ z.val [MOD 8] := by change t%8=z.val%8; omega
  have eq := (ht8.mul_left g).trans ez
  rw [← he, Nat.add_comm y k] at eq
  have ek : x%8=k%8 := Nat.ModEq.add_right_cancel' y eq
  obtain ⟨a,ha⟩ := hh
  have q : h*x = 2*(a*x)+x := by rw [ha]; ring
  have evenx : 2 ∣ x := by unfold k at ek; split at ek <;> omega
  obtain ⟨b,hb⟩ := evenx
  have ax : a*x = 2*(a*b) := by rw [hb]; ring
  have ae : 2 ∣ h*x := dvd_mul_of_dvd_right (show 2 ∣ x from ⟨b,hb⟩) h
  have nothx : ¬ 8 ∣ h*x := by
    intro d
    have co : h.Coprime 8 := (Nat.coprime_two_right.mpr (show Odd h from ⟨a,ha⟩)).pow_right 3
    have bad := co.symm.dvd_of_dvd_mul_left d
    unfold k at ek; split at ek <;> omega
  unfold Low
  refine ⟨⟨dvd_mul_right _ _,?_⟩,⟨dvd_mul_right _ _,?_⟩,⟨ae,?_⟩,?_⟩
  · omega
  · unfold k at ek; split at ek <;> omega
  · omega
  · intro w hw
    refine ⟨dvd_mul_right _ _,?_⟩
    unfold k at ek; split at ek <;> omega
end Iteration

namespace Iteration
theorem w_admissible (p h g y d u : ℕ) (pr : p.Prime)
    (hd : ¬ p ∣ d) (safe : ¬ p ∣ h → ¬ p ∣ g)
    (incoming : p ∣ h → ¬ p ∣ u) :
    Admissible p (d*h*g, d*h*y+u) := by
  unfold Admissible
  by_cases hz : p ∣ h
  · right
    change ¬p ∣ d*h*y+u
    intro a
    exact incoming hz ((Nat.dvd_add_right (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right hz d) y)).mp a)
  · left
    intro dv
    exact (pr.dvd_mul.mp dv).elim
      (fun m => (pr.dvd_mul.mp m).elim hd hz) (safe hz)

theorem old_marker_safe (p e a b s : ℕ)
    (tag : ∀ j, p ∣ q j ↔ 2^e ∣ j)
    (a0 b0 s0 : ℕ) (bound : a0+b0+s0 ≤ e)
    (ha : ¬2^a0 ∣ a) (hb : ¬2^b0 ∣ b) (hs : ¬2^s0 ∣ s) :
    (¬p ∣ q (a*b)) ∧ (¬p ∣ q (s*(a*b))) := by
  have splitpow (k l u v : ℕ) (hu : ¬2^k ∣ u) (hv : ¬2^l ∣ v) :
      ¬2^(k+l) ∣ u*v := by
    intro d
    have hp : Nat.Prime 2 := Nat.prime_two
    induction k generalizing u with
    | zero => exact hu (by simp)
    | succ k ih =>
      by_cases ev : 2 ∣ u
      · obtain ⟨w,rfl⟩ := ev
        rw [Nat.succ_add,pow_succ'] at d
        rw [mul_assoc] at d
        apply ih w _ (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) d)
        intro h
        exact hu (by rw [pow_succ']; exact Nat.mul_dvd_mul_left _ h)
      · have co := (hp.coprime_iff_not_dvd.mpr ev).pow_left l
        exact hv (co.dvd_of_dvd_mul_left (dvd_trans (Nat.pow_dvd_pow _ (by omega)) d))
  have hab := splitpow a0 b0 a b ha hb
  rw [tag,tag]
  constructor
  · exact fun d => hab (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) d)
  · exact fun d => splitpow s0 (a0+b0) s (a*b) hs hab
      (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) d)
end Iteration

namespace Iteration
-- d=2,u=U/2 for unequal arguments; d=1,u=0 for equal arguments.
-- If no successor was deferred use g=1,y=0 and identify Z with X.
def LabelsOK (N : ℕ) (v : ℕ) := N < v ∧ Marked N v ∧ Low v

theorem joint_choice (h g y d u N : ℕ) (ho : Odd h) (go : Odd g)
    (mode : (d=1 ∧ u=0) ∨ d=2)
    (R : List FilterRule) (uniq : (R.map FilterRule.p).Nodup)
    (odd : ∀ r ∈ R, r.p.Coprime 16) :
    ∃ t X W : ℕ, X + 2*y = g*(2*t) ∧ 2*W + 2*d*u = d*h*X ∧
      LabelsOK N (2*t) ∧ LabelsOK N X ∧ LabelsOK N W ∧
      ∀ r ∈ R, Avoids r t := by
  obtain ⟨c,hc⟩ := binary_choice h g y u ho go
  have hp : 0<h := by obtain ⟨k,hk⟩ := ho; omega
  have gp : 0<g := by obtain ⟨k,hk⟩ := go; omega
  have dp : 0<d := by omega
  let L : List Form := [(2,0),(2*g,2*y),(d*h*g,d*h*y+d*u)]
  have pos : ∀ f ∈ L, 0<f.1 := by
    intro f hf
    simp only [L,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact Nat.zero_lt_two
    · exact Nat.mul_pos (by decide) gp
    · exact Nat.mul_pos (Nat.mul_pos dp hp) gp
  obtain ⟨t,_,cong,safe,res⟩ := select_batch R uniq L pos N 16 c (by decide) odd
  have hz : N < 2*t ∧ Marked N (2*t) := by simpa using res (2,0) (by simp [L])
  have hx : N < 2*g*t-2*y ∧ Marked N (2*g*t-2*y) := res (2*g,2*y) (by simp [L])
  have hw : N < d*h*g*t-(d*h*y+d*u) ∧ Marked N (d*h*g*t-(d*h*y+d*u)) :=
    res (d*h*g,d*h*y+d*u) (by simp [L])
  have gx : y ≤ g*t := by rw [mul_assoc] at hx; omega
  obtain ⟨x,ex⟩ := Nat.exists_eq_add_of_le gx
  have ex' : x+y=g*t := by omega
  have ee : 2*g*t-2*y=2*x := by rw [mul_assoc,ex]; omega
  rw [ee] at hx
  have ew : d*h*g*t=d*h*y+d*(h*x) := by rw [mul_assoc (d*h),ex]; ring
  rw [ew,Nat.add_sub_add_left] at hw
  have ux : u ≤ h*x := by
    by_contra! a
    have := Nat.mul_le_mul_left d a.le
    omega
  obtain ⟨w,ew'⟩ := Nat.exists_eq_add_of_le ux
  rw [ew',Nat.mul_add,Nat.add_sub_cancel_left] at hw
  obtain ⟨lz,lx,lh,lw⟩ := hc t cong x ex'
  have low : Low (d*w) := by
    rcases mode with ⟨rfl,rfl⟩ | rfl
    · simpa [ew'] using lh
    · exact lw w (by omega)
  refine ⟨t,2*x,d*w,?_,?_,⟨hz.1,hz.2,lz⟩,⟨hx.1,hx.2,lx⟩,⟨hw.1,hw.2,low⟩,safe⟩
  · rw [← Nat.mul_add,ex']; ring
  · calc
      _ = 2*d*(u+w) := by ring
      _ = _ := by rw [← ew']; ring
end Iteration
