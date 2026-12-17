import Geometry
namespace Iteration

-- Primes may repeat. The choice will satisfy every admissible condition,
-- so records sharing a prime need not even agree about depths.
structure Stamp where
  r : ℕ
  e : ℕ
  depth : ℕ
  bound : ℕ
  prime : r.Prime
  large : 100 < r
  room : 4 * (bound + 8) ≤ e
  tag : ∀ j, r ∣ q j ↔ 2^e ∣ j

theorem Stamp.small (k : Stamp) {n : ℕ} (hn : 0<n) (h : n ≤ 100) : ¬k.r ∣ n :=
  fun d => (not_le.mpr k.large) ((Nat.le_of_dvd hn d).trans h)

theorem rules_for (K : List Stamp) (L : List Form) (size : L.length ≤ 3) :
    ∃ R : List FilterRule, (R.map FilterRule.p).Nodup ∧
      (∀ r ∈ R, r.p.Coprime 16) ∧
      ∀ t, (∀ r ∈ R, Avoids r t) → ∀ k ∈ K, ∀ f ∈ L, Admissible k.r f →
        ¬f.1*t ≡ f.2 [MOD k.r] := by
  classical
  let mk (k : Stamp) : FilterRule :=
    { p := k.r, forms := L.filter (fun f => decide (Admissible k.r f))
      prime := k.prime
      short := lt_of_le_of_lt (List.length_filter_le _ _) (by have := k.large; omega)
      ok := by intro f hf; simpa using (List.mem_filter.mp hf).2 }
  -- Deduplicate by the prime, using representatives in K.
  let ps := (K.map Stamp.r).dedup
  have pick (r : ℕ) (h : r ∈ ps) : ∃ k ∈ K, k.r = r :=
    List.mem_map.mp (List.mem_dedup.mp h)
  let F (r : ℕ) (h : r ∈ ps) := mk (Classical.choose (pick r h))
  let R := ps.attach.map (fun z => F z.val z.property)
  have eq (z : {r // r ∈ ps}) : (F z.val z.property).p = z.val :=
    (Classical.choose_spec (pick _ z.property)).2
  refine ⟨R,?_,?_,?_⟩
  · have e : R.map FilterRule.p = ps := by
      unfold R
      rw [List.map_map]
      change ps.attach.map (fun z => (F z.val z.property).p) = ps
      simp only [eq]
      simp
    rw [e]; exact List.nodup_dedup _
  · intro r h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact (Classical.choose (pick _ z.property)).prime.coprime_iff_not_dvd.mpr
      (Stamp.small _ (by decide) (by decide))
  intro t avoid k hk f hf ok
  have mem : k.r ∈ ps := List.mem_dedup.mpr (List.mem_map.mpr ⟨k,hk,rfl⟩)
  let z : {r // r ∈ ps} := ⟨k.r,mem⟩
  have hR : F k.r mem ∈ R := List.mem_map.mpr ⟨z,List.mem_attach _ _,rfl⟩
  have he : (F k.r mem).p = k.r := eq z
  rw [←he] at ok ⊢
  exact avoid _ hR f (List.mem_filter.mpr ⟨hf,decide_eq_true ok⟩)


def ShortInput (k : Stamp) (a : ℕ) := a ≤ k.bound ∨ ¬128 ∣ a

theorem ShortInput.limit {k : Stamp} {a : ℕ} (h : ShortInput k a) (ha : 0<a) :
    ¬2^(k.bound+8) ∣ a := by
  rcases h with h|h
  · intro d
    have := Nat.le_of_dvd ha d
    have := Nat.lt_two_pow_self (n := k.bound+8)
    omega
  · exact fun d => h (dvd_trans (Nat.pow_dvd_pow 2 (show 7 ≤ k.bound+8 by omega)) d)

theorem Stamp.safe (k : Stamp) {a b : ℕ} (ha : 0<a) (hb : 0<b)
    (sa : ShortInput k a) (sb : ShortInput k b) :
    ¬k.r ∣ q (a*b) :=
  (old_marker_safe k.r k.e a b 1 k.tag _ _ 1 (by have := k.room; omega)
    (sa.limit ha) (sb.limit hb) (by decide)).1

-- h=q(ab), g=1 or q(s*ab). When the reverse slot is shallow,
-- either b is also controlled, or it comes from a solved parent.
structure Ticket (a b g y d u dx dw : ℕ) (K : List Stamp) : Prop where
  ap : 0<a
  bp : 0<b
  mode : (d=1 ∧ u=0 ∧ 5 ≤ q (a*b)) ∨
    (d=2 ∧ (∀ j : ℕ, 2*u ≠ j^2) ∧ 3 ≤ q (a*b))
  deferred : (g=1 ∧ y=0) ∨
    (g=q ((a+b)*(a*b)) ∧ 3 ≤ g ∧ (∀ j : ℕ, 2*y ≠ j^2) ∧
      (2*(q (a*b)*g))^2 < 2*y ∧ ¬128 ∣ a+b)
  output : ∀ k ∈ K, dx < k.depth → ShortInput k (a*b)
  first : ∀ k ∈ K, dw < k.depth → ShortInput k a
  second : ∀ k ∈ K, dw < k.depth → ShortInput k b ∨
    ((k.r ∣ q (a*b) → ¬ k.r ∣ d*u) ∧ (g ≠ 1 → a ≤ k.bound ∧ b ≤ a^2))

theorem Ticket.admitForms {a b g y d u dx dw K} (T : Ticket a b g y d u dx dw K)
    (k : Stamp) (hk : k ∈ K) :
    (dx < k.depth → Admissible k.r (2*g,2*y)) ∧
    (dw < k.depth → Admissible k.r (d*q (a*b)*g,d*q (a*b)*y+d*u)) := by
  have ap := T.ap
  have bp := T.bp
  have dp : d=1 ∨ d=2 := T.mode.imp And.left And.left
  have nd : ¬ k.r ∣ d := k.small (by omega) (by omega)
  have n1 : ¬ k.r ∣ 1 := k.small (by decide) (by decide)
  constructor
  · intro lt
    left
    change ¬k.r ∣ 2*g
    intro e
    have bad := (k.prime.dvd_mul.mp e).resolve_left (k.small (by decide) (by decide))
    rcases T.deferred with ⟨rfl,_⟩|⟨rfl,_,_,_,low⟩
    · exact n1 bad
    exact k.safe (Nat.add_pos_left ap _) (Nat.mul_pos ap bp) (.inr low) (T.output k hk lt) bad
  intro lt
  have sa := T.first k hk lt
  apply w_admissible _ _ _ _ _ _ k.prime nd
  · intro _
    rcases T.deferred with ⟨rfl,_⟩|⟨eq,gg,_,_,low⟩
    · exact n1
    have sb : ¬2^(2*(k.bound+8)) ∣ b := by
      rcases T.second k hk lt with h|⟨_,h⟩
      · exact fun e => h.limit bp (dvd_trans (Nat.pow_dvd_pow 2 (by omega)) e)
      obtain ⟨ha,hb⟩ := h (by omega)

      have sharp : a^2 < (2^(k.bound+8))^2 := by
        have := Nat.lt_two_pow_self (n:=k.bound+8)
        nlinarith
      rw [←pow_mul, Nat.mul_comm] at sharp
      intro h'
      have := Nat.le_of_dvd bp h'
      omega
    rw [eq]
    exact (old_marker_safe k.r k.e a b (a+b) k.tag _ _ 7
      (by have := k.room; omega) (sa.limit ap) sb low).2
  · intro h
    exact (T.second k hk lt).elim (fun sb => False.elim (k.safe ap bp sa sb h)) (fun z => z.1 h)


structure Apart (l v : ℕ) : Prop where
  gap : 2*l+1<v
  limit : v<l^2
  indiv : ¬l ∣ v
  split : ∀ a b : ℕ, a+b=l → v ≠ a*b ∧ v ≠ a+b+a*b

theorem apart_of_line {l v D H B : ℕ} (ok : InterceptOK D H B)
    (slope : 2*D < H) (line : D*v+B=H*l)
    (big : B + 2*(2*H)^2 + 10 < l) : Apart l v := by
  have dd : D=1 ∨ D=2 := ok.elim (fun z => .inr z.1) (fun z => .inl z.1)
  obtain ⟨nd,s⟩ := same_batch l v D H B ok (by omega) line (by omega)
  refine ⟨?_,?_,nd,s⟩
  · have := Nat.mul_le_mul_right l slope
    rw [Nat.succ_mul, mul_assoc] at this
    rcases dd with rfl|rfl <;> omega
  have small : H < l := by nlinarith
  have high := Nat.mul_lt_mul_of_pos_right small (show 0<l by omega)
  rw [sq]
  rcases dd with rfl|rfl <;> omega

theorem q_odd {n : ℕ} (hn : 0<n) : Odd (q n) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := Nat.pow_pos (n:=n) (by decide : 0<2)
  refine ⟨2^n-1,?_⟩
  unfold q; rw [pow_succ]; omega

theorem no_div_line {p A B t v : ℕ} (eq : A*t=B+v)
    (safe : ¬A*t ≡ B [MOD p]) : ¬p ∣ v := by
  intro d
  apply safe
  rw [eq]
  simpa using (Nat.modEq_zero_iff_dvd.mpr d).add_left B

structure BatchResult (a b g y d u dx dw N : ℕ) (K : List Stamp) (Z X W : ℕ) : Prop where
  right : X + 2*y = g*Z
  left : 2*W + 2*d*u = d*q (a*b)*X
  zOK : LabelsOK N Z
  xOK : LabelsOK N X
  wOK : LabelsOK N W
  zfree : ∀ k ∈ K, ¬ k.r ∣ Z
  xfree : ∀ k ∈ K, dx < k.depth → ¬ k.r ∣ X
  wfree : ∀ k ∈ K, dw < k.depth → ¬ k.r ∣ W
  xw : Apart X W
  joined : (g=1 ∧ X=Z) ∨ (g≠1 ∧ Apart Z X ∧ Apart Z W)


theorem choose_ticket {a b g y d u dx dw K} (T : Ticket a b g y d u dx dw K) (N : ℕ) :
    ∃ Z X W, BatchResult a b g y d u dx dw N K Z X W := by
  let h := q (a*b)
  have ho : Odd h := q_odd (Nat.mul_pos T.ap T.bp)
  have go : Odd g := by
    rcases T.deferred with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact odd_one
    exact q_odd (Nat.mul_pos (Nat.add_pos_left T.ap _) (Nat.mul_pos T.ap T.bp))
  let L : List Form := [(2,0),(2*g,2*y),(d*h*g,d*h*y+d*u)]
  obtain ⟨R,uniq,co,all⟩ := rules_for K L (by simp [L])
  let M := N + (2*y + 2*(2*g)^2 + 10) + (2*u + 2*(2*h)^2 + 10) +
    (h*(2*y) + 2*u + 2*(2*(h*g))^2 + 10)
  have mode : (d=1 ∧ u=0) ∨ d=2 := T.mode.imp (fun z => ⟨z.1,z.2.1⟩) And.left
  obtain ⟨t,X,W,ex,ew,z,x,w,avoid⟩ := joint_choice h g y d u M ho go mode R uniq co
  have weaken {v} (o : LabelsOK M v) : LabelsOK N v := by
    obtain ⟨lt,⟨e,r,he,hr,rest⟩,low⟩ := o
    unfold M at lt he hr
    exact ⟨by omega,⟨e,r,by omega,by omega,rest⟩,low⟩
  have lz := z.1
  have lx := x.1
  unfold M at lz lx
  have safe := all t avoid
  refine ⟨2*t,X,W,ex,ew,weaken z,weaken x,weaken w,?_,?_,?_,?_,?_⟩
  · intro k hk
    exact no_div_line (Nat.zero_add _).symm
      (safe k hk (2,0) (by simp [L]) (.inl (k.small (by decide) (by decide))))
  · intro k hk lt
    apply no_div_line _ (safe k hk (2*g,2*y) (by simp [L]) ((T.admitForms k hk).1 lt))
    change 2*g*t=2*y+X
    rw [add_comm,ex]; ring
  · intro k hk lt
    apply no_div_line _ (safe k hk (d*h*g,d*h*y+d*u) (by simp [L]) ((T.admitForms k hk).2 lt))
    change d*h*g*t=d*h*y+d*u+W
    have e : d*h*(X+2*y)=d*h*(g*(2*t)) := congrArg (d*h*·) ex
    nlinarith only [e,ew]
  · have m : (d=1 ∧ u=0 ∧ 5 ≤ h) ∨ (d=2 ∧ (∀ j : ℕ, 2*u ≠ j^2) ∧ 3 ≤ h) := T.mode
    rcases m with ⟨rfl,rfl,lh⟩|⟨rfl,ns,lh⟩
    · exact apart_of_line (D:=2) (H:=h) (B:=0) (.inl ⟨rfl,ho⟩)
        (by omega) (by simpa using ew) (by omega)
    exact apart_of_line (D:=1) (H:=h) (B:=2*u) (.inr ⟨rfl,.inl ns⟩)
      (by omega) (by nlinarith only [ew]) (by omega)
  rcases T.deferred with ⟨gg,yy⟩|⟨_,lg,ns,large,_⟩
  · left
    exact ⟨gg,by simpa [gg,yy] using ex⟩
  refine Or.inr ⟨by omega,apart_of_line (D:=1) (H:=g) (B:=2*y)
    (.inr ⟨rfl,.inl ns⟩) (by omega) (by simpa using ex) (by omega),?_⟩
  have m : (d=1 ∧ u=0 ∧ 5 ≤ h) ∨ (d=2 ∧ (∀ j : ℕ, 2*u ≠ j^2) ∧ 3 ≤ h) := T.mode
  have line := congrArg (h*·) ex
  rcases m with ⟨rfl,rfl,lh⟩|⟨rfl,_,lh⟩
  · exact apart_of_line (D:=2) (H:=h*g) (B:=h*(2*y)) (.inl ⟨rfl,ho.mul go⟩)
      (by nlinarith) (by nlinarith only [ew,line]) (by omega)
  have bigger : (2*(h*g))^2 < h*(2*y)+2*u :=
    lt_of_lt_of_le large ((Nat.le_mul_of_pos_left _ (by omega : 0<h)).trans (Nat.le_add_right _ _))
  exact apart_of_line (D:=1) (H:=h*g) (B:=h*(2*y)+2*u) (.inr ⟨rfl,.inr bigger⟩)
    (by nlinarith) (by nlinarith only [ew,line]) (by omega)
end Iteration
