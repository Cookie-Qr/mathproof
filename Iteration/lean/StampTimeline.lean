import Batch
import Neighborhood
import Iteration.Placement

namespace Iteration

-- A stamp is fitted to a single birth batch.  A label from its own batch
-- dominates every depth of the batch, while later labels exceed its value.
structure StampTimeline (B : Board) (k : Stamp) (age : P → Nat)
    (stampAge stampValue : Nat) (ordinary : P → Prop) : Prop where
  beforeBound : ∀ x s, B x s → age x < stampAge → x.val ≤ k.bound
  positiveDepth : ∀ x s, B x s → 0 < s.2 → age x < stampAge ∨ ordinary x
  ordinaryLow : ∀ x, ordinary x → ¬128 ∣ x.val
  headBeforeLink : ∀ x s v, B x s → s.2 = 0 → B v (down s 1) → age x ≤ age v
  sameBatchDepth : ∀ v, Label B v → age v = stampAge → k.depth < v.val
  laterLabel : ∀ v, Label B v → stampAge < age v → stampValue < v.val
  stampDepth : k.depth < stampValue

-- The finite placement history may use any numerical ages.  These are
-- the simple growth rules from which its per-stamp view is assembled.
structure BirthRules (B : Board) (age : P → Nat) (budget : Nat → Nat)
    (seedEnd : Nat) (ordinary : P → Prop) : Prop where
  priorBudget : ∀ x s t, B x s → age x < t → x.val ≤ budget t
  labelKind : ∀ x, Label B x → age x ≤ seedEnd ∨ ordinary x
  low : ∀ x, ordinary x → ¬128 ∣ x.val
  columnAge : ∀ x v s, B x (s.1,0) → B v s → age x ≤ age v
  cohortDepth : ∀ v w s, Label B v → B w (down s 1) →
    seedEnd < age w → age v = age w → (down s 1).2 < v.val
  growth : ∀ v, Label B v → seedEnd < age v → budget (age v) < v.val

theorem label_of_positive_slot {B : Board} {x : P} {s : Slot}
    (hx : B x s) (d : 0 < s.2) : Label B x := by
  refine ⟨(s.1,s.2-1),?_⟩
  have eq : down (s.1,s.2-1) 1 = s := by
    apply Prod.ext
    · rfl
    · simp only [down]; omega
  simpa only [eq] using hx

theorem BirthRules.forStamp {B age budget seedEnd ordinary}
    (R : BirthRules B age budget seedEnd ordinary) {k : Stamp}
    {w : P} {s : Slot} (made : B w (down s 1)) (late : seedEnd < age w)
    (kb : k.bound = budget (age w)) (kd : k.depth = (down s 1).2) :
    StampTimeline B k age (age w) w.val ordinary := by
  have labelw : Label B w := ⟨s,made⟩
  constructor
  · intro x t hx e
    rw [kb]
    exact R.priorBudget x t _ hx e
  · intro x t hx deep
    exact (R.labelKind x (label_of_positive_slot hx deep)).imp_left (by omega)
  · exact R.low
  · intro x t v hx root hv
    have hs : (t.1,0) = t := Prod.ext rfl root.symm
    apply R.columnAge x v (down t 1) _ hv
    simpa only [down,hs] using hx
  · intro v hv eq
    rw [kd]
    exact R.cohortDepth v w s hv made late eq
  · intro v hv later
    exact Nat.lt_of_le_of_lt (R.priorBudget w _ _ made later) (R.growth v hv (by omega))
  · rw [kd]
    exact R.cohortDepth w w s labelw made late rfl

theorem StampTimeline.old_of_small_link {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary) {x v : P}
    (j : Link B x v) (small : v.val < k.depth) (nonordinary : ¬ ordinary x) :
    age x < stampAge := by
  obtain ⟨s,hx,hv⟩ := j
  by_cases head : s.2 = 0
  · have earlier : age v < stampAge := by
      rcases Nat.lt_trichotomy (age v) stampAge with l|e|l
      · exact l
      · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt small)) (T.sameBatchDepth v ⟨s,hv⟩ e))
      · have large := T.laterLabel v ⟨s,hv⟩ l
        have sd := T.stampDepth
        omega
    exact Nat.lt_of_le_of_lt (T.headBeforeLink x s v hx head hv) earlier
  · exact (T.positiveDepth x s hx (by omega)).resolve_right nonordinary

theorem StampTimeline.short_of_small_link {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary) {x v : P}
    (j : Link B x v) (small : v.val < k.depth) : ShortInput k x.val := by
  classical
  by_cases h : ordinary x
  · exact Or.inr (T.ordinaryLow x h)
  · have early := T.old_of_small_link j small h
    obtain ⟨s,hx,_⟩ := j
    exact Or.inl (T.beforeBound x s hx early)

theorem StampTimeline.short_of_shallow_address {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary) {x y : P}
    {slot : Slot} (addr : ProtectedAddress B x y slot)
    (shallow : slot.2 < k.depth) : ShortInput k y.val := by
  obtain ⟨sx,sy,v,_,hy,hv,_,rfl⟩ := addr
  exact T.short_of_small_link ⟨sy,hy,hv⟩ (by simp only [down] at shallow; omega)

-- Nonseed terminal outputs are written only after both endpoint inputs
-- exist. The seed alternative records directly that both inputs precede
-- every ordinary stamp. Either suffices when the stamp did not yet exist
-- at the time of the write.
theorem StampTimeline.incoming_not_dvd {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary) {a b U : P}
    (incoming : Jump B a b U)
    (inputs : (age a < age U ∧ age b < age U) ∨ (age a < stampAge ∧ age b < stampAge))
    (terminalFilter : stampAge < age U → ¬k.r ∣ U.val)
    (qdiv : k.r ∣ q (a.val*b.val)) : ¬k.r ∣ U.val := by
  by_cases later : stampAge < age U
  · exact terminalFilter later
  · have older : age a < stampAge ∧ age b < stampAge := inputs.elim
      (fun ⟨aa,bb⟩ => by omega) id
    obtain ⟨s,t,_,ha,hb,_,_⟩ := incoming
    exact False.elim ((k.safe a.property b.property
      (Or.inl (T.beforeBound a s ha older.1))
      (Or.inl (T.beforeBound b t hb older.2))) qdiv)

-- This is the cross-label neighborhood exclusion supplied by the birth
-- separation and same-batch geometry.  Only the s+p clause is needed here.
def SumAfterPairExclusion (B : Board) (ordinary : P → Prop) : Prop :=
  ∀ a b, (ordinary (add a b) ∨ ordinary (mul a b)) →
    ¬ Label B (add (add a b) (mul a b))

theorem StampTimeline.joined_incoming_bounds {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary)
    (excluded : SumAfterPairExclusion B ordinary) {a b p q' : P}
    (hSum : add p q' = a) (hProd : mul p q' = b)
    (childSeen : Label B (add a b)) {slot : Slot}
    (addr : ProtectedAddress B b a slot) (shallow : slot.2 < k.depth) :
    a.val ≤ k.bound ∧ b.val ≤ a.val^2 := by
  have nonOrdinary : ¬ ordinary a := by
    intro h
    apply excluded p q' (Or.inl (hSum ▸ h))
    rwa [hSum,hProd]
  obtain ⟨sb,sa,v,_,ha,hv,_,rfl⟩ := addr
  have early := T.old_of_small_link (show Link B a v from ⟨sa,ha,hv⟩)
    (by simp only [down] at shallow; omega) nonOrdinary
  have hs : p.val+q'.val = a.val := congrArg Subtype.val hSum
  have hp : p.val*q'.val = b.val := congrArg Subtype.val hProd
  exact ⟨T.beforeBound a sa ha early,by nlinarith⟩

theorem StampTimeline.incoming_ticket_second {B k age stampAge stampValue ordinary}
    (T : StampTimeline B k age stampAge stampValue ordinary)
    (excluded : SumAfterPairExclusion B ordinary) {a b p q' U : P}
    (hSum : add p q' = a) (hProd : mul p q' = b)
    (j : Jump B a b U) (u d g : Nat) (uval : U.val = d*u)
    (inputs : (age a < age U ∧ age b < age U) ∨ (age a < stampAge ∧ age b < stampAge))
    (terminalFilter : stampAge < age U → ¬k.r ∣ U.val)
    (childSeen : g ≠ 1 → Label B (add a b)) {slot : Slot}
    (addr : ProtectedAddress B b a slot) (shallow : slot.2 < k.depth) :
    (k.r ∣ q (a.val*b.val) → ¬ k.r ∣ d*u) ∧ (g ≠ 1 → a.val ≤ k.bound ∧ b.val ≤ a.val^2) := by
  constructor
  · intro qdiv
    rw [←uval]
    exact T.incoming_not_dvd j inputs terminalFilter qdiv
  · intro hg
    exact T.joined_incoming_bounds excluded hSum hProd (childSeen hg) addr shallow


set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem seed_slot_depth_shape {x : P} {s : Slot} (h : seed x s) :
    s.2 = 0 ∨ s.2 = 1 ∨ (2 < s.2 ∧ 4 ∣ s.2) := by
  have check : ∀ e ∈ entries, e.2.2 = 0 ∨ e.2.2 = 1 ∨
      (2 < e.2.2 ∧ 4 ∣ e.2.2) := by decide +kernel
  exact check (x.val,s) h

-- The only true links on the initial sparse board point from depth 0 to
-- depth 1.  In particular the special pre-filled endpoints are not links.
theorem seed_link_from_head {x v : P} (h : Link seed x v) :
    ∃ s, seed x s ∧ s.2 = 0 ∧ seed v (down s 1) := by
  obtain ⟨s,hx,hv⟩ := h
  rcases seed_slot_depth_shape hx with head|one|⟨ld,div⟩
  · exact ⟨s,hx,head,hv⟩
  · have bad := seed_slot_depth_shape hv
    simp only [down] at bad
    omega
  · have bad := seed_slot_depth_shape hv
    simp only [down] at bad
    omega

theorem seed_link_depth_one {x v : P} (h : Link seed x v) :
    ∃ s, seed x s ∧ seed v (down s 1) ∧ (down s 1).2 = 1 := by
  obtain ⟨s,hx,head,hv⟩ := seed_link_from_head h
  exact ⟨s,hx,hv,by simp [down,head]⟩

end Iteration

#print axioms Iteration.StampTimeline.old_of_small_link
#print axioms Iteration.StampTimeline.short_of_shallow_address
#print axioms Iteration.StampTimeline.incoming_not_dvd
#print axioms Iteration.StampTimeline.incoming_ticket_second

#print axioms Iteration.BirthRules.forStamp
#print axioms Iteration.seed_link_from_head

