import ExecuteRound
import OpenStage
import ChainDepth

namespace Iteration

noncomputable def unpaidPoints (base : RoundState) (n : P) (O : P → Prop) : Finset (P × P) :=
  unpaidSet (roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid)) base.paid

noncomputable def unpaidInputs (base : RoundState) (n : P) (O : P → Prop) : List P :=
  corePlanInputs (unpaidPoints base n O)

-- This is the remaining simultaneous depth lemma: it addresses only
-- operands of unpaid equations in the concrete finite round plan, after
-- all missing operands have been allocated as depth-zero heads.
def PreparedDepthBound : Prop :=
  ∀ (base : RoundState) (A S : StockBook) (c n : P),
    Layer (toBoard base.entries) A.board base.cut c n →
    StockCarry (state_stock base base.seedKept) A →
    AllNewShallow (toBoard base.entries) A.board c →
    OnlyNewHeads A.board S.board → Ext A.board S.board →
    (∀ x ∈ unpaidInputs base n A.time.ordinary, ∃ r, S.board x r) →
    ∀ x ∈ unpaidInputs base n A.time.ordinary, ∃ r, S.board x r ∧ 10*r.2<c.val

theorem seed_role_union {D W New : Rel2} {x y : P} (h : Prescribed D W x y) :
    Prescribed D (unionWait W New) x y := by
  cases h with
  | numerator h => exact .numerator h
  | output a b eq h => exact .output a b eq h
  | reverse a b eq h => exact .reverse a b eq (Or.inl h)

theorem planned_inputs_bound_of_prepared (D : PreparedDepthBound) (base : RoundState) :
    Nonempty (ReadyRound base) := by
  classical
  let init := state_stock base base.seedKept
  obtain ⟨A,c,n,ca,LA,lowA⟩ := prepare_stock_block_carry init base.cut base.pending
  let O := A.time.ordinary
  let New := Deferrals n O base.paid
  let W₀ := unionWait base.waiting New
  let plan := roundPlan base.entries base.cut n base.waiting New
  let need := unpaidInputs base n O
  let tasks := newDeferrals n New
  let all := need ++ tasks.map (fun p => mul p.1 p.2)
  obtain ⟨S,caS,only,located⟩ := A.locate_finite_carry all
  have LS := preserve_layer_for_new_heads LA S.valid.good caS.grow only
  have locate (x : P) (h : x ∈ need) : ∃ r, S.board x r :=
    located x (List.mem_append_left _ h)
  have small : ∀ x ∈ need, ∃ r, S.board x r ∧ 10*r.2<c.val :=
    D base A S c n LA ca lowA only caS.grow locate
  have cBig : 1<c.val := by
    obtain ⟨r,_,v⟩ := LA.active
    have h := A.valid.depth c _ v (by simp [down])
    change 100*(r.2+1+1)<c.val at h
    omega
  have beforeSlots : ∀ x ∈ need, ∃ s, S.board x s ∧ (down s 1).2<c.val := by
    intro x hx
    obtain ⟨s,hs,dep⟩ := small x hx
    exact ⟨s,hs,by change s.2+1<c.val; omega⟩
  obtain ⟨T,csT,LT,links,lowT⟩ := link_prepared_inputs_carry S LS need beforeSlots
  have caT := ca.trans (caS.trans csT)
  have lowS : AllNewShallow A.board S.board c := by
    intro x r h no
    rw [only x r h no]
    exact c.property
  have lowInit := all_new_shallow_comp lowA (all_new_shallow_comp lowS lowT)
  have priorReserve : ProtectedReservations T.board c.val base.paid base.waiting := by
    refine grow_protected_reservations LT.ext (show max base.cut 2 ≤ c.val by
      have := LT.increasing
      omega) base.reserved (fun _ _ h => h) ?_
    intro v s h no big
    exact False.elim (Nat.not_lt_of_ge big (lowInit v s h no))
  have notOld : ¬ Before (toBoard base.entries) base.cut n := by
    intro old
    obtain ⟨u,h,lt⟩ := old
    have e := link_value_unique T.valid.good (liftLink LT.ext h) LT.active
    subst u
    have := LT.increasing
    omega
  have heads : ∀ p ∈ tasks, T.board (mul p.1 p.2) ((mul p.1 p.2).val,0) := by
    rintro ⟨a,b⟩ h
    obtain ⟨_,hs,eligible⟩ := mem_newDeferrals.mp h
    have loc : ∃ r, S.board (mul a b) r :=
      located (mul a b) (List.mem_append_right _ (List.mem_map.mpr ⟨(a,b),h,rfl⟩))
    obtain ⟨r,ar⟩ := loc
    have placed := csT.grow ar
    have ord : T.time.ordinary (add a b) := hs.symm ▸ (caS.trans csT).ordinary _ eligible.2.1
    have depth := ordinary_sum_has_head_product T.valid.geometricIsolation T.valid.ordinaryMin ord placed
    have rh := T.valid.heads _ _ placed
    have e : r=(r.1,0) := Prod.ext rfl depth
    rw [← e] at rh
    have eqv := T.valid.good.disjoint placed rh
    have eq : (a.val*b.val)=max 1 r.1 := congrArg Subtype.val eqv
    have sb := prod_bound a.val b.val a.property b.property
    have lg := T.valid.ordinaryMin _ ord
    change 6<a.val+b.val at lg
    have re : r=((mul a b).val,0) := Prod.ext (by change r.1=a.val*b.val; omega) depth
    exact re ▸ placed
  have empty : ∀ p ∈ tasks, EmptySlot T.board (deferralSlot c p) := by
    rintro ⟨a,b⟩ h
    exact newDeferral_empty h (fun _ _ h => h.2.2) LT.active notOld (heads _ h)
      T.valid.good T.valid.separated base.roundFacts.history base.roundFacts.waitSeen
      base.paidSym base.waitSym
      (base.originalPaid _ _ (by unfold SeedPaid; decide))
      (base.originalPaid _ _ (by unfold SeedPaid; decide))
      priorReserve (Nat.le_refl _)
  obtain ⟨E,ctE,LE,deferred,written⟩ :=
    sweep_new_deferrals T LT New (Deferrals.symmetric base.paidSym) heads empty
  have ae := (caS.trans csT).trans ctE
  have ce := ca.trans ae
  have tag : ∀ a b, W₀ a b → E.time.ordinary (add a b) := by
    rintro a b (old|newH)
    · exact ce.ordinary _ (base.waitOrdinary _ _ old)
    · exact newH.1.symm ▸ ae.ordinary _ newH.2.1
  have real : ∀ a b, W₀ a b → reverse_wait_value E.board a b := by
    rintro a b (old|newH)
    · exact reverse_wait_lift ce.grow (base.waitRecord _ _ old)
    · exact deferred _ _ newH.1 newH
  have reserve : ProtectedReservations E.board c.val base.paid W₀ := by
    refine grow_protected_reservations ctE.grow (Nat.le_refl _) priorReserve
      (fun _ _ h => seed_role_union h) ?_
    intro v s h no _
    obtain ⟨⟨a,b⟩,mem,eq⟩ := List.mem_map.mp (written v s h no)
    have e := newDeferral_address mem LT.active (heads _ mem)
    have elig := (mem_newDeferrals.mp mem).2.2
    exact ⟨_,_,eq ▸ lift_protected_address ctE.grow e,
      .reverse a b ⟨rfl,rfl⟩ (Or.inr elig)⟩
  have nf : ∀ a b, W₀ a b → NonFork (add a b) (mul a b) := by
    intro a b h p
    have bnd := E.valid.ordinaryMin _ (tag _ _ h)
    rcases p with ⟨e,_⟩|⟨e,_⟩ <;> omega
  have closed : ChainClosed (fun a b => (a,b) ∈ plan) := round_plan_closed nf
  let phase := WorkPhase.start closed New E LE (Deferrals.symmetric base.paidSym)
    (fun _ _ h => h.2.2) (fun _ _ h => h.1) tag real
    (fun a b h k => by obtain ⟨U,r⟩ := base.terminal a b h k; exact ⟨U,ce.terminal _ _ _ r⟩) reserve
  have phaseStock : phase.stock = E := rfl
  have inputs (a b : P) (member : (a,b) ∈ plan) (openP : ¬ base.paid a b) :
      ∀ x ∈ pointInputs (a,b), ∃ r v, E.board x r ∧ Link E.board x v ∧ 10*r.2<c.val := by
    intro x hx
    have m : x ∈ need := pointInput_in_all (mem_unpaid.mpr ⟨member,openP⟩) hx
    obtain ⟨r,hr,dep⟩ := small x m
    obtain ⟨v,hv⟩ := links x m
    exact ⟨r,v,ctE.grow (csT.grow hr),liftLink ctE.grow hv,dep⟩
  have symmetry : SymmetricPairs W₀ :=
    fun a b h => h.imp (base.waitSym a b) (Deferrals.symmetric base.paidSym a b)
  have gap : ∀ a b, W₀ a b → ¬ child W₀ a b :=
    fun _ _ h w => ordinary_wait_gap E.valid.ordinaryLabel E.valid.geometricIsolation _ _ (tag _ _ h) (tag _ _ w)
  refine ⟨⟨c,n,O,phase,?_,(fun x h => phaseStock.symm ▸ ae.ordinary x h),?_,?_,?_,?_⟩⟩
  · exact fun a b h => ca.ordinary _ (base.waitOrdinary a b h)
  · intro a b h u
    have h' (x : P) (p : x ∈ pointInputs (a,b)) : phase.input x := by
      obtain ⟨r,v,s,j,d⟩ := inputs a b h u x p
      exact ⟨r,v,phaseStock.symm ▸ s,phaseStock.symm ▸ j,by omega⟩
    exact ⟨h' a (by simp [pointInputs]),h' b (by simp [pointInputs]),
      h' (add a b) (by simp [pointInputs]),h' (mul a b) (by simp [pointInputs])⟩
  · intro a b h u
    obtain ⟨r,_,s,_,d⟩ := inputs a b h u a (by simp [pointInputs])
    exact ⟨r,phaseStock.symm ▸ s,d⟩
  · intro a b h u
    obtain ⟨r,_,s,_,d⟩ := inputs a b h u b (by simp [pointInputs])
    exact ⟨r,phaseStock.symm ▸ s,d⟩
  · intro a b w h
    exact mem_joinedFinset.mpr (joined_saturated symmetry gap _ _ (mem_joinedFinset.mp h) w)

theorem original_of_prepared_depths (Depth : PreparedDepthBound) :
    ∃ f : P → P, Ratio f ∧ Function.Injective f :=
  original_of_ready_rounds (planned_inputs_bound_of_prepared Depth)

end Iteration

#print axioms Iteration.planned_inputs_bound_of_prepared
#print axioms Iteration.original_of_prepared_depths

