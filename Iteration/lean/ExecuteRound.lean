import RootPayment
import CloseRound

namespace Iteration

structure ReadyRound (base : RoundState) where
  c : P
  n : P
  ordinary : P → Prop
  phase : WorkPhase base c n
    (roundPlan base.entries base.cut n base.waiting (Deferrals n ordinary base.paid))
    (unionWait base.waiting (Deferrals n ordinary base.paid))
  originalWaitTag : ∀ a b, base.waiting a b → ordinary (add a b)
  originalOrdinary : ∀ x, ordinary x → phase.stock.time.ordinary x
  inputRoles : ∀ a b, (a,b) ∈ roundPlan base.entries base.cut n base.waiting
      (Deferrals n ordinary base.paid) → ¬ base.paid a b → phase.inputsAt a b
  leftDeep : ∀ a b, (a,b) ∈ roundPlan base.entries base.cut n base.waiting
      (Deferrals n ordinary base.paid) → ¬ base.paid a b → ∃ s, phase.stock.board a s ∧ 10*s.2<c.val
  rightDeep : ∀ a b, (a,b) ∈ roundPlan base.entries base.cut n base.waiting
      (Deferrals n ordinary base.paid) → ¬ base.paid a b → ∃ s, phase.stock.board b s ∧ 10*s.2<c.val
  partner : ∀ a b, unionWait base.waiting (Deferrals n ordinary base.paid) a b →
      (a,b) ∈ roundPlan base.entries base.cut n base.waiting (Deferrals n ordinary base.paid) →
      (add a b,mul a b) ∈ roundPlan base.entries base.cut n base.waiting (Deferrals n ordinary base.paid)

theorem WorkPhase.input_lift {base : RoundState} {c n a : P} {plan : Finset (P × P)}
    {W₀ : Rel2} {R S : WorkPhase base c n plan W₀}
    (e : Ext R.stock.board S.stock.board) (h : R.input a) :
    S.input a := by
  obtain ⟨s,v,row,link,depth⟩ := h
  exact ⟨s,v,e row,liftLink e link,depth⟩

theorem WorkPhase.inputsAt_lift {base : RoundState} {c n a b : P} {plan : Finset (P × P)}
    {W₀ : Rel2} {R S : WorkPhase base c n plan W₀}
    (e : Ext R.stock.board S.stock.board) (h : R.inputsAt a b) :
    S.inputsAt a b :=
  ⟨WorkPhase.input_lift e h.1,WorkPhase.input_lift e h.2.1,
    WorkPhase.input_lift e h.2.2.1,WorkPhase.input_lift e h.2.2.2⟩

theorem ReadyRound.execute {base : RoundState} (round : ReadyRound base) (x : P) :
    ∃ t : RoundState, t.cut=round.c.val+1 ∧
      Layer (toBoard base.entries) (toBoard t.entries) base.cut round.c round.n ∧
      (x.val≤base.cut → ∃ v, Link (toBoard t.entries) x v) := by
  let plan := roundPlan base.entries base.cut round.n base.waiting (Deferrals round.n round.ordinary base.paid)
  let W₀ := unionWait base.waiting (Deferrals round.n round.ordinary base.paid)
  let R : Type := {P : WorkPhase base round.c round.n plan W₀ //
    Ext round.phase.stock.board P.stock.board ∧
      ∀ x, round.ordinary x → P.stock.time.ordinary x}
  let init : R := ⟨round.phase,(fun _ _ h => h),round.originalOrdinary⟩
  let grow : R → R → Prop := fun P Q => Ext P.val.stock.board Q.val.stock.board
  have baseGrowth : ∀ r, grow r r := fun _ _ _ h => h
  have growthTrans : ∀ r s t, grow r s → grow s t → grow r t :=
    fun _ _ _ e f _ _ h => f (e h)
  have bornDeep {Q : R} {x : P} (hm : ∃ t, round.phase.stock.board x t ∧ 10*t.2<round.c.val)
      (s : Slot) (hx : Q.val.stock.board x s) : 10*s.2<round.c.val := by
    obtain ⟨t,ht,d⟩ := hm
    have equal := Q.val.stock.valid.good.unique hx (Q.property.1 ht)
    rwa [equal]
  have step : ∀ (Q : R) a b, (a,b) ∈ plan → ¬ Q.val.paid a b → ReadyFor Q.val.paid a b →
      ∃ Q' : R, grow Q Q' ∧
        (∀ x y, Q.val.paid x y → Q'.val.paid x y) ∧ Q'.val.paid a b := by
    intro Q a b h openP ready
    have unpaidStart : ¬ base.paid a b := fun init => openP (Q.val.keep _ _ init)
    have loc := WorkPhase.inputsAt_lift Q.property.1 (round.inputRoles _ _ h unpaidStart)
    have jloc : Q.val.waiting a b → Q.val.inputsAt (add a b) (mul a b) := by
      intro w
      have childUnpaid : ¬ child base.paid a b := fun init => openP (Q.val.keep _ _ (base.roundFacts.history.back _ _ init))
      exact WorkPhase.inputsAt_lift Q.property.1
        (round.inputRoles _ _ (round.partner _ _ ((Q.val.waitsExact a b).mp w).1 h) childUnpaid)
    obtain ⟨E,g,pmt,join⟩ := Q.val.pay_ready openP ready loc jloc
      (bornDeep (round.leftDeep _ _ h unpaidStart)) (bornDeep (round.rightDeep _ _ h unpaidStart))
    have member : g≠1 → (add a b,mul a b) ∈ plan := fun ng =>
      round.partner a b ((Q.val.waitsExact _ _).mp (join.mpr ng)).1 h
    let Q' : R := ⟨Q.val.pay pmt h ready join member,
      (fun _ _ h => pmt.grow (Q.property.1 h)),fun x h => pmt.ordinaryGrow x (Q.property.2 x h)⟩
    exact ⟨Q',pmt.grow,(fun _ _ old => Or.inl old),Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))⟩
  obtain ⟨Q,_,_,all⟩ := settle_ready_plan plan round.phase.planClosed
    (fun (Q : R) => Q.val.paid) grow baseGrowth growthTrans step init
  exact Q.val.close_round round.originalWaitTag Q.property.2 all x

theorem roundExtension_of_ready_rounds (prepare : ∀ s : RoundState, Nonempty (ReadyRound s)) :
    RoundExtension := by
  intro s x
  obtain ⟨round⟩ := prepare s
  obtain ⟨t,k,l,cover⟩ := round.execute x
  exact ⟨t,round.c,round.n,k,l,cover⟩

theorem original_of_ready_rounds (prepare : ∀ s : RoundState, Nonempty (ReadyRound s)) :
    ∃ f : P → P, Ratio f ∧ Function.Injective f :=
  original_of_roundExtension (roundExtension_of_ready_rounds prepare)

end Iteration

#print axioms Iteration.ReadyRound.execute
#print axioms Iteration.original_of_ready_rounds

