import WorkPhase
import StockCarry
import WaitSweep

namespace Iteration

theorem WorkPhase.remaining_at_end {base : RoundState} {c n : P} {O : P → Prop}
    {Q : WorkPhase base c n (roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid))
      (unionWait base.waiting (Deferrals n O base.paid))}
    (paidAll : ∀ a b, (a,b) ∈ roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid) →
      Q.paid a b) :
    Q.waiting = Remaining
      (recordDone base.paid (roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid)))
      base.waiting (Deferrals n O base.paid) := by
  have finish := Q.paid_at_end paidAll
  funext a b
  exact propext (by simpa only [finish] using Q.waitsExact a b)

-- Reassemble the actual next RoundState from a paid finite phase, not
-- just an abstract Advance witness. Shallow fair-cover writes retain
-- the stock and all real terminal/reservation facts.
theorem WorkPhase.close_round {base : RoundState} {c n : P} {O : P → Prop}
    (Q : WorkPhase base c n (roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid))
      (unionWait base.waiting (Deferrals n O base.paid)))
    (oldWaitTag : ∀ a b, base.waiting a b → O (add a b))
    (ordinaryKeeps : ∀ x, O x → Q.stock.time.ordinary x)
    (paidAll : ∀ a b, (a,b) ∈ roundPlan base.entries base.cut n base.waiting (Deferrals n O base.paid) →
      Q.paid a b) (x : P) :
    ∃ t : RoundState, t.cut=c.val+1 ∧
      Layer (toBoard base.entries) (toBoard t.entries) base.cut c n ∧
      (x.val≤base.cut → ∃ v, Link (toBoard t.entries) x v) := by
  obtain ⟨E,carry,layer,coverage,onlyShallow,pending⟩ :=
    stock_finish_round_carry (x:=x) Q.stock Q.layer
  have ordinaryE : ∀ x, O x → E.time.ordinary x := fun x h => carry.ordinary x (ordinaryKeeps x h)
  have facts := complete_round_plan base.roundFacts layer base.paidSym base.waitSym
    (fun x h => E.valid.ordinaryLabel x (ordinaryE x h))
    (fun x h => E.valid.ordinaryMin x (ordinaryE x h))
    (fun a b o x h lab anchor neigh => E.valid.geometricIsolation a b o x (ordinaryE o h) lab anchor neigh)
    oldWaitTag (fun a b h => liftDone carry.grow (Q.paidReal a b (paidAll a b h)))
  have full : RoundFacts E.board (c.val+1) Q.paid Q.waiting := by
    obtain ⟨_,f⟩ := facts
    have paidEq := Q.paid_at_end paidAll
    have waitEq := Q.remaining_at_end paidAll
    rw [← waitEq,← paidEq] at f
    exact f
  have reserve : ProtectedReservations E.board (max (c.val+1) 2) Q.paid Q.waiting := by
    apply grow_protected_reservations carry.grow (show c.val≤max (c.val+1) 2 by omega) Q.reserved
      (fun _ _ h => h)
    intro v s board no ge
    have depth := onlyShallow v s board no
    omega
  let t : RoundState :=
    { entries := E.entries, cut := c.val+1, clock := E.time, stamps := E.marks
      paid := Q.paid, waiting := Q.waiting
      good := E.valid.good, heads := E.valid.heads, depth := E.valid.depth
      values := E.valid.values, separated := E.valid.separated
      ordinaryLabel := E.valid.ordinaryLabel, kinds := E.valid.kinds
      seedKept := E.valid.seedKept, seedBirth := E.valid.seedBirth, ordinaryAge := E.valid.ordinaryAge,
      ordinaryBig := E.valid.ordinaryBig, ordinaryMin := E.valid.ordinaryMin
      cohortApart := E.valid.cohortApart, cohortPure := E.valid.cohortPure
      geometricIsolation := E.valid.geometricIsolation, divDepth := E.valid.divDepth
      stampOrigin := E.valid.stampOrigin, stamped := E.valid.stamped
      reserved := reserve, roundFacts := full, paidSym := Q.paidSym, waitSym := Q.waitSym
      originalPaid := fun a b h => Q.keep a b (base.originalPaid a b h)
      waitOrdinary := fun a b h => carry.ordinary _ (Q.waitTag a b h)
      waitRecord := fun a b h => reverse_wait_lift carry.grow (Q.waitReal a b h)
      terminal := fun a b h notChild => by
        obtain ⟨U,z⟩ := Q.terminal a b h notChild
        exact ⟨U,carry.terminal _ _ _ z⟩
      pending := pending }
  exact ⟨t,rfl,layer,coverage⟩

end Iteration

#print axioms Iteration.WorkPhase.close_round

