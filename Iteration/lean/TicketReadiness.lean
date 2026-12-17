import RoundState

namespace Iteration

-- The readiness proof is usable during a live round, before the
-- next complete RoundFacts record is available.
structure TicketBook where
  entries : List Entry
  clock : TimeLedger entries
  stamps : List Stamp
  paid : Rel2
  waiting : Rel2
  good : Good (toBoard entries)
  values : LabelValues (toBoard entries)
  geometricIsolation : OrdinaryIsolated (toBoard entries) clock.ordinary
  ordinaryLabel : ∀ x, clock.ordinary x → Label (toBoard entries) x
  stampOrigin : ∀ k ∈ stamps, Nonempty (StampOrigin clock k)
  originalPaid : ∀ a b, SeedPaid a b → paid a b
  waitOrdinary : ∀ a b, waiting a b → clock.ordinary (add a b)
  waitRecord : ∀ a b, waiting a b → reverse_wait_value (toBoard entries) a b
  terminal : ∀ a b, paid a b → ¬ child paid a b →
    ∃ U, TerminalRecord clock stamps (add a b) (mul a b) U

def RoundState.ticketBook (s : RoundState) : TicketBook :=
  ⟨s.entries,s.clock,s.stamps,s.paid,s.waiting,s.good,s.values,s.geometricIsolation,
    s.ordinaryLabel,s.stampOrigin,s.originalPaid,s.waitOrdinary,s.waitRecord,s.terminal⟩


theorem TicketBook.timeline_for_stamp (S : TicketBook) {k : Stamp} (mem : k ∈ S.stamps) :
    ∃ origin : StampOrigin S.clock k,
      StampTimeline (toBoard S.entries) k S.clock.age
        (S.clock.age origin.value) origin.value.val S.clock.ordinary := by
  obtain ⟨w⟩ := S.stampOrigin k mem
  refine ⟨w,?_⟩
  let s : Slot := (w.slot.1,w.slot.2-1)
  have eq : down s 1=w.slot := by
    refine Prod.ext rfl ?_
    change w.slot.2-1+1=w.slot.2
    have := w.depthPositive
    omega
  have placed : toBoard S.entries w.value (down s 1) := eq.symm ▸ w.lab
  have dk : k.depth=(down s 1).2 := eq.symm ▸ w.depth
  exact S.clock.rules.forStamp placed w.agePositive w.bound dk

theorem TicketBook.neighborhood_sum_exclusion (S : TicketBook) :
    SumAfterPairExclusion (toBoard S.entries) S.clock.ordinary := by
  intro a b h lab
  have pp := (mul a b).property
  have ap := a.property
  have bp := b.property
  rcases h with h|h
  · have e := S.geometricIsolation a b (add a b) (add (add a b) (mul a b)) h lab
      (Or.inl rfl) (Or.inr (Or.inl rfl))
    have eq := congrArg Subtype.val e
    change a.val+b.val=(a.val+b.val)+(mul a b).val at eq
    omega
  · have e := S.geometricIsolation a b (mul a b) (add (add a b) (mul a b)) h lab
      (Or.inr rfl) (Or.inr (Or.inl rfl))
    have eq := congrArg Subtype.val e
    change (mul a b).val=(a.val+b.val)+(mul a b).val at eq
    omega

-- The numerical data for a single or a joined payment, with matching
-- continuation and label facts in the live board.
def DeferredData (S : TicketBook) (a b : P) (g y : Nat) : Prop :=
  ContinuationReady (toBoard S.entries) a b g y ∧
    ((g=1 ∧ y=0) ∨
      (g=q ((b.val+a.val)*(b.val*a.val)) ∧ 3≤g ∧
      (∀ j : Nat, 2*y≠j^2) ∧
      (2*(q (b.val*a.val)*g))^2<2*y ∧ ¬128∣b.val+a.val)) ∧
    (g≠1 → Label (toBoard S.entries) (add b a))

theorem TicketBook.defer_data {S : TicketBook} {a b : P} :
    ∃ g y, DeferredData S a b g y ∧ (S.waiting a b ↔ g≠1) := by
  classical
  by_cases w : S.waiting a b
  · obtain ⟨Y,j,large⟩ := S.waitRecord a b w
    obtain ⟨⟨y,e⟩,nSq⟩ := S.values Y (jump_is_label j)
    let g := q ((a.val+b.val)*(a.val*b.val))
    have ab : 2≤a.val+b.val := by have := a.property; have := b.property; omega
    have mult : 1≤a.val*b.val := Nat.mul_pos a.property b.property
    have gg : 3≤g := q_ge_three (Nat.mul_le_mul ab mult)
    have lab := S.ordinaryLabel _ (S.waitOrdinary _ _ w)
    have low := S.clock.rules.low _ (S.waitOrdinary _ _ w)
    refine ⟨g,y,⟨.joined Y j e,Or.inr ⟨?_,gg,?_,?_,?_⟩,?_⟩,⟨(fun _ => by omega),(fun _ => w)⟩⟩
    · simp [g,Nat.add_comm,Nat.mul_comm]
    · exact fun i hi => nSq i (e.trans hi)
    · simpa only [← e,Nat.mul_comm b.val a.val] using large
    · simpa only [Nat.add_comm b.val a.val] using low
    · exact fun _ => (add_input_comm a b) ▸ lab
  · exact ⟨1,0,⟨.single,Or.inl ⟨rfl,rfl⟩,fun h => False.elim (h rfl)⟩,⟨(fun h => False.elim (w h)),(fun h => False.elim (h rfl))⟩⟩

theorem link_value_unique {B : Board} {x u v : P} (g : Good B)
    (first : Link B x u) (second : Link B x v) : u=v := by
  obtain ⟨s,hx,hu⟩ := first
  obtain ⟨t,hy,hv⟩ := second
  have e := g.unique hx hy
  subst t
  exact g.disjoint hu hv

theorem protected_exponent_link {B : Board} {a b v : P} {s : Slot}
    (g : Good B) (addr : ProtectedAddress B a b s) (l : Link B b v) : v.val≤s.2 := by
  obtain ⟨r,t,w,_,hb,hw,_,rfl⟩ := addr
  have e := link_value_unique g l ⟨t,hb,hw⟩
  subst v
  change w.val≤r.2+w.val
  omega

theorem TicketBook.diagonal_ticket {S : TicketBook} {a : P} {g y : Nat} {sx sw : Slot}
    (openP : ¬ S.paid a a) (deferred : DeferredData S a a g y)
    (addrX : ProtectedAddress (toBoard S.entries) (add a a) (mul a a) sx)
    (addrW : ProtectedAddress (toBoard S.entries) a a sw) :
    Ticket a.val a.val g y 1 0 sx.2 sw.2 S.stamps := by
  have m := ready_diag_mode (B:=toBoard S.entries) (S.originalPaid _ _ (by unfold SeedPaid; decide)) openP
  refine ⟨a.property,a.property,Or.inl ⟨rfl,rfl,m.2⟩,deferred.2.1,?_,?_,?_⟩
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    exact tl.short_of_shallow_address addrX h
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    exact tl.short_of_shallow_address addrW h
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    exact Or.inl (tl.short_of_shallow_address addrW h)

theorem TicketBook.root_ticket {S : TicketBook} {a b U vA vB : P} {g y u : Nat} {sx sw : Slot}
    (diff : a≠b) (deferred : DeferredData S a b g y)
    (uJump : Jump (toBoard S.entries) b a U) (uValue : U.val=2*u)
    (lA : Link (toBoard S.entries) a vA) (lB : Link (toBoard S.entries) b vB)
    (order : vA.val≤vB.val)
    (addrX : ProtectedAddress (toBoard S.entries) (add a b) (mul a b) sx)
    (addrW : ProtectedAddress (toBoard S.entries) a b sw) :
    Ticket b.val a.val g y 2 u sx.2 sw.2 S.stamps := by
  have ns := (S.values U (jump_is_label uJump)).2
  refine ⟨b.property,a.property,Or.inr ⟨rfl,fun j h => ns j (uValue.trans h),
    by simpa only [Nat.mul_comm a.val b.val] using off_diag_mode diff⟩,deferred.2.1,?_,?_,?_⟩
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    simpa only [mul,Nat.mul_comm a.val b.val] using tl.short_of_shallow_address addrX h
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    exact tl.short_of_shallow_address addrW h
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    have upper := protected_exponent_link S.good addrW lB
    exact Or.inl (tl.short_of_small_link lA (by omega))

theorem TicketBook.incoming_ticket {S : TicketBook} {a b p q' : P} {g y : Nat} {sx sw : Slot}
    (diff : a≠b) (deferred : DeferredData S a b g y)
    (parent : OrientedParent p q' b a) (already : S.paid p q') (notChild : ¬ child S.paid p q')
    (addrX : ProtectedAddress (toBoard S.entries) (add a b) (mul a b) sx)
    (addrW : ProtectedAddress (toBoard S.entries) a b sw) :
    ∃ u, NumeratorReady (toBoard S.entries) a b 2 u ∧
      Ticket b.val a.val g y 2 u sx.2 sw.2 S.stamps := by
  obtain ⟨U,tr⟩ := S.terminal p q' already notChild
  have uJump : Jump (toBoard S.entries) b a U := parent.1 ▸ parent.2 ▸ tr.atSlot
  obtain ⟨⟨u,eq⟩,ns⟩ := S.values U (jump_is_label uJump)
  refine ⟨u,.forward U uJump eq,⟨b.property,a.property,
    Or.inr ⟨rfl,fun j h => ns j (eq.trans h),
    by simpa only [Nat.mul_comm a.val b.val] using off_diag_mode diff⟩,deferred.2.1,?_,?_,?_⟩⟩
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    simpa only [mul,Nat.mul_comm a.val b.val] using tl.short_of_shallow_address addrX h
  · intro k mem h
    obtain ⟨_,tl⟩ := S.timeline_for_stamp mem
    exact tl.short_of_shallow_address addrW h
  · intro k mem h
    obtain ⟨origin,tl⟩ := S.timeline_for_stamp mem
    have older : (S.clock.age b < S.clock.age U ∧ S.clock.age a < S.clock.age U) ∨
        (S.clock.age b < S.clock.age origin.value ∧ S.clock.age a < S.clock.age origin.value) := by
      have prop := tr.knownEarlier
      rw [parent.1,parent.2] at prop
      exact prop.imp_right (fun seed =>
        ⟨by rw [seed.1]; exact origin.agePositive,by rw [seed.2.1]; exact origin.agePositive⟩)
    exact Or.inr (tl.incoming_ticket_second S.neighborhood_sum_exclusion parent.1 parent.2
      uJump u 2 g eq older (tr.beatsOld k mem origin) deferred.2.2 addrW h)

end Iteration

#print axioms Iteration.TicketBook.timeline_for_stamp
#print axioms Iteration.TicketBook.diagonal_ticket
#print axioms Iteration.TicketBook.root_ticket
#print axioms Iteration.TicketBook.incoming_ticket

