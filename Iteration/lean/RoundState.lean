import StateLedger
import SeedStart
import PointReadiness
import RoundLogic

namespace Iteration

def reverse_wait_value (B : Board) (a b : P) : Prop :=
  ∃ Y : P, Jump B (mul a b) (add a b) Y ∧
    (2*(q (a.val*b.val)*q ((a.val+b.val)*(a.val*b.val))))^2<Y.val

structure StampOrigin {l : List Entry} (time : TimeLedger l) (k : Stamp) where
  value : P
  slot : Slot
  lab : toBoard l value slot
  depthPositive : 0<slot.2
  bound : k.bound=time.capAt (time.age value)
  depth : k.depth=slot.2
  agePositive : 0<time.age value
  divides : k.r∣value.val

-- Exact data retained for an output still needed as the next numerator.
-- The seed alternative has age zero, preceding every ordinary stamp.
structure TerminalRecord {l : List Entry} (time : TimeLedger l)
    (K : List Stamp) (a b U : P) : Prop where
  atSlot : Jump (toBoard l) a b U
  knownEarlier : (time.age a < time.age U ∧ time.age b < time.age U) ∨
    (time.age a=0 ∧ time.age b=0 ∧ time.age U=0)
  beatsOld : ∀ k ∈ K, ∀ origin : StampOrigin time k,
    time.age origin.value < time.age U → ¬ k.r∣U.val

structure RoundState where
  entries : List Entry
  cut : Nat
  clock : TimeLedger entries
  stamps : List Stamp
  paid : Rel2
  waiting : Rel2
  good : Good (toBoard entries)
  heads : Headed (toBoard entries)
  depth : ShallowLabels (toBoard entries)
  values : LabelValues (toBoard entries)
  separated : LabelsSeparated (toBoard entries)
  ordinaryLabel : ∀ x, clock.ordinary x → Label (toBoard entries) x
  kinds : ∀ x, Label (toBoard entries) x → clock.ordinary x ∨ Label seed x
  seedKept : Ext seed (toBoard entries)
  seedBirth : ∀ x s, seed x s → clock.age x=0
  ordinaryAge : ∀ x, clock.ordinary x → 0<clock.age x
  ordinaryBig : ∀ x, clock.ordinary x → (100 * clock.capAt (clock.age x))^20 < x.val
  ordinaryMin : ∀ x, clock.ordinary x → 6<x.val
  cohortApart : ∀ x y, clock.ordinary x → clock.ordinary y →
    clock.age x=clock.age y → x.val<y.val → Apart x.val y.val
  cohortPure : ∀ v x s, clock.ordinary v → toBoard entries x s → clock.age v=clock.age x → 0<s.2
  geometricIsolation : OrdinaryIsolated (toBoard entries) clock.ordinary
  divDepth : DivDepth (toBoard entries) clock.ordinary
  stampOrigin : ∀ k ∈ stamps, Nonempty (StampOrigin clock k)
  stamped : OldStamps (toBoard entries) clock.ordinary stamps
  reserved : ProtectedReservations (toBoard entries) (max cut 2) paid waiting
  roundFacts : RoundFacts (toBoard entries) cut paid waiting
  paidSym : SymmetricPairs paid
  waitSym : SymmetricPairs waiting
  originalPaid : ∀ a b, SeedPaid a b → paid a b
  waitOrdinary : ∀ a b, waiting a b → clock.ordinary (add a b)
  waitRecord : ∀ a b, waiting a b → reverse_wait_value (toBoard entries) a b
  terminal : ∀ a b, paid a b → ¬ child paid a b →
    ∃ U, TerminalRecord clock stamps (add a b) (mul a b) U
  pending : ∃ c : P, cut≤c.val ∧ Label (toBoard entries) c

theorem seed_before_one (x : P) : ¬ Before seed 1 x := by
  rintro ⟨v,_,lt⟩
  have := v.property
  omega

theorem seed_round_facts : RoundFacts seed 1 SeedPaid SeedNoWait := by
  have eq : Before seed 1 = (fun _ => False) := funext
    (fun x => propext ⟨seed_before_one x,False.elim⟩)
  refine ⟨seed_frontier,eq.symm ▸ seed_history,?_ ,fun _ _ h => seed_paid_done h⟩
  exact fun _ _ h => False.elim h

noncomputable def seedState : RoundState where
  entries := entries
  cut := 1
  clock := seedLedger
  stamps := []
  paid := SeedPaid
  waiting := SeedNoWait
  good := seed_valid
  heads := seed_headed
  depth := seed_shallow
  values := by
    intro v hv
    obtain ⟨s,hs⟩ := hv
    exact ⟨(seed_label_bounds hs).1,seed_label_nonsquare ⟨s,hs⟩⟩
  separated := seed_labels_separated
  ordinaryLabel := fun _ h => False.elim h
  kinds := fun _ h => Or.inr h
  seedKept := fun _ _ h => h
  seedBirth := fun _ _ _ => rfl
  ordinaryAge := fun _ h => False.elim h
  ordinaryBig := fun _ h => False.elim h
  ordinaryMin := fun _ h => False.elim h
  cohortApart := fun _ _ h _ _ _ => False.elim h
  cohortPure := fun _ _ _ h _ _ => False.elim h
  geometricIsolation := fun _ _ _ _ h _ _ _ => False.elim h
  divDepth := fun _ _ _ _ h _ _ _ _ => False.elim h
  stampOrigin := fun k hk => False.elim (List.not_mem_nil hk)
  stamped := fun _ _ h _ => False.elim h
  reserved := seed_protected_reservations
  roundFacts := seed_round_facts
  paidSym := seed_paid_symmetric
  waitSym := fun _ _ h => False.elim h
  originalPaid := fun _ _ h => h
  waitOrdinary := fun _ _ h => False.elim h
  waitRecord := fun _ _ h => False.elim h
  terminal := by
    intro a b settled _
    obtain ⟨u,v,U,_,_,form,_⟩ := seed_paid_done settled
    exact ⟨U,⟨form,Or.inr ⟨rfl,rfl,rfl⟩,fun _ h => False.elim (List.not_mem_nil h)⟩⟩
  pending := seed_pending

-- It suffices to build the new well-formed state with the active link,
-- no smaller new label, and one requested input covered. No additional
-- mathematical assumptions are introduced into the original proposition.
def RoundExtension : Prop :=
  ∀ (s : RoundState) (x : P), ∃ (t : RoundState) (c n : P),
    t.cut=c.val+1 ∧ Layer (toBoard s.entries) (toBoard t.entries) s.cut c n ∧
    (x.val≤s.cut → ∃ v, Link (toBoard t.entries) x v)

theorem machine_of_roundExtension (step : RoundExtension) : Nonempty (Machine RoundState) := by
  refine ⟨⟨RoundState.entries,RoundState.cut,seedState,rfl,rfl,RoundState.good,?_⟩⟩
  intro s x
  obtain ⟨t,c,n,eq,L,covered⟩ := step s x
  refine ⟨t,c.val,eq,layer_advance s.roundFacts.frontier L ?_,covered⟩
  intro a h
  have active : Seen (Before (toBoard s.entries) s.cut) n n := Or.inr rfl
  have after := before_after_layer s.roundFacts.frontier L
  have aOld : Before (toBoard t.entries) t.cut a := eq.symm ▸ (after a).mpr h
  have nOld : Before (toBoard t.entries) t.cut n := eq.symm ▸ (after n).mpr active
  exact t.roundFacts.paidReal n a (t.roundFacts.history.pairs n a nOld aOld)

theorem original_of_roundExtension (step : RoundExtension) :
    ∃ f : P → P, Ratio f ∧ Function.Injective f := by
  obtain ⟨M⟩ := machine_of_roundExtension step
  obtain ⟨f,solves,inj⟩ := machine_suffices M
  exact ⟨f,(exact_ratio f).mpr solves,fun {x y} => inj x y⟩

end Iteration

#check Iteration.RoundExtension
#print axioms Iteration.seedState
#print axioms Iteration.machine_of_roundExtension
#print axioms Iteration.original_of_roundExtension

