import BirthBlock
import RoundOrder
import Reservations

namespace Iteration

def Deferrals (n : P) (O : P → Prop) (D : Rel2) : Rel2 :=
  fun a b => add a b=n ∧ O n ∧ ¬ D a b

theorem add_input_comm (a b : P) : add a b=add b a :=
  Subtype.eq (Nat.add_comm _ _)

theorem Deferrals.symmetric {n : P} {O : P → Prop} {D : Rel2} (sym : SymmetricPairs D) :
    SymmetricPairs (Deferrals n O D) := by
  intro a b h
  exact ⟨(add_input_comm _ _).trans h.1,h.2.1,fun p => h.2.2 (sym _ _ p)⟩

theorem history_chain_closed {Old : P → Prop} {D W : Rel2}
    (hist : History Old D W) (sym : SymmetricPairs D) : ChainClosed D := by
  intro a b x y h p
  induction p with
  | here => exact h
  | next _ ih => exact ih (hist.back _ _ h)
  | swap _ ih => exact ih (sym _ _ h)

theorem ordinary_wait_gap {B : Board} {O : P → Prop}
    (lab : ∀ x, O x → Label B x) (iso : OrdinaryIsolated B O)
    (a b : P) : O (add a b) → ¬ O (add (add a b) (mul a b)) := by
  intro ho hn
  have h := iso a b (add a b) (add (add a b) (mul a b)) ho (lab _ hn)
    (Or.inl rfl) (Or.inr (Or.inl rfl))
  have eq := congrArg Subtype.val h
  change a.val+b.val=(a.val+b.val)+(mul a b).val at eq
  have pos := (mul a b).property
  omega

theorem deferral_plan_record {l E : List Entry} {cut : Nat} {n : P}
    {D Wait : Rel2} {O : P → Prop} (hist : History (Before (toBoard l) cut) D Wait)
    (symD : SymmetricPairs D) (symW : SymmetricPairs Wait)
    (ordinaryLabel : ∀ x, O x → Label (toBoard E) x)
    (ordinaryLarge : ∀ x, O x → 6<x.val)
    (iso : OrdinaryIsolated (toBoard E) O)
    (waitTag : ∀ a b, Wait a b → O (add a b)) :
    Round (Before (toBoard l) cut) D Wait n
      (recordDone D (roundPlan l cut n Wait (Deferrals n O D))) (Deferrals n O D) O := by
  have tag : ∀ a b, unionWait Wait (Deferrals n O D) a b → O (add a b) := by
    rintro a b (h|h)
    · exact waitTag a b h
    · exact h.1 ▸ h.2.1
  refine round_plan_record (history_chain_closed hist symD) ?_ ?_ ?_ tag
    (ordinary_wait_gap ordinaryLabel iso)
  · rintro a b (old|newH)
    · exact hist.pending a b old
    · exact newH.2.2
  · intro a b h bad
    have g := ordinaryLarge _ (tag a b h)
    rcases bad with ⟨eq,_⟩|⟨eq,_⟩ <;> omega
  · rintro a b (old|newH)
    · exact Or.inl (symW a b old)
    · exact Or.inr (Deferrals.symmetric symD a b newH)

structure RoundFacts (E : Board) (cut : Nat) (D W : Rel2) : Prop where
  frontier : Frontier E cut
  history : History (Before E cut) D W
  waitSeen : WaitSeen (Before E cut) W
  paidReal : ∀ a b, D a b → Done E a b

-- Concrete logical transition: a correctly placed round plan supplies
-- the board-level Advance and restores the tracked History. No arithmetic
-- condition from the original equation is weakened here.
theorem complete_round_plan {l E : List Entry} {cut : Nat} {c n : P} {D W : Rel2}
    {O : P → Prop} (prev : RoundFacts (toBoard l) cut D W)
    (layer : Layer (toBoard l) (toBoard E) cut c n)
    (symD : SymmetricPairs D) (symW : SymmetricPairs W)
    (ordinaryLabel : ∀ x, O x → Label (toBoard E) x)
    (ordinaryLarge : ∀ x, O x → 6<x.val)
    (iso : OrdinaryIsolated (toBoard E) O)
    (waitTag : ∀ a b, W a b → O (add a b))
    (allPaid : ∀ a b, (a,b) ∈ roundPlan l cut n W (Deferrals n O D) → Done (toBoard E) a b) :
    let D' := recordDone D (roundPlan l cut n W (Deferrals n O D))
    let W' := Remaining D' W (Deferrals n O D)
    Advance (toBoard l) (toBoard E) cut c.val ∧ RoundFacts (toBoard E) (c.val+1) D' W' := by
  dsimp only
  have r := deferral_plan_record prev.history symD symW ordinaryLabel ordinaryLarge iso waitTag
    (E:=E) (n:=n)
  have equation : ∀ a b, recordDone D (roundPlan l cut n W (Deferrals n O D)) a b →
      Done (toBoard E) a b :=
    fun a b h => h.elim (fun old => liftDone layer.ext (prev.paidReal _ _ old)) (allPaid a b)
  have activeHist := round_history prev.history r
  have activeWait := wait_seen_after_round (n:=n) (New:=Deferrals n O D)
    (D':=recordDone D (roundPlan l cut n W (Deferrals n O D))) prev.waitSeen
    (fun _ _ h => h.1)
  have oldEq : Before (toBoard E) (c.val+1) = Seen (Before (toBoard l) cut) n := by
    funext x
    exact propext (before_after_layer prev.frontier layer x)
  refine ⟨layer_advance prev.frontier layer (fun a h => equation n a (r.left _ h)),?_⟩
  exact ⟨next_frontier prev.frontier layer,oldEq ▸ activeHist,oldEq ▸ activeWait,equation⟩

end Iteration

#print axioms Iteration.deferral_plan_record
#print axioms Iteration.complete_round_plan

