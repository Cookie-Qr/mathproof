import TerminalHistory

namespace Iteration

def CohortPurity {l : List Entry} (T : TimeLedger l) : Prop :=
  ∀ v x s, T.ordinary v → toBoard l x s → T.age v=T.age x → 0<s.2

theorem chronological_head_strict {l : List Entry} {T : TimeLedger l}
    (pure : CohortPurity T) {n v : P} {s : Slot}
    (head : toBoard l n s) (depth : s.2=0)
    (next : toBoard l v (down s 1)) (vOrd : T.ordinary v) :
    T.age n<T.age v := by
  have use : s=(down s 1 |>.1,0) := Prod.ext rfl depth
  have le := T.rules.columnAge n v (down s 1) (use ▸ head) next
  by_contra! ge
  have p := pure v n s vOrd head (by omega)
  omega

def NoMixedBatch (W : List Entry) : Prop :=
  ∀ v, Label (toBoard W) v → ∀ x s, toBoard W x s → 0<s.2

theorem ClockStep.keep_cohort_pure {l W : List Entry} {T : TimeLedger l} {T' : TimeLedger (l++W)}
    (H : ClockStep T T') (old : CohortPurity T)
    (oldLabel : ∀ x, T.ordinary x → Label (toBoard l) x)
    (appOrd : ∀ x, T'.ordinary x ↔ T.ordinary x ∨ Label (toBoard W) x)
    (notMixed : NoMixedBatch W) : CohortPurity T' := by
  intro v x s ord hx eq
  have slip : toBoard l x s ∨ toBoard W x s := by
    simpa only [toBoard_append,writeBoard] using hx
  rcases (appOrd v).mp ord with oldV|newV
  · obtain ⟨t,vt⟩ := oldLabel v oldV
    rw [H.ageOld _ _ vt] at eq
    rcases slip with oldX|newX
    · rw [H.ageOld _ _ oldX] at eq
      exact old v x s oldV oldX eq
    · rw [H.ageNew _ _ newX] at eq
      have := T.ageBound v _ vt
      omega
  · obtain ⟨t,vt⟩ := newV
    rw [H.ageNew _ _ vt] at eq
    rcases slip with oldX|newX
    · rw [H.ageOld _ _ oldX] at eq
      have := T.ageBound x _ oldX
      omega
    · exact notMixed v ⟨t,vt⟩ x s newX

theorem positive_writes_pure {W : List Entry} (fit : ∀ e ∈ W, 0<e.2.2) : NoMixedBatch W :=
  fun _ _ x s h => fit (x.val,s) h

theorem head_only_batch_pure (p : P) : NoMixedBatch [(p.val,(p.val,0))] := by
  rintro v ⟨s,h⟩
  have e : (v.val,down s 1)=(p.val,(p.val,0)) := by simpa [toBoard] using h
  have bad : s.2+1=0 := congrArg (fun k : Entry => k.2.2) e
  omega

end Iteration

#print axioms Iteration.chronological_head_strict
#print axioms Iteration.ClockStep.keep_cohort_pure

