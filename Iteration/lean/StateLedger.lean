import BirthBlock
import StampTimeline
import Iteration.Finite

namespace Iteration

structure TimeLedger (l : List Entry) where
  now : Nat
  age : P → Nat
  capAt : Nat → Nat
  ordinary : P → Prop
  ageBound : ∀ x s, toBoard l x s → age x≤now
  rules : BirthRules (toBoard l) age capAt 0 ordinary

noncomputable def markAge (A : P → Nat) (W : List Entry) (now : Nat) (x : P) : Nat := by
  classical
  exact if ∃ s, toBoard W x s then now+1 else A x

def markCap (C : Nat → Nat) (now M M' t : Nat) : Nat :=
  if t≤now then C t else if t=now+1 then M else M'

def markOrdinary (O : P → Prop) (W : List Entry) (x : P) : Prop :=
  O x ∨ Label (toBoard W) x

theorem markAge_new {A : P → Nat} {W : List Entry} {now : Nat} {x : P} {s : Slot}
    (h : toBoard W x s) : markAge A W now x = now+1 := by
  unfold markAge
  exact if_pos ⟨s,h⟩

theorem markAge_old {l W : List Entry} {A : P → Nat} {now : Nat} {x : P} {s : Slot}
    (fresh : ∀ a p q, toBoard l a p → toBoard W a q → False)
    (h : toBoard l x s) : markAge A W now x = A x := by
  unfold markAge
  exact if_neg (fun ⟨t,ht⟩ => fresh _ _ _ h ht)

-- This extends the actual chronological data on each appended batch.
-- Future budgets are reset to the new bound, while existing stamps'
-- age and budget are preserved exactly.
noncomputable def TimeLedger.makeNext {l W : List Entry} (old : TimeLedger l) (M M' : Nat)
    (oldCap : capBoard l M) (newCap : capBoard (l++W) M')
    (oldHeads : Headed (toBoard l)) (good : Good (toBoard (l++W)))
    (fresh : ∀ a p q, toBoard l a p → toBoard W a q → False)
    (value : ∀ v, Label (toBoard W) v → M<v.val)
    (low : ∀ v, Label (toBoard W) v → ¬128∣v.val)
    (depth : ∀ v w s, Label (toBoard W) v → toBoard W w s → s.2<v.val) :
    TimeLedger (l++W) := by
  have split {x s} (hx : toBoard (l++W) x s) : toBoard l x s ∨ toBoard W x s := by
    simpa only [toBoard_append,writeBoard] using hx
  have oldIn {x s} (hx : toBoard l x s) : toBoard (l++W) x s := by
    rw [toBoard_append]
    exact write_ext hx
  have ordinaryOld {x} (hx : Label (toBoard l) x) :
      markAge old.age W old.now x = old.age x ∧ old.age x≤old.now := by
    obtain ⟨s,hs⟩ := hx
    exact ⟨markAge_old fresh hs,old.ageBound _ _ hs⟩
  have ordinaryNew {x} (hx : Label (toBoard W) x) :
      markAge old.age W old.now x=old.now+1 := by
    obtain ⟨s,hs⟩ := hx
    exact markAge_new hs
  refine ⟨old.now+1, markAge old.age W old.now, markCap old.capAt old.now M M',
    markOrdinary old.ordinary W, ?_, ⟨?_,?_,?_,?_,?_,?_⟩⟩
  · intro x s h
    rcases split h with h|h
    · rw [markAge_old fresh h]
      have hh := old.ageBound _ _ h
      omega
    · exact le_of_eq (markAge_new h)
  · intro x s t h e
    rcases split h with p|p
    · rw [markAge_old fresh p] at e
      by_cases early : t≤old.now
      · simpa only [markCap,if_pos early] using old.rules.priorBudget x s t p e
      · by_cases eq : t=old.now+1
        · simpa only [markCap,if_neg early,if_pos eq] using oldCap x s p
        · simpa only [markCap,if_neg early,if_neg eq] using newCap x s h
    · rw [markAge_new p] at e
      simpa only [markCap,if_neg (by omega : ¬ t≤old.now),if_neg (by omega : t≠old.now+1)]
        using newCap x s h
  · intro x hx
    rcases label_append.mp hx with h|h
    · rw [(ordinaryOld h).1]
      exact (old.rules.labelKind x h).imp_right Or.inl
    · exact Or.inr (Or.inr h)
  · exact fun x h => h.elim (old.rules.low x) (low x)
  · intro x v s hd vv
    rcases split vv with vOld|vNew
    · have canon := oldHeads v s vOld
      have eq := good.disjoint hd (oldIn canon)
      subst x
      rw [markAge_old fresh canon, markAge_old fresh vOld]
      exact old.rules.columnAge _ _ _ canon vOld
    · rw [markAge_new vNew]
      rcases split hd with hd|hd
      · rw [markAge_old fresh hd]
        have hh := old.ageBound _ _ hd
        omega
      · rw [markAge_new hd]
  · intro v w s hv hw wLate e
    rcases split hw with wOld|wNew
    · rw [markAge_old fresh wOld] at wLate e
      rcases label_append.mp hv with vOld|vNew
      · rw [(ordinaryOld vOld).1] at e
        exact old.rules.cohortDepth v w s vOld wOld wLate e
      · rw [ordinaryNew vNew] at e
        have ub := old.ageBound _ _ wOld
        omega
    · rw [markAge_new wNew] at e
      rcases label_append.mp hv with vOld|vNew
      · obtain ⟨eq,bound⟩ := ordinaryOld vOld
        rw [eq] at e
        omega
      · exact depth v w _ vNew wNew
  · intro v hv late
    rcases label_append.mp hv with hv|hv
    · obtain ⟨eq,bound⟩ := ordinaryOld hv
      rw [eq] at late ⊢
      simpa only [markCap,if_pos bound] using old.rules.growth v hv late
    · rw [ordinaryNew hv]
      simpa only [markCap,if_neg (Nat.not_succ_le_self old.now),if_pos rfl] using value v hv

noncomputable def seedLedger : TimeLedger entries := by
  let M := Classical.choose (bounded_list entries)
  have cap := Classical.choose_spec (bounded_list entries)
  refine ⟨0,(fun _ => 0),(fun _ => M),(fun _ => False),?_,?_⟩
  · exact fun _ _ _ => Nat.le_refl _
  · refine ⟨?_,?_,?_,?_,?_,?_⟩
    · exact fun v s _ h _ => cap v s h
    · exact fun _ _ => Or.inl (Nat.le_refl _)
    · exact fun _ h => False.elim h
    · exact fun _ _ _ _ _ => Nat.le_refl _
    · exact fun _ _ _ _ _ h _ => False.elim (Nat.lt_irrefl _ h)
    · exact fun _ _ h => False.elim (Nat.lt_irrefl _ h)

theorem seed_ledger_exists : Nonempty (TimeLedger entries) := ⟨seedLedger⟩

end Iteration

#print axioms Iteration.TimeLedger.makeNext
#print axioms Iteration.seed_ledger_exists

