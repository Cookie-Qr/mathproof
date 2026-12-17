import RoundPlan

namespace Iteration

def pairRank (p : P × P) : Nat := p.1.val+p.2.val

def ReadyFor (D : Rel2) (a b : P) : Prop :=
  ∀ x y, SameChainPair (add x y) (mul x y) a b → D x y

theorem parent_rank_lt {x y a b : P} (h : SameChainPair (add x y) (mul x y) a b) :
    pairRank (x,y) < pairRank (a,b) := by
  have pp := (mul x y).property
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · change x.val+y.val < x.val+y.val+(mul x y).val
    omega
  · change x.val+y.val < (mul x y).val+(x.val+y.val)
    omega

noncomputable def unpaidSet (F : Finset (P × P)) (D : Rel2) : Finset (P × P) := by
  classical
  exact F.filter (fun p => ¬ D p.1 p.2)

theorem mem_unpaid {F : Finset (P × P)} {D : Rel2} {p : P × P} :
    p ∈ unpaidSet F D ↔ p ∈ F ∧ ¬ D p.1 p.2 := by
  classical
  rw [unpaidSet,Finset.mem_filter]

theorem choose_ready {F : Finset (P × P)} {D : Rel2}
    (closed : ChainClosed (fun a b => (a,b) ∈ F))
    (notDone : ∃ p, p ∈ unpaidSet F D) :
    ∃ a b, (a,b) ∈ F ∧ ¬ D a b ∧ ReadyFor D a b := by
  classical
  let HasRank (k : Nat) := ∃ p, p ∈ unpaidSet F D ∧ pairRank p=k
  have ex : ∃ k, HasRank k := by
    obtain ⟨p,hp⟩ := notDone
    exact ⟨pairRank p,p,hp,rfl⟩
  obtain ⟨⟨a,b⟩,hp,rank⟩ := Nat.find_spec ex
  obtain ⟨inF,unpaid⟩ := mem_unpaid.mp hp
  refine ⟨a,b,inF,unpaid,?_⟩
  intro x y parent
  by_contra missing
  have rr : Reaches x y a b :=
    Reaches.trans (.next .here) (Reaches.by_pair parent)
  have xin := closed x y a b inF rr
  have xp : HasRank (pairRank (x,y)) := ⟨(x,y),mem_unpaid.mpr ⟨xin,missing⟩,rfl⟩
  have tiny := Nat.find_min' ex xp
  have lt := parent_rank_lt parent
  omega

theorem no_pending_parent_at_ready {D Wait : Rel2} {a b : P}
    (ready : ReadyFor D a b) (pending : ∀ x y, Wait x y → ¬ D x y) :
    ∀ x y, SameChainPair (add x y) (mul x y) a b → ¬ Wait x y :=
  fun x y h w => pending x y w (ready x y h)

-- Abstract finite execution: provide a locally valid payment step for any
-- ready task. The plan is exhausted by decreasing its number of unpaid
-- entries; an implementation may pay any extra entries at the same time.
theorem settle_ready_plan {S : Type} (F : Finset (P × P))
    (closed : ChainClosed (fun a b => (a,b) ∈ F)) (paid : S → Rel2)
    (growing : S → S → Prop) (refl : ∀ s, growing s s)
    (trans : ∀ s t u, growing s t → growing t u → growing s u)
    (step : ∀ s a b, (a,b) ∈ F → ¬ paid s a b → ReadyFor (paid s) a b →
      ∃ t, growing s t ∧ (∀ x y, paid s x y → paid t x y) ∧ paid t a b) :
    ∀ s, ∃ t, growing s t ∧ (∀ a b, paid s a b → paid t a b) ∧
      ∀ a b, (a,b) ∈ F → paid t a b := by
  classical
  let U := fun s => unpaidSet F (paid s)
  suffices h : ∀ k : Nat, ∀ s, (U s).card=k →
      ∃ t, growing s t ∧ (∀ a b, paid s a b → paid t a b) ∧ ∀ a b, (a,b) ∈ F → paid t a b by
    exact fun s => h _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro s card
    by_cases ex : ∃ p, p ∈ U s
    · obtain ⟨a,b,inp,missing,ready⟩ := choose_ready closed ex
      obtain ⟨t,st,grow,added⟩ := step s a b inp missing ready
      have sub : U t ⊆ U s := by
        intro p h
        obtain ⟨mem,neg⟩ := mem_unpaid.mp h
        exact mem_unpaid.mpr ⟨mem,fun e => neg (grow _ _ e)⟩
      have neq : U t ≠ U s := by
        intro e
        have my : (a,b) ∈ U s := mem_unpaid.mpr ⟨inp,missing⟩
        rw [← e] at my
        exact (mem_unpaid.mp my).2 added
      have lt : (U t).card < k := by
        rw [← card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,neq⟩)
      obtain ⟨u,tu,grow',full⟩ := ih _ lt t rfl
      exact ⟨u,trans _ _ _ st tu,fun a b h => grow' _ _ (grow _ _ h),full⟩
    · refine ⟨s,refl s,(fun _ _ h => h),?_⟩
      intro a b inp
      by_contra bad
      exact ex ⟨(a,b),mem_unpaid.mpr ⟨inp,bad⟩⟩

end Iteration

#print axioms Iteration.choose_ready
#print axioms Iteration.no_pending_parent_at_ready
#print axioms Iteration.settle_ready_plan

