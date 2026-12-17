import Iteration.Grid
namespace Iteration

-- One local extension task: insert a number, fill a successor, or settle a pair.
inductive Request where
  | place (x : P)
  | next (x : P)
  | pair (a b : P)

def Met (B : Board) : Request → Prop
  | .place x => ∃ s, B x s
  | .next x => ∃ s y, B x s ∧ B y (down s 1)
  | .pair a b => Done B a b

def CanExtend (Inv : Board → Prop) : Prop :=
  ∀ B, Inv B → ∀ r, ∃ D, Inv D ∧ Ext B D ∧ Met D r

-- Satisfy any finite list, preserving previously filled slots.
theorem batch {I : Board → Prop} (step : CanExtend I) (l : List Request)
    (B : Board) (h : I B) :
    ∃ D, I D ∧ Ext B D ∧ ∀ r ∈ l, Met D r := by
  induction l generalizing B with
  | nil => exact ⟨B,h,fun _ _ e => e,by simp⟩
  | cons r l ih =>
    obtain ⟨D,hd,bd,ok⟩ := ih B h
    obtain ⟨E,he,de,hr⟩ := step D hd r
    refine ⟨E,he,fun _ _ hx => de (bd hx),?_⟩
    intro t ht
    rcases List.mem_cons.mp ht with e | ht
    · subst t; exact hr
    have a := ok t ht
    cases t with
    | place x => obtain ⟨s,hs⟩ := a; exact ⟨s,de hs⟩
    | next x => obtain ⟨s,y,hs,hy⟩ := a; exact ⟨s,y,de hs,de hy⟩
    | pair x y => exact liftDone de a

def number (n : Nat) : P := ⟨n+1,Nat.succ_pos n⟩
theorem recover (x : P) : number (x.val-1) = x := by
  apply Subtype.eq
  simp only [number]
  omega

def tasks (n : Nat) : List Request :=
  .next (number n) :: (List.range (n+1)).flatMap fun i =>
    [.pair (number i) (number n), .pair (number n) (number i)]

theorem scheduled (x y : P) : ∃ n, Request.pair x y ∈ tasks n := by
  let i := x.val-1
  let j := y.val-1
  have hi : number i = x := recover _
  have hj : number j = y := recover _
  rcases Nat.le_total i j with h|h
  · refine ⟨j,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),?_⟩)⟩
    simp [hi,hj]
  · refine ⟨i,List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr (by omega),?_⟩)⟩
    simp [hi,hj]

theorem from_local {I : Board → Prop} {seed : Board} (init : I seed)
    (valid : ∀ B, I B → Good B) (step : CanExtend I) : StrongProblem := by
  let S := {B : Board // I B}
  let advance (n : Nat) (s : S) : S :=
    ⟨Classical.choose (batch step (tasks n) s.val s.property),
     (Classical.choose_spec (batch step (tasks n) s.val s.property)).1⟩
  let states : Nat → S := Nat.rec ⟨seed,init⟩ advance
  let A (n : Nat) : Board := (states n).val
  have hs (n : Nat) : Ext (A n) (A (n+1)) ∧ ∀ r ∈ tasks n, Met (A (n+1)) r :=
    (Classical.choose_spec (batch step (tasks n) _ (states n).property)).2
  have mono (i j : Nat) (le : i ≤ j) : Ext (A i) (A j) := by
    induction le with
    | refl => exact fun _ _ e => e
    | step _ ih => exact fun _ _ e => (hs _).1 (ih e)
  have nx (x : P) : ∃ n, Met (A n) (.next x) := by
    refine ⟨x.val-1+1,(hs _).2 _ ?_⟩
    simp [tasks,recover]
  apply run_suffices (A := A)
  refine ⟨fun n => valid _ (states n).property,mono,?_,?_,?_⟩
  · intro x
    obtain ⟨n,s,_,h,_⟩ := nx x
    exact ⟨n,s,h⟩
  · intro i x s h
    obtain ⟨j,t,y,hx,hy⟩ := nx x
    have e := (valid _ (states (max i j)).property).unique
      (mono i _ (Nat.le_max_left i j) h) (mono j _ (Nat.le_max_right i j) hx)
    subst t
    exact ⟨j,y,hy⟩
  · intro a b
    obtain ⟨n,h⟩ := scheduled a b
    exact ⟨n+1,(hs n).2 _ h⟩

-- §2. Distinct spacing protects slots only when BOTH depth bounds hold.
theorem distinct_blocks (d e c k : Nat) (small : d<c) (small' : e<k)
    (gap : 2*c ≤ k ∨ 2*k ≤ c) : d+c ≠ e+k := by omega

theorem protected_slots {B : Board} (g : Good B)
    {x y x' y' v v' : P} {s t s' t' : Slot}
    (a : B x s) (b : B y t) (p : B v (down t 1))
    (a' : B x' s') (b' : B y' t') (p' : B v' (down t' 1))
    (d : s.2 < v.val) (e : s'.2 < v'.val)
    (sep : v = v' ∨ 2*v.val ≤ v'.val ∨ 2*v'.val ≤ v.val)
    (same : down s v.val = down s' v'.val) : x = x' ∧ y = y' := by
  have eq : v = v' := by
    rcases sep with h|h
    · exact h
    · exact False.elim (distinct_blocks _ _ _ _ d e h (congrArg Prod.snd same))
  subst v'
  have st : s = s' := by simpa [down,Prod.ext_iff] using same
  have tt : t = t' := by simpa [down,Prod.ext_iff] using g.unique p p'
  subst s'; subst t'
  exact ⟨g.disjoint a a',g.disjoint b b'⟩
end Iteration
