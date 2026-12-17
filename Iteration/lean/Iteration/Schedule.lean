import Iteration.Seed
namespace Iteration

-- Blocks below cut are finished. A link means that the successor of x is v.
def Link (B : Board) (x v : P) : Prop := ∃ s, B x s ∧ B v (down s 1)

theorem liftLink {B D} (e : Ext B D) {x v} (h : Link B x v) : Link D x v := by
  obtain ⟨s,hx,hv⟩ := h
  exact ⟨s,e hx,e hv⟩

def Past (B : Board) (cut : Nat) : Prop :=
  ∀ a b u v, Link B a u → Link B b v → u.val < cut → v.val < cut → Done B a b

def Covered (B : Board) (n : Nat) : Prop :=
  ∀ x : P, x.val ≤ n → ∃ v, Link B x v

structure Advance (B D : Board) (cut c : Nat) : Prop where
  grow : Ext B D
  later : cut ≤ c
  -- No new link in a completed block, nor in the gap before c.
  past : ∀ x v, Link D x v → v.val < c → Link B x v ∧ v.val < cut
  -- Only the pairs whose later block is exactly c are required here.
  atBlock : ∀ a b u v, Link D a u → Link D b v → max u.val v.val = c → Done D a b

theorem advance_past {B D cut c} (h : Advance B D cut c) (old : Past B cut) :
    Past D (c+1) := by
  intro a b u v ha hb hu hv
  by_cases e : max u.val v.val = c
  · exact h.atBlock a b u v ha hb e
  have x := h.past a u ha (by omega)
  have y := h.past b v hb (by omega)
  exact liftDone h.grow (old a b u v x.1 y.1 x.2 y.2)

-- Only finite lists are used in the remaining extension obligation.
-- A state may contain the *entire* batch history as additional metadata.
structure Machine (S : Type) where
  board : S → List Entry
  cut : S → Nat
  start : S
  initial : board start = entries
  first : cut start = 1
  valid : ∀ s, Good (toBoard (board s))
  extend : ∀ s (x : P), ∃ t c, cut t = c+1 ∧
    Advance (toBoard (board s)) (toBoard (board t)) (cut s) c ∧
    (x.val ≤ cut s → ∃ v, Link (toBoard (board t)) x v)

theorem machine_suffices {S} (M : Machine S) : StrongProblem := by
  let next (n : Nat) (s : S) := Classical.choose (M.extend s (number n))
  let st : Nat → S := Nat.rec M.start next
  let A (n : Nat) := toBoard (M.board (st n))
  let cut (n : Nat) := M.cut (st n)
  have step (n : Nat) : ∃ c, cut (n+1) = c+1 ∧
      Advance (A n) (A (n+1)) (cut n) c ∧ ((number n).val ≤ cut n → ∃ v, Link (A (n+1)) (number n) v) :=
    Classical.choose_spec (M.extend (st n) (number n))
  have mono (i j : Nat) (h : i ≤ j) : Ext (A i) (A j) := by
    induction h with
    | refl => exact fun _ _ hx => hx
    | @step j _ ih =>
      obtain ⟨_,_,g,_⟩ := step j
      exact fun _ _ hx => g.grow (ih hx)
  have past (n : Nat) : n < cut n ∧ Past (A n) (cut n) := by
    induction n with
    | zero =>
      have e : cut 0 = 1 := M.first
      rw [e]
      exact ⟨by decide,fun _ _ u _ _ _ hu _ => by have := u.property; omega⟩
    | succ n ih =>
      obtain ⟨c,eq,g,_⟩ := step n
      rw [eq]
      exact ⟨Nat.succ_lt_succ (Nat.lt_of_lt_of_le ih.1 g.later),advance_past g ih.2⟩
  have covered (x : P) : ∃ i v, Link (A i) x v := by
    obtain ⟨_,_,_,h⟩ := step (x.val-1)
    obtain ⟨v,hv⟩ := h (past (x.val-1)).1
    rw [recover] at hv
    exact ⟨x.val-1+1,v,hv⟩
  apply run_suffices (A := A)
  refine ⟨fun n => M.valid (st n),mono,?_,?_,?_⟩
  · intro x
    obtain ⟨i,_,s,h,_⟩ := covered x
    exact ⟨i,s,h⟩
  · intro i x s hx
    obtain ⟨j,y,t,ht,hy⟩ := covered x
    have eq := (M.valid (st (max i j))).unique
      (mono i _ (Nat.le_max_left i j) hx) (mono j _ (Nat.le_max_right i j) ht)
    subst t
    exact ⟨j,y,hy⟩
  · intro a b
    obtain ⟨i,u,hu⟩ := covered a
    obtain ⟨j,v,hv⟩ := covered b
    let n := i+j+u.val+v.val
    have bound := (past n).1
    exact ⟨n,(past n).2 _ _ _ _ (liftLink (mono i n (by unfold n; omega)) hu)
      (liftLink (mono j n (by unfold n; omega)) hv)
      (by unfold n at *; omega) (by unfold n at *; omega)⟩

end Iteration

