import Neighborhood
import FrontierPrep

namespace Iteration

theorem label_append {l W : List Entry} {x : P} :
    Label (toBoard (l++W)) x ↔ Label (toBoard l) x ∨ Label (toBoard W) x := by
  rw [toBoard_append]
  constructor
  · rintro ⟨s,h|h⟩
    · exact Or.inl ⟨s,h⟩
    · exact Or.inr ⟨s,h⟩
  · rintro (⟨s,h⟩|⟨s,h⟩)
    · exact ⟨s,Or.inl h⟩
    · exact ⟨s,Or.inr h⟩

theorem label_of_pos_slot {B : Board} {v : P} {s : Slot} (h : B v s) (d : 0<s.2) :
    Label B v := by
  refine ⟨(s.1,s.2-1),?_⟩
  have e : down (s.1,s.2-1) 1=s := by
    refine Prod.ext (show (down (s.1,s.2-1) 1).1=s.1 from rfl) ?_
    change s.2-1+1=s.2
    omega
  simpa only [e] using h

-- The geometric part of the invariant. The ordinary labels need not be
-- distinguished by their values alone; membership is recorded in the state.
def OrdinaryIsolated (B : Board) (O : P → Prop) : Prop :=
  ∀ a b o x : P, O o → Label B x → PairAnchor a.val b.val o.val →
    PairNeighborhood a.val b.val x.val → o=x

def capBoard (l : List Entry) (M : Nat) : Prop :=
  ∀ x s, toBoard l x s → x.val≤M

structure BirthBlock (l W : List Entry) (M : Nat) : Prop where
  cap : capBoard l M
  value : ∀ x, Label (toBoard W) x → (M+2)^4 < x.val
  shallow : ShallowLabels (toBoard W)
  apart : ∀ a b, Label (toBoard W) a → Label (toBoard W) b →
    a.val<b.val → Apart a.val b.val

theorem cap_label {l : List Entry} {M : Nat} (cap : capBoard l M) {x : P}
    (h : Label (toBoard l) x) : x.val≤M := by
  obtain ⟨s,hs⟩ := h
  exact cap x _ hs

theorem BirthBlock.cross_apart {l W : List Entry} {M : Nat}
    (birth : BirthBlock l W M) {x y : P}
    (old : Label (toBoard l) x) (newH : Label (toBoard W) y) : (x.val+2)^4<y.val :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (by have := cap_label birth.cap old; omega) 4)
    (birth.value _ newH)

theorem BirthBlock.shallow_preserved {l W : List Entry} {M : Nat}
    (birth : BirthBlock l W M) (old : ShallowLabels (toBoard l)) :
    ShallowLabels (toBoard (l++W)) := by
  rw [toBoard_append]
  rintro x s (h|h) depth
  · exact old _ _ h depth
  · exact birth.shallow _ _ h depth

theorem BirthBlock.neighbor_preserved {l W : List Entry} {M : Nat} {O : P → Prop}
    (birth : BirthBlock l W M) (oldO : ∀ x, O x → Label (toBoard l) x)
    (oldIso : OrdinaryIsolated (toBoard l) O) :
    OrdinaryIsolated (toBoard (l++W)) (fun x => O x ∨ Label (toBoard W) x) := by
  intro a b o x ord hx anchor neigh
  rcases ord with old|newO <;> rcases label_append.mp hx with oldX|newX
  · exact oldIso a b o x old oldX anchor neigh
  · have sep := birth.cross_apart (oldO o old) newX
    exact False.elim ((between_batch_neighborhood a.property b.property sep).1 anchor neigh)
  · have sep := birth.cross_apart oldX newO
    exact False.elim ((between_batch_neighborhood a.property b.property sep).2 anchor neigh)
  · rcases lt_trichotomy o.val x.val with lt|eq|gt
    · have sep := birth.apart o x newO newX lt
      exact False.elim ((within_batch_neighborhood a.property b.property sep.gap sep.indiv sep.split).1
        anchor neigh)
    · exact Subtype.eq eq
    · have sep := birth.apart x o newX newO gt
      exact False.elim ((within_batch_neighborhood a.property b.property sep.gap sep.indiv sep.split).2
        anchor neigh)

theorem double_lt_pow (v : Nat) : 2*v < (v+2)^4 := by
  have sq : 2*v < (v+2)^2 := by nlinarith
  exact sq.trans_le (Nat.pow_le_pow_right (by omega) (by decide))

theorem BirthBlock.separated_preserved {l W : List Entry} {M : Nat}
    (birth : BirthBlock l W M) (old : LabelsSeparated (toBoard l)) :
    LabelsSeparated (toBoard (l++W)) := by
  intro x y hx hy
  rcases label_append.mp hx with hx|hx <;> rcases label_append.mp hy with hy|hy
  · exact old _ _ hx hy
  · exact Or.inr (Or.inl ((double_lt_pow _).trans (birth.cross_apart hx hy)).le)
  · exact Or.inr (Or.inr ((double_lt_pow _).trans (birth.cross_apart hy hx)).le)
  · rcases lt_trichotomy x.val y.val with lt|eq|gt
    · have g := (birth.apart _ _ hx hy lt).gap
      exact Or.inr (Or.inl (by omega))
    · exact Or.inl (Subtype.eq eq)
    · have g := (birth.apart _ _ hy hx gt).gap
      exact Or.inr (Or.inr (by omega))

theorem stamp_of_marked {M N v depth : Nat} (h : Marked N v) (nBig : 100≤N)
    (enough : 4*(M+8)≤N) :
    ∃ k : Stamp, k.bound=M ∧ k.depth=depth ∧ k.r∣v ∧ ¬ k.r^2∣v := by
  obtain ⟨e,r,he,hr,hp,hq,hv,hs⟩ := h
  exact ⟨⟨r,e,depth,M,hp,by omega,by omega,hq⟩,rfl,rfl,hv,hs⟩

def DivDepth (B : Board) (Ord : P → Prop) : Prop :=
  ∀ x y s t, Ord x → Ord y → B x s → B y t → x.val ∣ y.val → s.2≤t.2

def OldStamps (B : Board) (O : P → Prop) (K : List Stamp) : Prop :=
  ∀ x s, O x → B x s → ∃ k ∈ K, k.depth=s.2 ∧ k.r∣x.val

def FreshAvoidance (W : List Entry) (K : List Stamp) : Prop :=
  ∀ x s, toBoard W x s → 0<s.2 → ∀ k ∈ K, s.2<k.depth → ¬ k.r∣x.val

theorem BirthBlock.divDepth_preserved {l W : List Entry} {M : Nat} {O : P → Prop}
    {K : List Stamp} (birth : BirthBlock l W M)
    (g : Good (toBoard (l++W))) (old : DivDepth (toBoard l) O)
    (oldO : ∀ x, O x → Label (toBoard l) x) (stamped : OldStamps (toBoard l) O K)
    (avoids : FreshAvoidance W K) :
    DivDepth (toBoard (l++W)) (fun x => O x ∨ Label (toBoard W) x) := by
  have sourceOld {x : P} {s : Slot} (oo : O x) (h : toBoard (l++W) x s) :
      toBoard l x s := by
    obtain ⟨u,hu⟩ := oldO _ oo
    have ho : toBoard (l++W) x (down u 1) := by
      rw [toBoard_append]
      exact Or.inl hu
    rw [g.unique h ho]
    exact hu
  have sourceNew {x : P} {s : Slot} (xo : Label (toBoard W) x) (h : toBoard (l++W) x s) :
      toBoard W x s ∧ 0<s.2 := by
    obtain ⟨u,hu⟩ := xo
    have ho : toBoard (l++W) x (down u 1) := by
      rw [toBoard_append]
      exact Or.inr hu
    rw [g.unique h ho]
    exact ⟨hu,by simp [down]⟩
  intro x y s t ox oy hx hy d
  rcases ox with ox|ox <;> rcases oy with oy|oy
  · exact old _ _ _ _ ox oy (sourceOld ox hx) (sourceOld oy hy) d
  · by_contra! small
    obtain ⟨k,mem,depth,div⟩ := stamped _ _ ox (sourceOld ox hx)
    exact avoids _ _ (sourceNew oy hy).1 (sourceNew oy hy).2 k mem (by omega) (div.trans d)
  · have small := Nat.le_of_dvd y.property d
    have cross := birth.cross_apart (oldO y oy) ox
    exact False.elim ((Nat.not_le_of_lt ((double_lt_pow _).trans cross)) (by omega))
  · rcases lt_trichotomy x.val y.val with lt|eq|gt
    · exact False.elim ((birth.apart _ _ ox oy lt).indiv d)
    · have ye : x=y := Subtype.eq eq
      subst y
      exact Nat.le_of_eq (congrArg Prod.snd (g.unique hx hy))
    · exact False.elim ((Nat.not_le_of_lt gt) (Nat.le_of_dvd y.property d))

end Iteration

#print axioms Iteration.BirthBlock.neighbor_preserved
#print axioms Iteration.BirthBlock.divDepth_preserved
#print axioms Iteration.stamp_of_marked

