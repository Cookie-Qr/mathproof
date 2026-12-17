import Iteration.MoreBlocks
namespace Iteration

-- Old is the set of inputs whose successor block has already been processed.
-- Wait a b records a filled reverse term at T(a,b) and an unpaid equation (a,b).
abbrev Rel2 := P → P → Prop
def child (D : Rel2) (a b : P) := D (add a b) (mul a b)

structure History (Old : P → Prop) (D Wait : Rel2) : Prop where
  pairs : ∀ a b, Old a → Old b → D a b
  prod : ∀ a b, Old (mul a b) → D a b ∧ child D a b
  rev : ∀ a b, Old (add a b) → child D a b ∨ Wait a b
  back : ∀ a b, child D a b → D a b
  pending : ∀ a b, Wait a b → ¬D a b
  separated : ∀ a b, Wait a b → ¬child Wait a b

variable {Old : P → Prop} {D Wait : Rel2}

-- Readiness of the output, the later numerator, and both slots of a joined task.
theorem fresh_output (h : History Old D Wait) (a b : P) (openP : ¬D a b) :
    ¬ Old (mul a b) ∧ (¬ Old a ∨ ¬ Old b) := by
  classical
  refine ⟨fun e => openP (h.prod a b e).1,?_⟩
  by_cases ha : Old a
  · exact Or.inr (fun hb => openP (h.pairs a b ha hb))
  · exact Or.inl ha

theorem fresh_reverse (h : History Old D Wait) (a b : P)
    (openT : ¬child D a b) (single : ¬Wait a b) : ¬ Old (add a b) := by
  intro o
  exact (h.rev a b o).elim openT single

theorem joined_output (h : History Old D Wait) (a b : P) (pending : Wait a b) :
    ¬Old (mul a b) ∧ ¬Old (mul (add a b) (mul a b)) ∧ ¬child Wait a b := by
  have op := h.pending a b pending
  have oc : ¬child D a b := fun e => op (h.back a b e)
  exact ⟨(fresh_output h _ _ op).1,(fresh_output h _ _ oc).1,h.separated _ _ pending⟩

-- A round only has to settle tasks involving the new block. Old waits disappear
-- precisely when their parent is paid. New waits are allowed only at plain sums.
def Seen (Old : P → Prop) (n x : P) := Old x ∨ x=n
def Remaining (D' Wait New : Rel2) (a b : P) := (Wait a b ∨ New a b) ∧ ¬ D' a b

structure Round (Old : P → Prop) (D Wait : Rel2) (n : P)
    (D' New : Rel2) (plain : P → Prop) : Prop where
  keep : ∀ a b, D a b → D' a b
  left : ∀ a, Seen Old n a → D' n a
  right : ∀ a, Seen Old n a → D' a n
  product : ∀ a b, mul a b = n → child D' a b
  sum : ∀ a b, add a b = n → child D' a b ∨ New a b
  ancestors : ∀ a b, child D' a b → D' a b
  join : ∀ a b, Wait a b ∨ New a b → D' a b → child D' a b
  tag : ∀ a b, Wait a b ∨ New a b → plain (add a b)
  gap : ∀ a b, plain (add a b) → ¬plain (add (add a b) (mul a b))

theorem round_history {n D' New plain} (h : History Old D Wait)
    (r : Round Old D Wait n D' New plain) :
    History (Seen Old n) D' (Remaining D' Wait New) := by
  constructor
  · rintro a b (ha|rfl) (hb|rfl)
    · exact r.keep a b (h.pairs a b ha hb)
    · exact r.right a (Or.inl ha)
    · exact r.left b (Or.inl hb)
    · exact r.left _ (Or.inr rfl)
  · intro a b p
    have hc : child D' a b := p.elim (fun e => r.keep _ _ (h.prod a b e).2) (r.product a b)
    exact ⟨r.ancestors a b hc,hc⟩
  · intro a b s
    have alt : child D' a b ∨ Wait a b ∨ New a b := by
      rcases s with e|e
      · exact (h.rev a b e).imp (fun k => r.keep _ _ k) Or.inl
      · exact (r.sum a b e).imp_right Or.inr
    rcases alt with hc|w
    · exact Or.inl hc
    by_cases paid : D' a b
    · exact Or.inl (r.join a b w paid)
    · exact Or.inr ⟨w,paid⟩
  · exact r.ancestors
  · exact fun _ _ unpaid => unpaid.2
  · exact fun a b p q => r.gap a b (r.tag _ _ p.1) (r.tag _ _ q.1)

-- Previously processed labels must have a predecessor already on the board.
def Label (B : Board) (v : P) : Prop := ∃ s, B v (down s 1)
def Before (B : Board) (k : Nat) (x : P) : Prop := ∃ v, Link B x v ∧ v.val < k

theorem predecessor_unique {B} (g : Good B) {x y v} (i : Link B x v) (j : Link B y v) :
    x=y := by
  obtain ⟨s,hx,hv⟩ := i
  obtain ⟨t,hy,hw⟩ := j
  have st : s=t := by simpa [down,Prod.ext_iff] using g.unique hv hw
  subst t
  exact g.disjoint hx hy

structure Frontier (B : Board) (k : Nat) : Prop where
  placed : ∀ v, Label B v → v.val < k → ∃ x, Link B x v

structure Layer (B E : Board) (k : Nat) (c n : P) : Prop where
  good : Good E
  ext : Ext B E
  increasing : k ≤ c.val
  active : Link E n c
  noEarlier : ∀ v, Label E v → v.val < c.val → Label B v ∧ v.val < k

theorem freeze {B E k c n} (f : Frontier B k) (l : Layer B E k c n)
    (x v : P) (h : Link E x v) (lt : v.val<c.val) :
    Link B x v ∧ v.val<k := by
  obtain ⟨s,_,hv⟩ := h
  obtain ⟨lb,hk⟩ := l.noEarlier v ⟨s,hv⟩ lt
  obtain ⟨y,hy⟩ := f.placed v lb hk
  have eq := predecessor_unique l.good (liftLink l.ext hy) (show Link E x v from ⟨s,by assumption,hv⟩)
  subst y
  exact ⟨hy,hk⟩

theorem next_frontier {B E k c n} (f : Frontier B k) (l : Layer B E k c n) :
    Frontier E (c.val+1) := by
  constructor
  intro v hv lt
  by_cases e : v.val=c.val
  · have eq := Subtype.eq e
    subst v
    exact ⟨n,l.active⟩
  obtain ⟨lb,hk⟩ := l.noEarlier v hv (by omega)
  obtain ⟨x,hx⟩ := f.placed v lb hk
  exact ⟨x,liftLink l.ext hx⟩

theorem layer_advance {B E k c n} (f : Frontier B k) (l : Layer B E k c n)
    (localPairs : ∀ x, Seen (Before B k) n x → Done E n x) :
    Advance B E k c.val := by
  have small (x v : P) (link : Link E x v) (le : v.val ≤ c.val) :
      Seen (Before B k) n x := by
    rcases Nat.eq_or_lt_of_le le with e|lt
    · have eq := Subtype.eq e
      subst v
      exact Or.inr (predecessor_unique l.good link l.active)
    · exact Or.inl ⟨v,freeze f l x v link lt⟩
  refine ⟨l.ext,l.increasing,freeze f l,?_⟩
  intro a b u v ha hb eq
  by_cases e : u.val=c.val
  · have ee := Subtype.eq e
    subst u
    rw [predecessor_unique l.good ha l.active]
    exact localPairs b (small b v hb (by omega))
  · have ee : v=c := Subtype.eq (by omega)
    subst v
    rw [predecessor_unique l.good hb l.active]
    exact flipDone (localPairs a (small a u ha (by omega)))
end Iteration
