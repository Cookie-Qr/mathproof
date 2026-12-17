import Iteration.History
import Iteration.Extension

namespace Iteration

-- Every writable iterated endpoint has a left-hand label defining a
-- disjoint interval containing the address.
def ProtectedAddress (B : Board) (x y : P) (s : Slot) : Prop :=
  ∃ r t c, B x r ∧ B y t ∧ B c (down t 1) ∧ r.2 < c.val ∧ s = down r c.val

def LabelsSeparated (B : Board) : Prop :=
  ∀ c d : P, Label B c → Label B d →
    c = d ∨ 2*c.val ≤ d.val ∨ 2*d.val ≤ c.val

theorem protected_address_inj {B : Board} (good : Good B) (sep : LabelsSeparated B)
    {x y u v : P} {s : Slot}
    (hx : ProtectedAddress B x y s) (hu : ProtectedAddress B u v s) :
    x = u ∧ y = v := by
  obtain ⟨r,t,c,hr,ht,hc,lt,eq⟩ := hx
  obtain ⟨r',t',c',hr',ht',hc',lt',eq'⟩ := hu
  exact protected_slots good hr ht hc hr' ht' hc' lt lt'
    (sep c c' ⟨t,hc⟩ ⟨t',hc'⟩) (eq.symm.trans eq')

theorem protected_address_functional {B : Board} (g : Good B) {x y : P} {s s' : Slot}
    (hx : ProtectedAddress B x y s) (hy : ProtectedAddress B x y s') : s = s' := by
  obtain ⟨r,t,c,hr,ht,hc,_,rfl⟩ := hx
  obtain ⟨r',t',c',hr',ht',hc',_,rfl⟩ := hy
  have er := g.unique hr hr'
  have et := g.unique ht ht'
  subst r'; subst t'
  have ec := g.disjoint hc hc'
  subst c'
  rfl

theorem protected_address_jump {B E : Board} {x y z : P} {s : Slot}
    (e : Ext B E) (h : ProtectedAddress B x y s) (placed : E z s) :
    Jump E x y z := by
  obtain ⟨r,t,c,hr,ht,hc,_,rfl⟩ := h
  exact ⟨r,t,c,e hr,e ht,e hc,placed⟩

def AddressAtLeast (B : Board) (k : Nat) (x y : P) (s : Slot) : Prop :=
  ∃ r t c, B x r ∧ B y t ∧ B c (down t 1) ∧ r.2 < c.val ∧
    k ≤ c.val ∧ s = down r c.val

theorem address_depth {B : Board} {k : Nat} {x y : P} {s : Slot}
    (h : AddressAtLeast B k x y s) : k ≤ s.2 := by
  obtain ⟨r,t,c,_,_,_,_,hc,rfl⟩ := h
  simp only [down]
  omega

theorem address_far_from_fill {B : Board} {k : Nat} {x y : P} {s t : Slot}
    (h : AddressAtLeast B k x y s) (lt : t.2 < k) : s ≠ t := by
  intro e
  subst t
  exact (Nat.not_lt_of_ge (address_depth h)) lt

def writeBoard (B : Board) (writes : List Entry) : Board :=
  fun x s => B x s ∨ toBoard writes x s

theorem write_ext {B : Board} {writes : List Entry} : Ext B (writeBoard B writes) :=
  fun _ _ e => Or.inl e

theorem write_good {B : Board} {writes : List Entry}
    (old : Good B) (new : Good (toBoard writes))
    (freshVal : ∀ x s t, B x s → toBoard writes x t → False)
    (freshSlot : ∀ x y s, B x s → toBoard writes y s → False) :
    Good (writeBoard B writes) := by
  constructor
  · intro x s t es et
    rcases es with es|es <;> rcases et with et|et
    · exact old.unique es et
    · exact False.elim (freshVal x s t es et)
    · exact False.elim (freshVal x t s et es)
    · exact new.unique es et
  · intro x y s ex ey
    rcases ex with ex|ex <;> rcases ey with ey|ey
    · exact old.disjoint ex ey
    · exact False.elim (freshSlot x y s ex ey)
    · exact False.elim (freshSlot y x s ey ex)
    · exact new.disjoint ex ey

theorem write_jump {B : Board} {writes : List Entry} {x y z : P} {s : Slot}
    (atS : ProtectedAddress B x y s) (inW : toBoard writes z s) :
    Jump (writeBoard B writes) x y z :=
  protected_address_jump write_ext atS (Or.inr inW)

theorem write_solve {B : Board} {writes : List Entry} {a b u v w : P}
    (j1 : Jump (writeBoard B writes) a b u)
    (j2 : Jump (writeBoard B writes) b a v)
    (j3 : Jump (writeBoard B writes) (add a b) (mul a b) w)
    (eq : u.val + v.val = q (a.val*b.val)*w.val) :
    Done (writeBoard B writes) a b :=
  ⟨u,v,w,j1,j2,j3,eq⟩

end Iteration

#print axioms Iteration.protected_address_inj
#print axioms Iteration.protected_address_functional
#print axioms Iteration.address_far_from_fill
#print axioms Iteration.write_good
#print axioms Iteration.write_solve

