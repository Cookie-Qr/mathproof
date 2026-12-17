import Reservations
import TicketWrite
import FrontierPrep

namespace Iteration

theorem input_block_ge {B E : Board} {cut : Nat} {c n x v : P}
    (F : Frontier B cut) (L : Layer B E cut c n)
    (link : Link E x v) (notOld : ¬ Before B cut x) : c.val≤v.val := by
  by_contra! lt
  exact notOld ⟨v,freeze F L x v link lt⟩

theorem address_from_current_or_later {E : Board} {x y v c : P} {s : Slot}
    (row : E x s) (depth : s.2<c.val) (link : Link E y v) (block : c.val≤v.val) :
    AddressAtLeast E c.val x y (down s v.val) := by
  obtain ⟨t,hy,hv⟩ := link
  exact ⟨s,t,v,row,hy,hv,by omega,block,rfl⟩

theorem AddressAtLeast.protected {E : Board} {k : Nat} {x y : P} {s : Slot}
    (h : AddressAtLeast E k x y s) : ProtectedAddress E x y s := by
  obtain ⟨r,t,c,hr,ht,hc,lt,_,eq⟩ := h
  exact ⟨r,t,c,hr,ht,hc,lt,eq⟩

theorem output_at_current_or_later {B E : Board} {cut : Nat} {c n a b v : P} {s : Slot}
    {D W : Rel2} (F : Frontier B cut) (L : Layer B E cut c n)
    (hist : History (Before B cut) D W) (openP : ¬ D a b)
    (row : E (add a b) s) (depth : s.2<c.val) (link : Link E (mul a b) v) :
    AddressAtLeast E c.val (add a b) (mul a b) (down s v.val) :=
  address_from_current_or_later row depth link
    (input_block_ge F L link (fresh_output hist a b openP).1)

theorem largest_input_current_or_later {B E : Board} {cut : Nat} {c n a b u v : P}
    {D W : Rel2} (F : Frontier B cut) (L : Layer B E cut c n)
    (hist : History (Before B cut) D W) (openP : ¬ D a b)
    (first : Link E a u) (second : Link E b v) (order : u.val≤v.val) :
    c.val≤v.val := by
  by_contra! lt
  have q := freeze F L b v second lt
  have p := freeze F L a u first (by omega)
  exact openP (hist.pairs a b ⟨u,p⟩ ⟨v,q⟩)

theorem paid_parent_reverse_current_or_later {B E : Board} {cut : Nat} {c n a b u : P}
    {D W : Rel2} (F : Frontier B cut) (L : Layer B E cut c n)
    (hist : History (Before B cut) D W) (paid : D a b)
    (openChild : ¬ child D a b) (link : Link E (add a b) u) : c.val≤u.val :=
  input_block_ge F L link (fresh_reverse hist a b openChild (fun h => hist.pending a b h paid))

theorem output_empty_slot {B E : Board} {cut : Nat} {c n a b v : P} {s : Slot} {D W : Rel2}
    (F : Frontier B cut) (L : Layer B E cut c n) (hist : History (Before B cut) D W)
    (symD : SymmetricPairs D) (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    (sep : LabelsSeparated E) (reserv : ProtectedReservations E c.val D W)
    (openP : ¬ D a b) (row : E (add a b) s) (depth : s.2<c.val)
    (link : Link E (mul a b) v) :
    ProtectedAddress E (add a b) (mul a b) (down s v.val) ∧ EmptySlot E (down s v.val) := by
  have add := output_at_current_or_later F L hist openP row depth link
  exact ⟨add.protected,empty_unprescribed_address L.good sep reserv add.protected
    (address_depth add) (fresh_prescribed_output hist symD p56 p44 openP)⟩

theorem root_empty_slot {E : Board} {cut : Nat} {a b : P} {s : Slot} {D W : Rel2}
    (g : Good E) (sep : LabelsSeparated E) (reserv : ProtectedReservations E cut D W)
    (openP : ¬ D a b)
    (parentless : ∀ x y, ¬ OrientedParent x y a b)
    (parentless' : ∀ x y, ¬ OrientedParent x y b a)
    (addr : AddressAtLeast E cut a b s) : EmptySlot E s :=
  empty_unprescribed_address g sep reserv addr.protected (address_depth addr)
    (fresh_prescribed_root openP parentless parentless')

-- The reverse numerator of an open child of a paid parent is neither
-- a terminal output of a different parent nor an older pending reservation.
theorem paid_reverse_unprescribed {D W : Rel2} {a b : P}
    {Old : P → Prop} (hist : History Old D W)
    (symD : SymmetricPairs D) (symW : SymmetricPairs W)
    (paid56 : D (pos 5) (pos 6)) (paid44 : D (pos 4) (pos 4))
    (paid : D a b) (openChild : ¬ child D a b) :
    ¬ Prescribed D W (mul a b) (add a b) := by
  have h : OrientedParent a b (add a b) (mul a b) := ⟨rfl,rfl⟩
  intro claim
  cases claim with
  | numerator n => exact openChild (symD _ _ n)
  | output x y e _ => exact openChild (opposed_parents_paid symD paid56 paid44 h e)
  | reverse x y e w => exact hist.pending a b (oriented_fact symW h e w) paid

theorem reverse_empty_slot {B E : Board} {cut : Nat} {c n a b v : P} {s : Slot} {D W : Rel2}
    (F : Frontier B cut) (L : Layer B E cut c n) (hist : History (Before B cut) D W)
    (symD : SymmetricPairs D) (symW : SymmetricPairs W)
    (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    (sep : LabelsSeparated E) (reserv : ProtectedReservations E c.val D W)
    (paid : D a b) (openChild : ¬ child D a b)
    (row : E (mul a b) s) (depth : s.2<c.val) (link : Link E (add a b) v) :
    ProtectedAddress E (mul a b) (add a b) (down s v.val) ∧ EmptySlot E (down s v.val) := by
  have block := paid_parent_reverse_current_or_later F L hist paid openChild link
  have addr := address_from_current_or_later row depth link block
  exact ⟨addr.protected,empty_unprescribed_address L.good sep reserv addr.protected
    (address_depth addr) (paid_reverse_unprescribed hist symD symW p56 p44 paid openChild)⟩

-- A root's nonprincipal numerator need not itself be protected if it is
-- in a past block. The construction reads a present value and otherwise
-- fills the exactly addressed cell with a fresh label; neither case needs
-- to change anything already written.
theorem read_or_fill_iterate {l : List Entry} {a b v : P} {r : Slot} {N : Nat}
    (good : Good (toBoard l)) (cap : ∀ w s, toBoard l w s → w.val≤N)
    (row : toBoard l a r) (exponent : Link (toBoard l) b v) (K : List Stamp) :
    ∃ E : List Entry, ∃ U : P, Ext (toBoard l) (toBoard E) ∧ Good (toBoard E) ∧ Jump (toBoard E) a b U ∧
      (E=l ∨ (E=l++[(U.val,down r v.val)] ∧ LabelsOK N U.val ∧ ∀ k ∈ K, ¬ k.r∣U.val)) := by
  classical
  obtain ⟨t,ht,hv⟩ := exponent
  by_cases old : ∃ U : P, toBoard l U (down r v.val)
  · obtain ⟨U,hU⟩ := old
    exact ⟨l,U,(fun _ _ h => h),good,⟨r,t,v,row,ht,hv,hU⟩,Or.inl rfl⟩
  · obtain ⟨U,mark,avoid,ext,g,placed⟩ := singleton_fill good cap (fun u h => old ⟨u,h⟩) K
    exact ⟨l++[(U.val,down r v.val)],U,ext,g,⟨r,t,v,ext row,ext ht,ext hv,placed⟩,
      Or.inr ⟨rfl,mark,avoid⟩⟩

end Iteration

#print axioms Iteration.output_empty_slot
#print axioms Iteration.largest_input_current_or_later
#print axioms Iteration.paid_parent_reverse_current_or_later
#print axioms Iteration.reverse_empty_slot
#print axioms Iteration.read_or_fill_iterate

