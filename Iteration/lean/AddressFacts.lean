import AgeDepth
import SlotReadiness

namespace Iteration

theorem link_row_depth {B : Board} {a u : P} {s : Slot}
    (shallow : ShallowLabels B) (placed : B a s) (link : Link B a u) (good : Good B) :
    100*(s.2+2)<u.val := by
  obtain ⟨t,ht,hu⟩ := link
  have e := good.unique placed ht
  subst t
  exact shallow u (down s 1) hu (by simp [down])

theorem principal_numerator_protected {B : Board} {a b u v : P} {s : Slot}
    (shallow : ShallowLabels B) (g : Good B)
    (row : B a s) (first : Link B a u) (second : Link B b v)
    (larger : u.val≤v.val) : ProtectedAddress B a b (down s v.val) := by
  have d := link_row_depth shallow row first g
  obtain ⟨t,hb,hv⟩ := second
  exact ⟨s,t,v,row,hb,hv,by omega,rfl⟩

theorem ordinary_product_has_head_sum {B : Board} {O : P → Prop} {a b : P} {s : Slot}
    (iso : OrdinaryIsolated B O) (large : ∀ x, O x → 6<x.val)
    (ordinary : O (mul a b)) (row : B (add a b) s) : s.2=0 := by
  by_contra notHead
  have lab := label_of_pos_slot row (by omega)
  have eq := iso a b (mul a b) (add a b) ordinary lab (Or.inr rfl) (Or.inl (Or.inl rfl))
  have he : a.val+b.val=a.val*b.val := congrArg Subtype.val eq.symm
  have roots := same_coords a.val b.val a.property b.property he
  have bad := large _ ordinary
  change 6<a.val*b.val at bad
  rw [roots.1,roots.2] at bad
  omega

theorem ordinary_sum_has_head_product {B : Board} {O : P → Prop} {a b : P} {s : Slot}
    (iso : OrdinaryIsolated B O) (large : ∀ x, O x → 6<x.val)
    (ordinary : O (add a b)) (row : B (mul a b) s) : s.2=0 := by
  by_contra notHead
  have lab := label_of_pos_slot row (by omega)
  have eq := iso a b (add a b) (mul a b) ordinary lab (Or.inl rfl) (Or.inl (Or.inr rfl))
  have he : a.val+b.val=a.val*b.val := congrArg Subtype.val eq
  have roots := same_coords a.val b.val a.property b.property he
  have bad := large _ ordinary
  change 6<a.val+b.val at bad
  omega

theorem RootCompanionShallow {B : Board} {a b vb va c : P} {s : Slot}
    (g : Good B) (shallow : ShallowLabels B) (sep : LabelsSeparated B)
    (labC : Label B c) (row : B b s) (back : Link B b vb) (forward : Link B a va)
    (hb : vb.val≤c.val) (ha : va.val<c.val) : (down s va.val).2<c.val := by
  have h := link_row_depth shallow row back g
  exact early_numerator_slot sep forward labC ha (by omega)

end Iteration

#print axioms Iteration.principal_numerator_protected
#print axioms Iteration.ordinary_product_has_head_sum
#print axioms Iteration.RootCompanionShallow

