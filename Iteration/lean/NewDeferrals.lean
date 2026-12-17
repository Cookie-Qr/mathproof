import Reservations
import RoundPlan

namespace Iteration

-- One representative per unordered pair, even for the diagonal.
noncomputable def newDeferralSet (n : P) (eligible : Rel2) : Finset (P × P) := by
  classical
  exact (pairBox n.val).filter (fun p =>
    p.1.val ≤ p.2.val ∧ add p.1 p.2 = n ∧ eligible p.1 p.2)

noncomputable def newDeferrals (n : P) (eligible : Rel2) : List (P × P) :=
  (newDeferralSet n eligible).toList

theorem mem_newDeferrals {n : P} {eligible : Rel2} {a b : P} :
    (a,b) ∈ newDeferrals n eligible ↔ a.val ≤ b.val ∧ add a b = n ∧ eligible a b := by
  classical
  unfold newDeferrals newDeferralSet
  rw [Finset.mem_toList,Finset.mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  rw [←h.2.1]
  exact mem_pairBox (Nat.le_add_right _ _) (Nat.le_add_left _ _)

theorem newDeferrals_nodup (n : P) (eligible : Rel2) :
    (newDeferrals n eligible).Nodup := Finset.nodup_toList _

theorem newDeferrals_cover {n a b : P} {eligible : Rel2}
    (sym : SymmetricPairs eligible) (sum : add a b = n) (h : eligible a b) :
    (a,b) ∈ newDeferrals n eligible ∨ (b,a) ∈ newDeferrals n eligible := by
  rcases Nat.le_total a.val b.val with le|le
  · exact Or.inl (mem_newDeferrals.mpr ⟨le,sum,h⟩)
  · have swap : add b a = add a b := Subtype.eq (Nat.add_comm _ _)
    exact Or.inr (mem_newDeferrals.mpr ⟨le,swap.trans sum,sym _ _ h⟩)

theorem newDeferrals_product_injective {n : P} {eligible : Rel2} {p q : P × P}
    (hp : p ∈ newDeferrals n eligible) (hq : q ∈ newDeferrals n eligible)
    (eq : (mul p.1 p.2).val = (mul q.1 q.2).val) : p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  obtain ⟨ab,hs,_⟩ := mem_newDeferrals.mp hp
  obtain ⟨cd,ht,_⟩ := mem_newDeferrals.mp hq
  have eqs : a.val+b.val = c.val+d.val := congrArg Subtype.val (hs.trans ht.symm)
  rcases pair_unique a.val b.val c.val d.val eqs eq with ⟨h,k⟩|⟨h,k⟩
  · exact Prod.ext (Subtype.eq h) (Subtype.eq k)
  · have ac : a.val = c.val := by omega
    have bd : b.val = d.val := by omega
    exact Prod.ext (Subtype.eq ac) (Subtype.eq bd)

def deferralSlot (c : P) (p : P × P) : Slot := ((mul p.1 p.2).val,c.val)

theorem newDeferralProducts_nodup (n : P) (eligible : Rel2) :
    ((newDeferrals n eligible).map (fun p => (mul p.1 p.2).val)).Nodup :=
  (newDeferrals_nodup n eligible).map_on (fun _ hp _ hq h => newDeferrals_product_injective hp hq h)

theorem newDeferralSlots_nodup (n c : P) (eligible : Rel2) :
    ((newDeferrals n eligible).map (deferralSlot c)).Nodup :=
  (newDeferrals_nodup n eligible).map_on (fun _ hp _ hq h =>
    newDeferrals_product_injective hp hq (congrArg Prod.fst h))

theorem newDeferral_address {B : Board} {n c a b : P} {eligible : Rel2}
    (member : (a,b) ∈ newDeferrals n eligible) (active : Link B n c)
    (head : B (mul a b) ((mul a b).val,0)) :
    ProtectedAddress B (mul a b) (add a b) (deferralSlot c (a,b)) := by
  obtain ⟨_,sum,_⟩ := mem_newDeferrals.mp member
  obtain ⟨s,hs,hc⟩ := active
  exact ⟨((mul a b).val,0),s,c,head,sum.symm ▸ hs,hc,c.property,by simp [deferralSlot,down]⟩

-- At the first insertion in the new cohort every requested reverse cell
-- is still empty; during the finite sweep slot Nodup separates subsequent writes.
theorem newDeferral_empty {B : Board} {Old : P → Prop} {D Wait eligible : Rel2}
    {n c a b : P} {cut : Nat}
    (member : (a,b) ∈ newDeferrals n eligible)
    (eligibleOpen : ∀ u v, eligible u v → ¬ D u v)
    (active : Link B n c) (notOld : ¬ Old n)
    (head : B (mul a b) ((mul a b).val,0))
    (good : Good B) (sep : LabelsSeparated B) (history : History Old D Wait)
    (seen : WaitSeen Old Wait) (sym : SymmetricPairs D) (symW : SymmetricPairs Wait)
    (p56 : D (pos 5) (pos 6)) (p44 : D (pos 4) (pos 4))
    (reserve : ProtectedReservations B cut D Wait) (cutOK : cut ≤ c.val) :
    ∀ z, ¬ B z (deferralSlot c (a,b)) := by
  obtain ⟨_,sum,he⟩ := mem_newDeferrals.mp member
  have unwait := wait_fresh_at_new_sum seen sum notOld
  have fresh := fresh_prescribed_reverse history sym symW p56 p44 (eligibleOpen a b he) unwait
  exact empty_unprescribed_address good sep reserve (newDeferral_address member active head) cutOK fresh

end Iteration

#print axioms Iteration.newDeferrals_cover
#print axioms Iteration.newDeferralProducts_nodup
#print axioms Iteration.newDeferralSlots_nodup
#print axioms Iteration.newDeferral_empty

