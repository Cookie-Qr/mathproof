import Iteration.Schedule
namespace Iteration

theorem flipDone {B a b} (d : Done B a b) : Done B b a := by
  obtain ⟨u,v,w,hu,hv,hw,h⟩ := d
  have aeq : add a b = add b a := Subtype.eq (Nat.add_comm _ _)
  have meq : mul a b = mul b a := Subtype.eq (Nat.mul_comm _ _)
  rw [aeq,meq] at hw
  refine ⟨v,u,w,hv,hu,hw,?_⟩
  rw [Nat.add_comm, Nat.mul_comm b.val a.val,h]

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem small_links (x v : P) (h : Link seed x v) (lim : v.val ≤ C 2) :
    (x = pos 1 ∧ v.val = C 1) ∨ (x = pos 2 ∧ v.val = C 2) := by
  have check : ∀ e ∈ entries, e.2.2 > 0 → e.1 ≤ C 2 →
      (e.2 = (1,1) ∧ e.1 = C 1) ∨ (e.2 = (2,1) ∧ e.1 = C 2) := by decide +kernel
  obtain ⟨s,hx,hv⟩ := h
  rcases check (v.val,down s 1) hv (Nat.succ_pos _) lim with ⟨he,hc⟩|⟨he,hc⟩
  · change down s 1 = (1,1) at he
    have hs : s = (1,0) := by simpa [down,Prod.ext_iff] using he
    subst s
    exact Or.inl ⟨seed_valid.disjoint hx (show ((pos 1).val,(1,0)) ∈ entries by decide +kernel),hc⟩
  · change down s 1 = (2,1) at he
    have hs : s = (2,0) := by simpa [down,Prod.ext_iff] using he
    subst s
    exact Or.inr ⟨seed_valid.disjoint hx (show ((pos 2).val,(2,0)) ∈ entries by decide +kernel),hc⟩

theorem first_two : Past seed (C 2 + 1) := by
  intro a b u v hu hv lu lv
  rcases small_links a u hu (by omega) with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;>
    rcases small_links b v hv (by omega) with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact seed_1_1
  · exact seed_1_2
  · exact flipDone seed_1_2
  · exact seed_2_2

theorem first_block : Advance seed seed 1 (C 1) := by
  refine ⟨fun _ _ e => e, by decide,?_,?_⟩
  · intro a u h lt
    have le : C 1 ≤ C 2 := by decide
    have := small_links a u h (by omega)
    omega
  · intro a b u v ha hb eq
    have le : C 1 ≤ C 2 := by decide
    exact first_two a b u v ha hb (by omega) (by omega)

theorem second_block : Advance seed seed (C 1 + 1) (C 2) := by
  refine ⟨fun _ _ e => e, by decide,?_,?_⟩
  · intro a u h lt
    have := small_links a u h (by omega)
    exact ⟨h,by omega⟩
  · intro a b u v ha hb eq
    exact first_two a b u v ha hb (by omega) (by omega)
end Iteration
