import Iteration.Four
namespace Iteration
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem links4 (a u : P) (l : Link board4 a u) (h : u.val ≤ C 4) :
    a.val ≤ 4 ∧ u.val=C a.val ∧ Link seed a u := by
  have check : ∀ e ∈ list4, e.2.2 > 0 → e.1 ≤ C 4 →
    e.2.1 ≤ 4 ∧ e.2.2 = 1 ∧ e.1=C e.2.1 ∧
    (e.2.1,(e.2.1,0)) ∈ entries ∧ e ∈ entries ∧ 0 < e.2.1 := by decide +kernel
  obtain ⟨⟨i,d⟩,ha,hu⟩ := l
  obtain ⟨hi,hd,he,h0,h1,hp⟩ := check (u.val, (i,d+1)) hu (Nat.succ_pos _) h
  change d+1=1 at hd
  have ed : d=0 := by omega
  subst d
  have hs : seed ⟨i,hp⟩ (i,0) := h0
  have e : a = ⟨i,hp⟩ := good4.disjoint ha (grows hs)
  subst a
  exact ⟨hi,he,⟨(i,0),hs,h1⟩⟩

theorem through_four : Past board4 (C 4+1) := by
  intro a b u v ha hb hu hv
  exact rectangle4 a b (links4 _ _ ha (by omega)).1 (links4 _ _ hb (by omega)).1

theorem third_block : Advance seed board4 (C 2+1) (C 3) := by
  refine ⟨grows,by decide,?_,?_⟩
  · intro a v h hv
    have le : C 3 < C 4 := by decide
    obtain ⟨ha,e,l⟩ := links4 _ _ h (by omega)
    refine ⟨l,?_⟩
    rw [e] at hv ⊢
    rcases cases4 a ha with rfl|rfl|rfl|rfl <;>
      first | decide | exact False.elim ((by decide : ¬ C (pos 3).val < C 3) hv)
                     | exact False.elim ((by decide : ¬ C (pos 4).val < C 3) hv)
  · intro a b u v ha hb h
    have le : C 3 < C 4 := by decide
    exact through_four a b u v ha hb (by omega) (by omega)

theorem fourth_block : Advance board4 board4 (C 3+1) (C 4) := by
  refine ⟨fun _ _ e => e,by decide,?_,?_⟩
  · intro a v h hv
    obtain ⟨ha,e,_⟩ := links4 _ _ h (by omega)
    refine ⟨h,?_⟩
    rw [e] at hv ⊢
    rcases cases4 a ha with rfl|rfl|rfl|rfl <;>
      first | decide | exact False.elim ((by decide : ¬ C (pos 4).val < C 4) hv)
  · intro a b u v ha hb h
    exact through_four a b u v ha hb (by omega) (by omega)
end Iteration

