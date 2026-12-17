import RoundState

namespace Iteration

theorem cap_le_batch_scale (M : Nat) : M≤(100*M)^20 := by
  by_cases e : M=0
  · simp [e]
  · have pos : 0<100*M := Nat.mul_pos (by decide) (by omega)
    exact Nat.le_of_dvd (Nat.pow_pos pos) (dvd_pow (dvd_mul_left M 100) (by decide))

theorem neighbor_le_batch_scale {a M : Nat} (h : 0<a) (bound : a≤M) :
    (a+2)^6≤(100*M)^20 := by
  have u : a+2≤100*M := by omega
  have p : 0<100*M := by omega
  exact (Nat.pow_le_pow_left u 6).trans (Nat.pow_le_pow_right p (by decide))

theorem RoundState.old_placement_shallow (S : RoundState) {x c : P} {s : Slot}
    (atS : toBoard S.entries x s) (old : S.clock.age x<S.clock.age c)
    (cOrd : S.clock.ordinary c) : 10*s.2 < c.val := by
  by_cases d : s.2=0
  · simpa [d] using c.property
  · have hx := S.depth x s atS (by omega)
    have bound := S.clock.rules.priorBudget x s (S.clock.age c) atS old
    have big := S.ordinaryBig c cOrd
    have gt := cap_le_batch_scale (S.clock.capAt (S.clock.age c))
    omega

theorem RoundState.later_label_ordinary (S : RoundState) {x : P}
    (isLabel : Label (toBoard S.entries) x) (late : 0<S.clock.age x) :
    S.clock.ordinary x := by
  rcases S.kinds x isLabel with h|⟨s,hs⟩
  · exact h
  · have e := S.seedBirth x (down s 1) hs
    omega

theorem RoundState.later_placement_outside (S : RoundState) {n v : P} {s : Slot}
    (anchor : toBoard S.entries n s) (vLab : Label (toBoard S.entries) v)
    (later : S.clock.age n < S.clock.age v) : (n.val+2)^6 < v.val := by
  have ord := S.later_label_ordinary vLab (by omega)
  have bound := S.clock.rules.priorBudget _ _ _ anchor later
  exact (neighbor_le_batch_scale n.property bound).trans_lt (S.ordinaryBig _ ord)

theorem RoundState.later_than_successor_outside (S : RoundState) {n c v : P} {s : Slot}
    (head : toBoard S.entries n s) (z : s.2=0)
    (next : toBoard S.entries c (down s 1)) (vLab : Label (toBoard S.entries) v)
    (later : S.clock.age c<S.clock.age v) : (n.val+2)^6<v.val := by
  have e : s = (down s 1 |>.1,0) := Prod.ext rfl z
  have h := S.clock.rules.columnAge n c (down s 1) (e ▸ head) next
  exact S.later_placement_outside head vLab (h.trans_lt later)

theorem RoundState.head_neighborhood_not_later (S : RoundState) {n c v : P} {s : Slot}
    (head : toBoard S.entries n s) (z : s.2=0)
    (next : toBoard S.entries c (down s 1)) (vLab : Label (toBoard S.entries) v)
    (close : v.val≤(n.val+2)^6) : S.clock.age v≤S.clock.age c := by
  by_contra! later
  exact (Nat.not_lt_of_ge close) (S.later_than_successor_outside head z next vLab later)

end Iteration

#print axioms Iteration.RoundState.old_placement_shallow
#print axioms Iteration.RoundState.head_neighborhood_not_later

