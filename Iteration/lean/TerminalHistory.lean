import RoundState

namespace Iteration

theorem Stamp.bound_lt_prime (k : Stamp) : k.bound < k.r := by
  letI : NeZero k.r := ⟨k.prime.ne_zero⟩
  have equivalence (j : Nat) : (2 : ZMod k.r)^j=1 ↔ k.r∣q j := by
    rw [← cast_dvd k.r (q j)]
    unfold q
    rw [Nat.cast_sub (Nat.pow_pos (by decide : 0<2)),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,sub_eq_zero]
  have e : orderOf (2 : ZMod k.r)=2^k.e := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_iff_pow_eq_one.mpr
      exact (equivalence _).mpr ((k.tag _).mpr (dvd_refl _))
    · exact (k.tag _).mp ((equivalence _).mp
        (orderOf_dvd_iff_pow_eq_one.mp (dvd_refl _)))
  have le : orderOf (2 : ZMod k.r) ≤ Fintype.card (ZMod k.r) := orderOf_le_card_univ
  rw [e,ZMod.card] at le
  have up := Nat.lt_two_pow_self (n:=k.e)
  have r := k.room
  omega

structure ClockStep {l W : List Entry} (T : TimeLedger l) (T' : TimeLedger (l++W)) : Prop where
  ageOld : ∀ v s, toBoard l v s → T'.age v=T.age v
  ageNew : ∀ v s, toBoard W v s → T'.age v=T.now+1
  capOld : ∀ t, t≤T.now → T'.capAt t=T.capAt t

theorem ClockStep.keep_terminal {l W : List Entry} {T : TimeLedger l} {T' : TimeLedger (l++W)}
    {K I : List Stamp} {M : Nat} {a b U : P}
    (H : ClockStep T T') (cap : capBoard l M)
    (stampBound : ∀ k ∈ I, k.bound=M) (known : TerminalRecord T K a b U) :
    TerminalRecord T' (K++I) a b U := by
  have ex : Ext (toBoard l) (toBoard (l++W)) := by
    rw [toBoard_append]
    exact write_ext
  obtain ⟨s,t,c,ha,hb,_,hu⟩ := known.atSlot
  have ea := H.ageOld a s ha
  have eb := H.ageOld b t hb
  have eu := H.ageOld U (down s c.val) hu
  refine ⟨liftJump ex known.atSlot,?_ ,?_⟩
  · rw [ea,eb,eu]
    exact known.knownEarlier
  · intro k mem origin older
    have placed := origin.lab
    rw [toBoard_append] at placed
    rcases placed with old|newH
    · have ev := H.ageOld origin.value origin.slot old
      rw [ev,eu] at older
      rcases List.mem_append.mp mem with hm|hm
      · have bnd := T.ageBound _ _ old
        have kb := origin.bound
        rw [ev,H.capOld _ bnd] at kb
        have pos := origin.agePositive
        rw [ev] at pos
        let t : StampOrigin T k :=
          ⟨origin.value,origin.slot,old,origin.depthPositive,kb,origin.depth,pos,origin.divides⟩
        exact known.beatsOld k hm t older
      · have hM := stampBound k hm
        have over := Stamp.bound_lt_prime k
        have le := Nat.le_of_dvd origin.value.property origin.divides
        have oldMax := cap _ _ old
        omega
    · rw [H.ageNew _ _ newH,eu] at older
      have ub := T.ageBound _ _ hu
      omega

theorem ClockStep.fresh_terminal {l W : List Entry} {T : TimeLedger l} {T' : TimeLedger (l++W)}
    {K I : List Stamp} {M : Nat} {a b U : P} {sa sb tv : Slot}
    (H : ClockStep T T') (cap : capBoard l M)
    (stampBound : ∀ k ∈ I, k.bound=M) (openedA : toBoard l a sa)
    (openedB : toBoard l b sb) (fresh : toBoard W U tv)
    (j : Jump (toBoard (l++W)) a b U) (avoid : ∀ k ∈ K, ¬ k.r∣U.val) :
    TerminalRecord T' (K++I) a b U := by
  have ua := T.ageBound _ _ openedA
  have ub := T.ageBound _ _ openedB
  have eu := H.ageNew U tv fresh
  refine ⟨j,Or.inl ⟨?_,?_⟩,?_⟩
  · rw [H.ageOld _ _ openedA,eu]
    omega
  · rw [H.ageOld _ _ openedB,eu]
    omega
  · intro k mem origin older
    rcases List.mem_append.mp mem with hm|hm
    · exact avoid k hm
    · have placed := origin.lab
      rw [toBoard_append] at placed
      rcases placed with old|newH
      · have hM := stampBound k hm
        have over := Stamp.bound_lt_prime k
        have le := Nat.le_of_dvd origin.value.property origin.divides
        have oldMax := cap _ _ old
        omega
      · rw [H.ageNew _ _ newH,eu] at older
        omega

end Iteration

#print axioms Iteration.ClockStep.keep_terminal
#print axioms Iteration.ClockStep.fresh_terminal

