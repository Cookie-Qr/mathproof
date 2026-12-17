import Iteration.History
namespace Iteration

-- Section 4: when a sum or product is an ordinary label, compare the
-- birth times of its two inputs with the birth of that label. The premises
-- describe earlier, later, and same-batch inputs respectively.
theorem ordinary_result_depth
    (a b z ta tb tz d C va vb M lo : Nat)
    (result : z = a+b \/ z = a*b)
    (oldA : ta < tz -> a <= M) (oldB : tb < tz -> b <= M)
    (newA : tz < ta -> z <= va) (newB : tz < tb -> z <= vb)
    (siblingA : ta = tz -> M < a /\ 2*a < z /\ Not (a ∣ z) /\ lo <= a)
    (siblingB : tb = tz -> M < b /\ 2*b < z /\ Not (b ∣ z) /\ lo <= b)
    (farSum : M+M < z) (farProd : M*M < z)
    (batchSquare : z < lo*lo)
    (vaC : va <= C) (vbC : vb <= C)
    (amp : 100*(d+1) < z) : 10*d < C := by
  rcases Nat.lt_trichotomy ta tz with ha|ha|ha
  · rcases Nat.lt_trichotomy tb tz with hb|hb|hb
    · obtain rfl|rfl := result
      · have := oldA ha
        have := oldB hb
        omega
      · have := Nat.mul_le_mul (oldA ha) (oldB hb)
        omega
    · obtain ⟨hbM,hbz,hbdiv,_⟩ := siblingB hb
      obtain rfl|rfl := result
      · have := oldA ha
        omega
      · exact False.elim (hbdiv ⟨a, Nat.mul_comm _ _⟩)
    · have := newB hb
      omega
  · obtain ⟨haM,haz,hadiv,halo⟩ := siblingA ha
    rcases Nat.lt_trichotomy tb tz with hb|hb|hb
    · obtain rfl|rfl := result
      · have := oldB hb
        omega
      · exact False.elim (hadiv ⟨b, rfl⟩)
    · obtain ⟨_,hbz,_,hblo⟩ := siblingB hb
      obtain rfl|rfl := result
      · omega
      · have := Nat.mul_le_mul halo hblo
        omega
    · have := newB hb
      omega
  · have := newA ha
    omega
end Iteration
