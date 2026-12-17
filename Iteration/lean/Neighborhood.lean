import Geometry
namespace Iteration

-- A neighborhood contains the sum/product coordinates and the next sum/product.
def PairAnchor (a b x : Nat) : Prop := Or (x = a+b) (x = a*b)
def PairNeighborhood (a b x : Nat) : Prop :=
  Or (PairAnchor a b x) (Or (x = a+b+a*b) (x = (a+b)*(a*b)))

-- Both orientations matter: the ordinary label could be either the
-- smaller or the larger member of its batch.
theorem within_batch_neighborhood {a b l v : Nat}
    (ha : 0 < a) (hb : 0 < b) (gap : 2*l+1 < v) (nd : Not (l ∣ v))
    (split : forall x y : Nat, x+y=l -> And (v ≠ x*y) (v ≠ x+y+x*y)) :
    And (PairAnchor a b l -> PairNeighborhood a b v -> False)
        (PairAnchor a b v -> PairNeighborhood a b l -> False) := by
  have p := Nat.mul_pos ha hb
  have s : 2 <= a+b := by omega
  have lower : a+b <= a*b+1 := by
    have h := prod_bound a b ha hb
    omega
  have muls : a+b <= (a+b)*(a*b) :=
    Nat.le_mul_of_pos_right _ p
  have mulp : a*b <= (a+b)*(a*b) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have fwd : PairAnchor a b l -> PairNeighborhood a b v -> False := by
    rintro (sl|pl) ((sv|pv)|av|mv)
    · omega
    · exact (split a b sl.symm).1 pv
    · exact (split a b sl.symm).2 av
    · exact nd ⟨a*b, by simpa [sl] using mv⟩
    · omega
    · omega
    · omega
    · exact nd ⟨a+b, by simpa [pl, mul_comm] using mv⟩
  refine ⟨fwd, ?_⟩
  rintro (sv|pv) ((sl|pl)|al|ml)
  · omega
  · omega
  · omega
  · omega
  · exact fwd (Or.inl sl) (Or.inl (Or.inr pv))
  · omega
  · omega
  · omega

theorem between_batch_neighborhood {a b l v : Nat}
    (ha : 0 < a) (hb : 0 < b) (sep : (l+2)^4 < v) :
    And (PairAnchor a b l -> PairNeighborhood a b v -> False)
        (PairAnchor a b v -> PairNeighborhood a b l -> False) := by
  have asMem {x : Nat} (h : PairAnchor a b x) : x ∈ [a+b,a*b] := by
    rcases h with rfl|rfl <;> simp
  have nsMem {x : Nat} (h : PairNeighborhood a b x) :
      x ∈ [a+b,a*b,a+b+a*b,(a+b)*(a*b)] := by
    rcases h with (rfl|rfl)|rfl|rfl <;> simp
  exact ⟨fun hl hv => (Nat.not_lt_of_ge (neighborhood a b ha hb l (asMem hl) v (nsMem hv)).1) sep,
    fun hv hl => (Nat.not_lt_of_ge (neighborhood a b ha hb v (asMem hv) l (nsMem hl)).2) sep⟩

end Iteration
#print axioms Iteration.within_batch_neighborhood
#print axioms Iteration.between_batch_neighborhood

