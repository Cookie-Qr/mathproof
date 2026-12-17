import Iteration.Extension
namespace Iteration

abbrev Entry := Nat × Slot
def toBoard (l : List Entry) : Board := fun x s => (x.val,s) ∈ l

theorem key_unique {α β : Type} {l : List α} {k : α → β} (h : (l.map k).Nodup)
    {x y} (hx : x ∈ l) (hy : y ∈ l) (e : k x = k y) : x = y := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with rfl | hx1
    · rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact False.elim (h.1 (List.mem_map.mpr ⟨_,hy,e.symm⟩))
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (h.1 (List.mem_map.mpr ⟨_,hx1,e⟩))
      · exact ih h.2 hx1 hy

theorem board_good {l : List Entry} (x : (l.map Prod.fst).Nodup)
    (y : (l.map Prod.snd).Nodup) : Good (toBoard l) := by
  constructor
  · intro a s t hs ht
    exact congrArg Prod.snd (key_unique x hs ht rfl)
  · intro a b s ha hb
    exact Subtype.eq (congrArg Prod.fst (key_unique y ha hb rfl))

def C (i : Nat) := 1000*4^i
def H := (2^30-1)*10^7-10^4
def J := 10^22
def baseEntries : List Entry := (List.range 30).flatMap fun i =>
  [(i+1,(i+1,0)),(C (i+1),(i+1,1))]
def table : List (Nat × Nat × Nat) :=
  [(1,1,1),(2,1,2),(3,2,100),(1,2,298),(5,6,10^4),(2,3,63*10^4-100),
   (11,30,10^7),(6,5,H),(1,5,10^10),(5,1,31*H-10^10),
   (8,16,4*J),(4,4,2*65535*J),(2,2,983025*J)]

-- A concrete scale is sufficient here to check the seed geometry and equations.
-- The infinite construction has additional arithmetic side conditions.
def scale := 2 * (2^2203-1)
def entries : List Entry := baseEntries ++ table.map fun (a,b,v) => (v*scale,(a,C b))
def seed := toBoard entries
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000
theorem seed_valid : Good seed := by
  apply board_good
  · decide +kernel
  · decide +kernel

def pos (n : Nat) : P := ⟨max 1 n, by omega⟩

theorem seed_jump (a b v : Nat) (h : (a,b,v) ∈ table) :
    Jump seed (pos a) (pos b) (pos (v*scale)) := by
  have check : ∀ t ∈ table,
      (max 1 t.1,(t.1,0)) ∈ baseEntries ∧
      (max 1 t.2.1,(t.2.1,0)) ∈ baseEntries ∧
      (max 1 (C t.2.1),(t.2.1,1)) ∈ baseEntries ∧
      max 1 (C t.2.1) = C t.2.1 ∧ max 1 (t.2.2*scale) = t.2.2*scale := by
    decide +kernel
  obtain ⟨ha,hb,hc,e,g⟩ := check (a,b,v) h
  refine ⟨(a,0),(b,0),pos (C b),List.mem_append_left _ ha,
    List.mem_append_left _ hb,List.mem_append_left _ hc,List.mem_append_right _ ?_⟩
  apply List.mem_map.mpr
  refine ⟨(a,b,v),h,?_⟩
  change (v*scale,(a,C b)) = (max 1 (v*scale),(a,0+max 1 (C b)))
  change max 1 (C b) = C b at e
  change max 1 (v*scale) = v*scale at g
  rw [e,g,Nat.zero_add]

theorem seed_1_1 : Done seed (pos 1) (pos 1) := by
  refine ⟨_,_,_,seed_jump 1 1 (1) (by decide), seed_jump 1 1 (1) (by decide),
    seed_jump 2 1 (2) (by decide), ?_⟩
  decide +kernel

theorem seed_1_2 : Done seed (pos 1) (pos 2) := by
  refine ⟨_,_,_,seed_jump 1 2 (298) (by decide), seed_jump 2 1 (2) (by decide),
    seed_jump 3 2 (100) (by decide), ?_⟩
  decide +kernel

theorem seed_2_3 : Done seed (pos 2) (pos 3) := by
  refine ⟨_,_,_,seed_jump 2 3 (63*10^4-100) (by decide), seed_jump 3 2 (100) (by decide),
    seed_jump 5 6 (10^4) (by decide), ?_⟩
  decide +kernel

theorem seed_1_5 : Done seed (pos 1) (pos 5) := by
  refine ⟨_,_,_,seed_jump 1 5 (10^10) (by decide), seed_jump 5 1 (31*H-10^10) (by decide),
    seed_jump 6 5 (H) (by decide), ?_⟩
  decide +kernel

theorem seed_5_6 : Done seed (pos 5) (pos 6) := by
  refine ⟨_,_,_,seed_jump 5 6 (10^4) (by decide), seed_jump 6 5 (H) (by decide),
    seed_jump 11 30 (10^7) (by decide), ?_⟩
  decide +kernel

theorem seed_2_2 : Done seed (pos 2) (pos 2) := by
  refine ⟨_,_,_,seed_jump 2 2 (983025*J) (by decide), seed_jump 2 2 (983025*J) (by decide),
    seed_jump 4 4 (2*65535*J) (by decide), ?_⟩
  decide +kernel

theorem seed_4_4 : Done seed (pos 4) (pos 4) := by
  refine ⟨_,_,_,seed_jump 4 4 (2*65535*J) (by decide), seed_jump 4 4 (2*65535*J) (by decide),
    seed_jump 8 16 (4*J) (by decide), ?_⟩
  decide +kernel

end Iteration
