import BirthBlock

namespace Iteration

def batchWrites (g Z X W : Nat) (sZ sX sW : Slot) : List Entry :=
  if g = 1 then [(X,sX),(W,sW)] else [(Z,sZ),(X,sX),(W,sW)]

theorem mem_batchWrites {g Z X W : Nat} {sZ sX sW : Slot} {e : Entry}
    (h : e ∈ batchWrites g Z X W sZ sX sW) :
    e = (X,sX) ∨ e = (W,sW) ∨ (g ≠ 1 ∧ e = (Z,sZ)) := by
  by_cases j : g = 1
  · simpa [batchWrites,j] using h
  · simp only [batchWrites,j,if_false,List.mem_cons,List.not_mem_nil,or_false] at h
    exact h.elim (fun h => Or.inr (Or.inr ⟨j,h⟩)) (fun h => h.imp_right Or.inl)

theorem BatchResult.z_apart {a b g y d u dx dw N K Z X W}
    (r : BatchResult a b g y d u dx dw N K Z X W) (j : g ≠ 1) :
    Apart Z X ∧ Apart Z W :=
  (r.joined.resolve_left (j ∘ And.left)).2

theorem BatchResult.write_value {a b g y d u N K Z X W}
    {sZ sX sW : Slot}
    (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W) {e : Entry}
    (h : e ∈ batchWrites g Z X W sZ sX sW) : LabelsOK N e.1 := by
  rcases mem_batchWrites h with rfl|rfl|⟨_,rfl⟩
  · exact r.xOK
  · exact r.wOK
  · exact r.zOK

theorem BatchResult.write_apart {a b g y d u N K Z X W}
    {sZ sX sW : Slot} (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W)
    {e f : Entry} (he : e ∈ batchWrites g Z X W sZ sX sW)
    (hf : f ∈ batchWrites g Z X W sZ sX sW) (ord : e.1 < f.1) :
    Apart e.1 f.1 := by
  have xw := r.xw.gap
  rcases mem_batchWrites he with rfl|rfl|⟨je,rfl⟩ <;>
    rcases mem_batchWrites hf with rfl|rfl|⟨jf,rfl⟩ <;> dsimp at ord ⊢
  · omega
  · exact r.xw
  · have := (r.z_apart jf).1.gap
    omega
  · omega
  · omega
  · have := (r.z_apart jf).2.gap
    omega
  · exact (r.z_apart je).1
  · exact (r.z_apart je).2
  · omega

theorem BatchResult.write_avoidance {a b g y d u N K Z X W}
    {sZ sX sW : Slot} (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W) :
    FreshAvoidance (batchWrites g Z X W sZ sX sW) K := by
  intro x s h _ k hk deep
  change (x.val,s) ∈ _ at h
  rcases mem_batchWrites h with h|h|⟨_,h⟩
  · obtain ⟨hv,hs⟩ := Prod.mk.inj h
    rw [hs] at deep
    rw [hv]
    exact r.xfree k hk deep
  · obtain ⟨hv,hs⟩ := Prod.mk.inj h
    rw [hs] at deep
    rw [hv]
    exact r.wfree k hk deep
  · rw [(Prod.mk.inj h).1]
    exact r.zfree k hk

theorem BatchResult.write_terminal_free {a b g y d u N K Z X W}
    {sX sW : Slot} (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W)
    (k : Stamp) (hk : k ∈ K) : ¬ k.r ∣ (if g=1 then X else Z) := by
  rcases r.joined with ⟨j,xeq⟩|⟨j,_,_⟩
  · simpa [j,xeq] using r.zfree k hk
  · simpa [j] using r.zfree k hk

def WriteDepthsFit (B : List Entry) (N : Nat) : Prop :=
  ∀ e ∈ B, 0 < e.2.2 ∧ 100*(e.2.2+1) ≤ N

theorem writeDepthsFit_batch {g Z X W N : Nat} {sZ sX sW : Slot}
    (hx : 0<sX.2 ∧ 100*(sX.2+1)≤N)
    (hw : 0<sW.2 ∧ 100*(sW.2+1)≤N)
    (hz : g≠1 → 0<sZ.2 ∧ 100*(sZ.2+1)≤N) :
    WriteDepthsFit (batchWrites g Z X W sZ sX sW) N := by
  intro e he
  rcases mem_batchWrites he with rfl|rfl|⟨h,rfl⟩
  · exact hx
  · exact hw
  · exact hz h

theorem BatchResult.birth_block {l : List Entry} {M a b g y d u N K Z X W}
    {sZ sX sW : Slot} (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W)
    (cap : capBoard l M) (huge : (M+2)^4 ≤ N)
    (depths : WriteDepthsFit (batchWrites g Z X W sZ sX sW) N) :
    BirthBlock l (batchWrites g Z X W sZ sX sW) M := by
  refine ⟨cap,?_,?_,?_⟩
  · rintro x ⟨s,hs⟩
    exact huge.trans_lt (r.write_value hs).1
  · intro x s h _
    exact (depths _ h).2.trans_lt (r.write_value h).1
  · rintro x y ⟨s,hs⟩ ⟨t,ht⟩ xy
    exact r.write_apart hs ht xy

-- One stamp for every fresh entry, recording its true depth and the
-- maximum/budget used for all the previously placed values.
theorem BatchResult.stamps_for_writes {M a b g y d u N K Z X W} {sZ sX sW : Slot}
    (r : BatchResult a b g y d u sX.2 sW.2 N K Z X W)
    (nBig : 100 ≤ N) (room : 4*(M+8) ≤ N) :
    ∃ S : List Stamp,
      (∀ e ∈ batchWrites g Z X W sZ sX sW,
        ∃ k ∈ S, k.bound = M ∧ k.depth = e.2.2 ∧ k.r ∣ e.1 ∧ ¬ k.r^2 ∣ e.1) ∧
      (∀ k ∈ S, ∃ e ∈ batchWrites g Z X W sZ sX sW,
        k.bound = M ∧ k.depth = e.2.2 ∧ k.r ∣ e.1 ∧ ¬ k.r^2 ∣ e.1) := by
  classical
  let L := batchWrites g Z X W sZ sX sW
  have make (e : {e // e ∈ L}) :
      ∃ k : Stamp, k.bound = M ∧ k.depth = e.val.2.2 ∧ k.r ∣ e.val.1 ∧ ¬ k.r^2 ∣ e.val.1 :=
    stamp_of_marked (r.write_value e.property).2.1 nBig room
  let pick (e : {e // e ∈ L}) := Classical.choose (make e)
  refine ⟨L.attach.map pick,?_,?_⟩
  · intro e h
    let x : {e // e ∈ L} := ⟨e,h⟩
    exact ⟨pick x,List.mem_map.mpr ⟨x,List.mem_attach _ _,rfl⟩,
      Classical.choose_spec (make x)⟩
  · intro k h
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
    exact ⟨e.val,e.property,Classical.choose_spec (make e)⟩

end Iteration

#print axioms Iteration.BatchResult.birth_block
#print axioms Iteration.BatchResult.write_avoidance
#print axioms Iteration.BatchResult.write_terminal_free
#print axioms Iteration.BatchResult.stamps_for_writes

