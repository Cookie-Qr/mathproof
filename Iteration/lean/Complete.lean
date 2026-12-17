import PrepareRound
import StockNeighborhood
import RootDepth

namespace Iteration

theorem pointInputs_to_inputsFor {a b x : P} (h : x ∈ pointInputs (a,b)) :
    x ∈ inputsFor (a,b) := by
  simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> simp [inputsFor]

theorem points_swap {a b x : P} :
    x ∈ pointInputs (b,a) ↔ x ∈ pointInputs (a,b) := by
  simp only [pointInputs, List.mem_cons,List.not_mem_nil,or_false,
    add_input_comm b a, show mul b a=mul a b from Subtype.eq (Nat.mul_comm ..)]
  tauto

theorem linked_input_depth {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {x z : P} {r : Slot} {c : Nat}
    (link : Link (toBoard l) x z) (block : z.val≤c) (h : toBoard l x r) :
    10*r.2<c := by
  obtain ⟨t,ht,zt⟩ := link
  have e := S.good.unique h ht
  have d := S.depth _ _ zt (by simp [down])
  change 100*(t.2+1+1)<z.val at d
  rw [e]
  omega

theorem linked_nearby_depth {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {p v x : P} {s : Slot} {c : Nat}
    (link : Link (toBoard l) p v) (block : v.val≤c)
    (row : toBoard l x s) (near : x.val≤(p.val+2)^6)
    (notOrd : ¬ T.ordinary p) : 10*s.2<c := by
  obtain ⟨r,hr,vr⟩ := link
  by_cases head : r.2=0
  · rcases S.kinds v ⟨r,vr⟩ with ord|seed
    · exact stock_ordinary_linked_head_nearby_shallow S hr ord
        (chronological_head_strict S.cohortPure hr head vr ord) block row near
    · exact stock_seed_linked_head_nearby_shallow S S.seedKept hr head vr seed block row near
  · rcases S.kinds p (label_of_pos_slot hr (by omega)) with ord|seed
    · exact False.elim (notOrd ord)
    · have d := stock_special_anchor_is_shallow S S.seedKept seed ⟨r,hr,vr⟩ block row near
      omega

theorem stock_product_ancestor_local_inputs {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {a b x y w v : P} {s : Slot} {c : Nat}
    (anc : Reaches x y a b) (pOrd : T.ordinary (mul a b))
    (link : Link (toBoard l) (mul a b) v) (block : v.val≤c)
    (required : w ∈ pointInputs (x,y)) (placed : toBoard l w s) :
    10*s.2<c := by
  have boundC : 0<c := Nat.lt_of_lt_of_le v.property block
  simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at required
  rcases required with rfl|rfl|rfl|rfl
  · have h := stock_ordinary_product_divisor_is_shallow S S.seedKept pOrd link block placed anc.coordinates_dvd.1
    omega
  · have h := stock_ordinary_product_divisor_is_shallow S S.seedKept pOrd link block placed anc.coordinates_dvd.2
    omega
  · rcases anc.firstChild with h|h
    · have eq := (chain_pair_child_eq h).1
      rw [eq] at placed
      have z := ordinary_product_has_head_sum S.geometricIsolation S.ordinaryMin pOrd placed
      omega
    · have d := stock_ordinary_product_divisor_is_shallow S S.seedKept pOrd link block placed h.coordinates_dvd.1
      omega
  · rcases anc.firstChild with h|h
    · have eq := (chain_pair_child_eq h).2
      rw [eq] at placed
      have d := stock_ordinary_product_divisor_is_shallow S S.seedKept pOrd link block placed (dvd_refl _)
      omega
    · have d := stock_ordinary_product_divisor_is_shallow S S.seedKept pOrd link block placed h.coordinates_dvd.2
      omega

theorem stock_product_child_ancestor_inputs {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {a b x y w v : P} {s : Slot} {c : Nat}
    (anc : Reaches x y (add a b) (mul a b))
    (link : Link (toBoard l) (mul a b) v) (block : v.val≤c)
    (required : w ∈ pointInputs (x,y)) (placed : toBoard l w s) :
    10*s.2<c := by
  by_cases ord : T.ordinary (mul a b)
  · rcases anc.last with same|⟨j,k,hjk,eq⟩
    · have req : w ∈ pointInputs (add a b,mul a b) := by
        rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact required
        · exact points_swap.mp required
      have cpos := Nat.lt_of_lt_of_le v.property block
      simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at req
      rcases req with rfl|rfl|rfl|rfl
      · have z := ordinary_product_has_head_sum S.geometricIsolation S.ordinaryMin ord placed
        omega
      · exact linked_input_depth S link block placed
      · have z := (product_anchor_next_heads S.geometricIsolation ord placed
          (t := (0,0))) -- only the sum proof is required below
        by_contra bad
        have lab := label_of_pos_slot placed (by omega)
        have eq := S.geometricIsolation a b (mul a b) _ ord lab
          (Or.inr rfl) (Or.inr (Or.inl rfl))
        have h := congrArg Subtype.val eq
        change (mul a b).val=(add a b).val+(mul a b).val at h
        have pp := (add a b).property
        omega
      · by_contra bad
        have lab := label_of_pos_slot placed (by omega)
        have eq := S.geometricIsolation a b (mul a b) _ ord lab
          (Or.inr rfl) (Or.inr (Or.inr rfl))
        have h := congrArg Subtype.val eq
        change (mul a b).val=(a.val+b.val)*(mul a b).val at h
        have lg := Nat.mul_lt_mul_of_pos_right
          (show 1<a.val+b.val by have := a.property; have := b.property; omega) (mul a b).property
        rw [Nat.one_mul] at lg
        omega
    · have nf : NonFork (add a b) (mul a b) := by
        intro bad
        have lg := S.ordinaryMin _ ord
        change 6<(mul a b).val at lg
        rcases bad with ⟨_,e⟩|⟨_,e⟩ <;> omega
      have parent := ordinary_parent_unique nf eq.symm
      exact stock_product_ancestor_local_inputs S
        (hjk.trans (Reaches.by_pair parent.symm)) ord link block required placed
  · exact linked_nearby_depth S link block placed
      (anchor_candidate_bound (Or.inr rfl) anc (pointInputs_to_inputsFor required)) ord


theorem stock_sum_child_input {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {a b x : P} {r : Slot} {c : Nat}
    (ord : T.ordinary (add a b)) (Cpos : 0<c)
    (small : ∀ s, toBoard l (add a b) s → 10*s.2<c)
    (req : x ∈ pointInputs (add a b,mul a b))
    (atR : toBoard l x r) : 10*r.2<c := by
  simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at req
  rcases req with rfl|rfl|rfl|rfl
  · exact small _ atR
  · have h := ordinary_sum_has_head_product S.geometricIsolation S.ordinaryMin ord atR
    omega
  · by_contra bad
    have lab := label_of_pos_slot atR (by omega)
    have eq := S.geometricIsolation a b (add a b) _ ord lab
      (Or.inl rfl) (Or.inr (Or.inl rfl))
    have h := congrArg Subtype.val eq
    change (add a b).val=(add a b).val+(mul a b).val at h
    have pp := (mul a b).property
    omega
  · by_contra bad
    have lab := label_of_pos_slot atR (by omega)
    have eq := S.geometricIsolation a b (add a b) _ ord lab
      (Or.inl rfl) (Or.inr (Or.inr rfl))
    have h := congrArg Subtype.val eq
    change (add a b).val=(add a b).val*(a.val*b.val) at h
    have pp := prod_bound a.val b.val a.property b.property
    have ll := S.ordinaryMin _ ord
    change 6<a.val+b.val at ll
    have lt := Nat.mul_lt_mul_of_pos_left (show 1<a.val*b.val by omega) (add a b).property
    rw [Nat.mul_one] at lt
    omega

theorem mem_point_same {a b x y v : P} (q : SameChainPair a b x y) :
    v ∈ pointInputs (a,b) → v ∈ pointInputs (x,y) := by
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact id
  · exact points_swap.mp

theorem close_ancestor_input_depth (base : RoundState) (A : StockBook) (c n : P)
    (LA : Layer (toBoard base.entries) A.board base.cut c n)
    {a b x : P} {r : Slot}
    (mem : (a,b) ∈ closeAncestors (roundRoots base.entries base.cut n
      (Deferrals n A.time.ordinary base.paid))) (openP : ¬base.paid a b)
    (inp : x ∈ pointInputs (a,b)) (atR : A.board x r) : 10*r.2<c.val := by
  classical
  obtain ⟨⟨j,k⟩,root,anc⟩ := mem_closeAncestors.mp mem
  have hc := history_chain_closed base.roundFacts.history base.paidSym
  change Reaches a b j k at anc
  rw [roundRoots,Finset.mem_union] at root
  rcases root with root|root
  · obtain ⟨m,hm,he⟩ := Finset.mem_image.mp root
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    obtain ⟨v,mLink,vBound⟩ : ∃ v, Link A.board m v ∧ v.val≤c.val := by
      rcases Finset.mem_insert.mp hm with e|old
      · subst m
        exact ⟨c,LA.active,Nat.le_refl _⟩
      · obtain ⟨v,h,lt⟩ := mem_seenInputs.mp old
        exact ⟨v,liftLink LA.ext h,by have := LA.increasing; omega⟩
    rcases anc.last with same|⟨u,w,pre,pair⟩
    · have required := mem_point_same same inp
      simp only [pointInputs,List.mem_cons,List.not_mem_nil,or_false] at required
      rcases required with rfl|rfl|rfl|rfl
      · exact linked_input_depth A.valid LA.active (Nat.le_refl _) atR
      · exact linked_input_depth A.valid mLink vBound atR
      · exact stock_geometric_ready A.valid LA.active mLink vBound atR (Or.inl rfl)
      · exact stock_geometric_ready A.valid LA.active mLink vBound atR (Or.inr rfl)
    · have reach := Reaches.next pre
      rcases pair with ⟨_,p⟩|⟨_,p⟩
      · exact stock_product_child_ancestor_inputs A.valid reach (p.symm ▸ mLink) vBound inp atR
      · exact stock_product_child_ancestor_inputs A.valid reach (p.symm ▸ LA.active) (Nat.le_refl _) inp atR
  · rw [structuralRoots] at root
    obtain ⟨⟨u,w⟩,hw,he⟩ := Finset.mem_image.mp root
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl⟩ := he
    rcases (Finset.mem_filter.mp hw).2 with product|⟨sum,ndefer⟩
    · exact stock_product_child_ancestor_inputs A.valid anc (product.symm ▸ LA.active)
        (Nat.le_refl _) inp atR
    · have m := anchor_candidate_bound (Or.inl sum) anc (pointInputs_to_inputsFor inp)
      by_cases ord : A.time.ordinary n
      · have hPaid : base.paid u w := by
          exact Classical.byContradiction (fun nh => ndefer ⟨sum,ord,nh⟩)
        have nf : NonFork (add u w) (mul u w) := by
          intro h
          have lg := A.valid.ordinaryMin _ ord
          rw [← sum] at lg
          change 6<(add u w).val at lg
          rcases h with ⟨e,_⟩|⟨e,_⟩ <;> omega
        rcases anc.through_parent (Or.inl ⟨rfl,rfl⟩) nf with same|pre
        · apply stock_sum_child_input A.valid (sum.symm ▸ ord) c.property _ (mem_point_same same inp) atR
          intro s row
          exact linked_input_depth A.valid (sum.symm ▸ LA.active) (Nat.le_refl _) row
        · exact False.elim (openP (hc _ _ _ _ hPaid pre))
      · exact linked_nearby_depth A.valid LA.active (Nat.le_refl _) atR m ord

theorem prepared_depth_complete : PreparedDepthBound := by
  classical
  intro base A S c n LA ca lowA only es located x hx
  obtain ⟨r,hr⟩ := located x hx
  refine ⟨r,hr,?_⟩
  by_cases xA : A.board x r
  · obtain ⟨⟨a,b⟩,hpair,hxP⟩ := List.mem_flatMap.mp hx
    obtain ⟨mem,openP⟩ := mem_unpaid.mp (Finset.mem_toList.mp hpair)
    rcases mem_joinedFinset.mp mem with close|⟨u,w,close,wait,q⟩
    · exact close_ancestor_input_depth base A c n LA close openP hxP xA
    · have pu : ¬base.paid u w := by
        rcases wait with old|newH
        · exact base.roundFacts.history.pending _ _ old
        · exact newH.2.2
      have ord : A.time.ordinary (add u w) := by
        rcases wait with old|newH
        · exact ca.ordinary _ (base.waitOrdinary _ _ old)
        · exact newH.1.symm ▸ newH.2.1
      exact stock_sum_child_input A.valid ord c.property
        (fun _ h => close_ancestor_input_depth base A c n LA close pu (by simp [pointInputs]) h)
        (mem_point_same q.symm hxP) xA
  · rw [only x r hr xA, Nat.mul_zero]
    exact c.property

theorem original_complete : ∃ f : P → P, Ratio f ∧ Function.Injective f :=
  original_of_prepared_depths prepared_depth_complete

theorem machine_complete : Nonempty (Machine RoundState) :=
  machine_of_roundExtension
    (roundExtension_of_ready_rounds (planned_inputs_bound_of_prepared prepared_depth_complete))

end Iteration

#print axioms Iteration.close_ancestor_input_depth
#print axioms Iteration.prepared_depth_complete
#print axioms Iteration.machine_complete
#print axioms Iteration.original_complete

