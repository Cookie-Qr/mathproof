import AgeDepth
import AnchorDepth

namespace Iteration

theorem seed_label_depth_limit {S : RoundState} (kept : Ext seed (toBoard S.entries))
    {v : P} {slot : Slot} (lab : Label seed v) (atSlot : toBoard S.entries v slot) :
    slot.2≤C 30 := by
  obtain ⟨t,ht⟩ := lab
  have e := S.good.unique atSlot (kept ht)
  rw [e]
  exact (seed_label_bounds ht).2.2

theorem seed_thirty_label : seed (pos (C 30)) (30,1) := by
  change ((pos (C 30)).val,(30,1)) ∈ entries
  decide +kernel

theorem ordinary_exceeds_seed_depth {S : RoundState} (kept : Ext seed (toBoard S.entries))
    {v : P} (ord : S.clock.ordinary v) : 100*(C 30+1)<v.val := by
  have first := S.seedBirth _ _ seed_thirty_label
  have x := S.ordinaryAge _ ord
  have lower := S.clock.rules.priorBudget _ _ (S.clock.age v) (kept seed_thirty_label)
    (by rw [first]; exact x)
  have cval : (pos (C 30)).val = C 30 := by decide
  rw [cval] at lower
  have over := S.ordinaryBig _ ord
  have p : (C 30)^20≤(100*S.clock.capAt (S.clock.age v))^20 :=
    Nat.pow_le_pow_left (by omega) _
  exact (by decide : 100*(C 30+1)≤(C 30)^20).trans_lt (p.trans_lt over)

theorem successor_of_placed_label_large {S : RoundState} (kept : Ext seed (toBoard S.entries))
    {v : P} {s : Slot} (positive : 0<s.2)
    (next : toBoard S.entries v (down s 1)) : 100*(C 30+1)<v.val := by
  rcases S.kinds v ⟨s,next⟩ with ord|⟨t,ht⟩
  · exact ordinary_exceeds_seed_depth kept ord
  · have ht' := S.good.unique (kept ht) next
    rcases seed_label_origin ht with ⟨i,_,_,first⟩|⟨a,b,w,mem,eq,_⟩
    · have depth : (down s 1).2=1 := ht' ▸ first
      change s.2+1=1 at depth
      omega
    · have big := seed_special_large mem
      rw [eq]
      exact (by decide : 100*(C 30+1)≤(C 30)^20).trans_lt big

theorem ordinary_product_divisor_is_shallow {S : RoundState}
    (kept : Ext seed (toBoard S.entries)) {p v z : P} {t : Slot} {c : Nat}
    (pOrd : S.clock.ordinary p) (link : Link (toBoard S.entries) p v)
    (block : v.val≤c) (loc : toBoard S.entries z t) (divisor : z.val∣p.val) :
    10*(t.2+1)<c := by
  obtain ⟨s,hp,hn⟩ := link
  obtain ⟨r,hr⟩ := S.ordinaryLabel p pOrd
  have eq := S.good.unique hp hr
  have dP : 0<s.2 := by rw [eq]; simp [down]
  have hb := S.depth v (down s 1) hn (by simp [down])
  change 100*(s.2+2)<v.val at hb
  by_cases head : t.2=0
  · omega
  · have zLab := label_of_pos_slot loc (by omega)
    rcases S.kinds z zLab with od|sdl
    · have depth := S.divDepth z p t s od pOrd loc hp divisor
      omega
    · have depth := seed_label_depth_limit kept sdl loc
      have big := successor_of_placed_label_large kept dP hn
      omega

theorem ordinary_product_ancestor_is_shallow {S : RoundState}
    (kept : Ext seed (toBoard S.entries)) {a b x y v : P} {s t : Slot} {c : Nat}
    (anc : Reaches x y a b) (pOrd : S.clock.ordinary (mul a b))
    (link : Link (toBoard S.entries) (mul a b) v) (block : v.val≤c)
    (locX : toBoard S.entries x s) (locY : toBoard S.entries y t) :
    10*(s.2+1)<c ∧ 10*(t.2+1)<c :=
  ⟨ordinary_product_divisor_is_shallow kept pOrd link block locX anc.coordinates_dvd.1,
    ordinary_product_divisor_is_shallow kept pOrd link block locY anc.coordinates_dvd.2⟩

theorem special_anchor_is_shallow {S : RoundState}
    (kept : Ext seed (toBoard S.entries)) {p v x : P} {s : Slot} {c : Nat}
    (pSeed : Label seed p) (link : Link (toBoard S.entries) p v) (block : v.val≤c)
    (located : toBoard S.entries x s) (inRange : x.val≤(p.val+2)^6) :
    10*(s.2+1)<c := by
  obtain ⟨r,hp,hn⟩ := link
  obtain ⟨u,hu⟩ := pSeed
  have rp := S.good.unique hp (kept hu)
  have posR : 0<r.2 := by rw [rp]; simp [down]
  have big := successor_of_placed_label_large kept posR hn
  by_cases e : s.2=0
  · omega
  · have lab := label_of_positive_slot located (by omega)
    rcases S.kinds x lab with ord|old
    · have older := S.seedBirth p (down u 1) hu
      have late := S.ordinaryAge x ord
      have later : S.clock.age p<S.clock.age x := by omega
      have far := S.later_placement_outside hp lab later
      omega
    · have d := seed_label_depth_limit kept old located
      omega

theorem seed_depth_one_column {v : P} {s : Slot} (vSeed : seed v (down s 1)) (head : s.2=0) :
    s.1≤30 := by
  have h : ∀ e ∈ entries, e.2.2=1 → e.2.1≤30 := by decide +kernel
  exact h (v.val,down s 1) vSeed (by simp [down,head])

theorem seed_linked_head_nearby_shallow {S : RoundState}
    (kept : Ext seed (toBoard S.entries)) {p v x : P} {r s : Slot} {c : Nat}
    (head : toBoard S.entries p r) (depth : r.2=0)
    (next : toBoard S.entries v (down r 1)) (vSeed : Label seed v) (block : v.val≤c)
    (look : toBoard S.entries x s) (near : x.val≤(p.val+2)^6) : s.2+1<c := by
  obtain ⟨q,vq⟩ := vSeed
  have te := S.good.unique next (kept vq)
  have vAtR : seed v (down r 1) := te.symm ▸ vq
  have colBound := seed_depth_one_column vAtR depth
  have pHead := seed_headed v (down r 1) vAtR
  change seed (pos r.1) (r.1,0) at pHead
  have req : (r.1,0)=r := Prod.ext rfl depth.symm
  have pEq := S.good.disjoint head (kept (req ▸ pHead))
  have pSmall : p.val≤30 := by
    rw [pEq]
    change max 1 r.1≤30
    omega
  have ageP : S.clock.age p=0 := S.seedBirth _ _ (pEq.symm ▸ pHead)
  have big := S.depth v (down r 1) next (by simp [down])
  by_cases e : s.2=0
  · change 100*(r.2+1+1)<v.val at big
    omega
  · have xLab := label_of_positive_slot look (by omega)
    rcases S.kinds _ xLab with ord|⟨t,xt⟩
    · have ag := S.ordinaryAge _ ord
      have far := S.later_placement_outside head xLab (by omega)
      omega
    · have num : x.val≤(30+2)^6 := near.trans (Nat.pow_le_pow_left (by omega) _)
      rcases seed_label_origin xt with ⟨_,_,_,depth1⟩|⟨a,b,w,mem,eq,_⟩
      · have req := S.good.unique look (kept xt)
        rw [req,depth1]
        change 100*(r.2+1+1)<v.val at big
        omega
      · have bad := seed_special_large mem
        rw [← eq] at bad
        have bound : ((30:Nat)+2)^6 ≤ (C 30)^20 := by decide
        omega

theorem ordinary_linked_head_nearby_shallow {S : RoundState}
    {p v x : P} {r s : Slot} {c : Nat}
    (head : toBoard S.entries p r) (vOrd : S.clock.ordinary v)
    (oldHead : S.clock.age p < S.clock.age v)
    (block : v.val≤c) (look : toBoard S.entries x s) (near : x.val≤(p.val+2)^6) :
    s.2+1<c := by
  by_cases d : s.2=0
  · have h := S.ordinaryMin _ vOrd
    omega
  · have lab := label_of_positive_slot look (by omega)
    have e : S.clock.age x≤S.clock.age p := by
      by_contra! later
      exact Nat.not_lt_of_ge near (S.later_placement_outside head lab later)
    have small := S.old_placement_shallow look (e.trans_lt oldHead) vOrd
    have vb := S.ordinaryMin _ vOrd
    omega

theorem head_anchored_plan_slots {S : RoundState} (kept : Ext seed (toBoard S.entries))
    {a b n x y v C' : P} {r s : Slot} {c : Nat}
    (act : add a b=n ∨ mul a b=n) (anc : Reaches x y (add a b) (mul a b))
    (input : v ∈ inputsFor (x,y)) (head : toBoard S.entries n r) (headDepth : r.2=0)
    (next : toBoard S.entries C' (down r 1)) (block : C'.val≤c)
    (strict : S.clock.ordinary C' → S.clock.age n<S.clock.age C')
    (location : toBoard S.entries v s) : s.2+1<c := by
  have h := anchor_candidate_bound act anc input
  rcases S.kinds C' ⟨r,next⟩ with ord|base
  · exact ordinary_linked_head_nearby_shallow head ord (strict ord) block location h
  · exact seed_linked_head_nearby_shallow kept head headDepth next base block location h


end Iteration

#print axioms Iteration.successor_of_placed_label_large
#print axioms Iteration.ordinary_product_ancestor_is_shallow
#print axioms Iteration.special_anchor_is_shallow
#print axioms Iteration.seed_linked_head_nearby_shallow
#print axioms Iteration.ordinary_linked_head_nearby_shallow
#print axioms Iteration.head_anchored_plan_slots

