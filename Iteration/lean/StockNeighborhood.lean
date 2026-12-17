import ProductDepth
import BoardStock
import AnchorDepth

namespace Iteration

theorem stock_old_placement_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {x c : P} {s : Slot}
    (atS : toBoard l x s) (old : T.age x<T.age c)
    (cOrd : T.ordinary c) : 10*s.2 < c.val := by
  by_cases d : s.2=0
  · simpa [d] using c.property
  · have hx := S.depth x s atS (by omega)
    have bound := T.rules.priorBudget x s (T.age c) atS old
    have big := S.ordinaryBig c cOrd
    have gt := cap_le_batch_scale (T.capAt (T.age c))
    omega

theorem stock_later_placement_outside {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {n v : P} {s : Slot}
    (anchor : toBoard l n s) (vLab : Label (toBoard l) v)
    (later : T.age n < T.age v) : (n.val+2)^6 < v.val := by
  have ord : T.ordinary v := by
    rcases S.kinds v vLab with h|⟨t,ht⟩
    · exact h
    · have e := S.seedBirth v (down t 1) ht
      omega
  have bound := T.rules.priorBudget _ _ _ anchor later
  exact (neighbor_le_batch_scale n.property bound).trans_lt (S.ordinaryBig _ ord)

theorem stock_seed_label_depth_limit {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K) (kept : Ext seed (toBoard l))
    {v : P} {slot : Slot} (lab : Label seed v) (atSlot : toBoard l v slot) :
    slot.2≤C 30 := by
  obtain ⟨t,ht⟩ := lab
  have e := S.good.unique atSlot (kept ht)
  rw [e]
  exact (seed_label_bounds ht).2.2

theorem stock_ordinary_exceeds_seed_depth {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K) (kept : Ext seed (toBoard l))
    {v : P} (ord : T.ordinary v) : 100*(C 30+1)<v.val := by
  have first := S.seedBirth _ _ seed_thirty_label
  have x := S.ordinaryAge _ ord
  have lower := T.rules.priorBudget _ _ (T.age v) (kept seed_thirty_label)
    (by rw [first]; exact x)
  have cval : (pos (C 30)).val = C 30 := by decide
  rw [cval] at lower
  have over := S.ordinaryBig _ ord
  have p : (C 30)^20≤(100*T.capAt (T.age v))^20 :=
    Nat.pow_le_pow_left (by omega) _
  exact (by decide : 100*(C 30+1)≤(C 30)^20).trans_lt (p.trans_lt over)

theorem stock_successor_of_placed_label_large {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K) (kept : Ext seed (toBoard l))
    {v : P} {s : Slot} (positive : 0<s.2)
    (next : toBoard l v (down s 1)) : 100*(C 30+1)<v.val := by
  rcases S.kinds v ⟨s,next⟩ with ord|⟨t,ht⟩
  · exact stock_ordinary_exceeds_seed_depth S kept ord
  · have ht' := S.good.unique (kept ht) next
    rcases seed_label_origin ht with ⟨i,_,_,first⟩|⟨a,b,w,mem,eq,_⟩
    · have depth : (down s 1).2=1 := ht' ▸ first
      change s.2+1=1 at depth
      omega
    · have big := seed_special_large mem
      rw [eq]
      exact (by decide : 100*(C 30+1)≤(C 30)^20).trans_lt big

theorem stock_ordinary_product_divisor_is_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K)
    (kept : Ext seed (toBoard l)) {p v z : P} {t : Slot} {c : Nat}
    (pOrd : T.ordinary p) (link : Link (toBoard l) p v)
    (block : v.val≤c) (loc : toBoard l z t) (divisor : z.val∣p.val) :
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
    · have depth := stock_seed_label_depth_limit S kept sdl loc
      have big := stock_successor_of_placed_label_large S kept dP hn
      omega

theorem stock_ordinary_product_ancestor_is_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K)
    (kept : Ext seed (toBoard l)) {a b x y v : P} {s t : Slot} {c : Nat}
    (anc : Reaches x y a b) (pOrd : T.ordinary (mul a b))
    (link : Link (toBoard l) (mul a b) v) (block : v.val≤c)
    (locX : toBoard l x s) (locY : toBoard l y t) :
    10*(s.2+1)<c ∧ 10*(t.2+1)<c :=
  ⟨stock_ordinary_product_divisor_is_shallow S kept pOrd link block locX anc.coordinates_dvd.1,
    stock_ordinary_product_divisor_is_shallow S kept pOrd link block locY anc.coordinates_dvd.2⟩

theorem stock_special_anchor_is_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K)
    (kept : Ext seed (toBoard l)) {p v x : P} {s : Slot} {c : Nat}
    (pSeed : Label seed p) (link : Link (toBoard l) p v) (block : v.val≤c)
    (located : toBoard l x s) (inRange : x.val≤(p.val+2)^6) :
    10*(s.2+1)<c := by
  obtain ⟨r,hp,hn⟩ := link
  obtain ⟨u,hu⟩ := pSeed
  have rp := S.good.unique hp (kept hu)
  have posR : 0<r.2 := by rw [rp]; simp [down]
  have big := stock_successor_of_placed_label_large S kept posR hn
  by_cases e : s.2=0
  · omega
  · have lab := label_of_positive_slot located (by omega)
    rcases S.kinds x lab with ord|old
    · have older := S.seedBirth p (down u 1) hu
      have late := S.ordinaryAge x ord
      have later : T.age p<T.age x := by omega
      have far := stock_later_placement_outside S hp lab later
      omega
    · have d := stock_seed_label_depth_limit S kept old located
      omega

theorem stock_seed_linked_head_nearby_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K)
    (kept : Ext seed (toBoard l)) {p v x : P} {r s : Slot} {c : Nat}
    (head : toBoard l p r) (depth : r.2=0)
    (next : toBoard l v (down r 1)) (vSeed : Label seed v) (block : v.val≤c)
    (look : toBoard l x s) (near : x.val≤(p.val+2)^6) : 10*s.2<c := by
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
  have ageP : T.age p=0 := S.seedBirth _ _ (pEq.symm ▸ pHead)
  have big := S.depth v (down r 1) next (by simp [down])
  by_cases e : s.2=0
  · change 100*(r.2+1+1)<v.val at big
    omega
  · have xLab := label_of_positive_slot look (by omega)
    rcases S.kinds _ xLab with ord|⟨t,xt⟩
    · have ag := S.ordinaryAge _ ord
      have far := stock_later_placement_outside S head xLab (by omega)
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

theorem stock_ordinary_linked_head_nearby_shallow {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K)
    {p v x : P} {r s : Slot} {c : Nat}
    (head : toBoard l p r) (vOrd : T.ordinary v)
    (oldHead : T.age p < T.age v)
    (block : v.val≤c) (look : toBoard l x s) (near : x.val≤(p.val+2)^6) :
    10*s.2<c := by
  by_cases d : s.2=0
  · have h := S.ordinaryMin _ vOrd
    omega
  · have lab := label_of_positive_slot look (by omega)
    have e : T.age x≤T.age p := by
      by_contra! later
      exact Nat.not_lt_of_ge near (stock_later_placement_outside S head lab later)
    have small := stock_old_placement_shallow S look (e.trans_lt oldHead) vOrd
    have vb := S.ordinaryMin _ vOrd
    omega

theorem stock_head_anchored_plan_slots {l : List Entry} {T : TimeLedger l} {K : List Stamp} (S : BoardStock l T K) (kept : Ext seed (toBoard l))
    {a b n x y v C' : P} {r s : Slot} {c : Nat}
    (act : add a b=n ∨ mul a b=n) (anc : Reaches x y (add a b) (mul a b))
    (input : v ∈ inputsFor (x,y)) (head : toBoard l n r) (headDepth : r.2=0)
    (next : toBoard l C' (down r 1)) (block : C'.val≤c)
    (strict : T.ordinary C' → T.age n<T.age C')
    (location : toBoard l v s) : 10*s.2<c := by
  have h := anchor_candidate_bound act anc input
  rcases S.kinds C' ⟨r,next⟩ with ord|base
  · exact stock_ordinary_linked_head_nearby_shallow S head ord (strict ord) block location h
  · exact stock_seed_linked_head_nearby_shallow S kept head headDepth next base block location h


end Iteration

#print axioms Iteration.stock_successor_of_placed_label_large
#print axioms Iteration.stock_ordinary_product_ancestor_is_shallow
#print axioms Iteration.stock_special_anchor_is_shallow
#print axioms Iteration.stock_seed_linked_head_nearby_shallow
#print axioms Iteration.stock_ordinary_linked_head_nearby_shallow
#print axioms Iteration.stock_head_anchored_plan_slots

