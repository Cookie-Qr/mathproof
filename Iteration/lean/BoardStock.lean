import RoundState
import BirthBridge
import CohortPurity

namespace Iteration

structure BoardStock (l : List Entry) (T : TimeLedger l) (K : List Stamp) : Prop where
  good : Good (toBoard l)
  heads : Headed (toBoard l)
  depth : ShallowLabels (toBoard l)
  values : LabelValues (toBoard l)
  separated : LabelsSeparated (toBoard l)
  ordinaryLabel : ∀ x, T.ordinary x → Label (toBoard l) x
  kinds : ∀ x, Label (toBoard l) x → T.ordinary x ∨ Label seed x
  seedKept : Ext seed (toBoard l)
  seedBirth : ∀ x s, seed x s → T.age x=0
  ordinaryAge : ∀ x, T.ordinary x → 0<T.age x
  ordinaryBig : ∀ x, T.ordinary x → (100*T.capAt (T.age x))^20 < x.val
  ordinaryMin : ∀ x, T.ordinary x → 6<x.val
  cohortApart : ∀ x y, T.ordinary x → T.ordinary y → T.age x=T.age y → x.val<y.val → Apart x.val y.val
  cohortPure : CohortPurity T
  geometricIsolation : OrdinaryIsolated (toBoard l) T.ordinary
  divDepth : DivDepth (toBoard l) T.ordinary
  stampOrigin : ∀ k ∈ K, Nonempty (StampOrigin T k)
  stamped : OldStamps (toBoard l) T.ordinary K

structure BatchChanges (l W : List Entry) (M : Nat) (K I : List Stamp) : Prop where
  fresh : ∀ a p q, toBoard l a p → toBoard W a q → False
  good : Good (toBoard (l++W))
  headAfter : ∀ v s, toBoard W v s → toBoard (l++W) (pos s.1) (s.1,0)
  block : BirthBlock l W M
  labels : LabelValues (toBoard W)
  low : ∀ x, Label (toBoard W) x → ¬128∣x.val
  newSize : ∀ x, Label (toBoard W) x → (100*M)^20<x.val ∧ 6<x.val
  allDepth : ∀ x w s, Label (toBoard W) x → toBoard W w s → s.2<x.val
  avoid : FreshAvoidance W K
  pureBatch : NoMixedBatch W
  origins : ∀ k ∈ I, ∃ x s, toBoard W x s ∧ 0<s.2 ∧ k.bound=M ∧ k.depth=s.2 ∧ k.r∣x.val
  stamps : ∀ x s, Label (toBoard W) x → toBoard W x s → ∃ k ∈ I, k.depth=s.2 ∧ k.r∣x.val

theorem cap_neighborhood_scale (M : Nat) : M≤(M+2)^4 := by
  have p : M+2≤(M+2)^4 := by
    simpa only [pow_one] using (Nat.pow_le_pow_right (by omega : 0<M+2) (by decide : 1≤4))
  exact (by omega : M≤M+2).trans p

theorem stock_append {l W : List Entry} {M M' : Nat} {T : TimeLedger l}
    {K I : List Stamp} (stock : BoardStock l T K) (batch : BatchChanges l W M K I)
    (capNew : capBoard (l++W) M') :
    let T' := T.makeNext M M' batch.block.cap capNew stock.heads batch.good batch.fresh
      (fun x h => (cap_neighborhood_scale M).trans_lt (batch.block.value x h))
      batch.low batch.allDepth
    BoardStock (l++W) T' (K++I) := by
  dsimp only
  let T' := T.makeNext M M' batch.block.cap capNew stock.heads batch.good batch.fresh
    (fun x h => (cap_neighborhood_scale M).trans_lt (batch.block.value x h))
    batch.low batch.allDepth
  change BoardStock (l++W) T' (K++I)
  have ext : Ext (toBoard l) (toBoard (l++W)) := by rw [toBoard_append]; exact write_ext
  have split {x s} (h : toBoard (l++W) x s) : toBoard l x s ∨ toBoard W x s := by
    simpa only [toBoard_append,writeBoard] using h
  have newIn {x s} (h : toBoard W x s) : toBoard (l++W) x s := by
    rw [toBoard_append]
    exact Or.inr h
  have oldAge {x s} (h : toBoard l x s) : T'.age x=T.age x := markAge_old batch.fresh h
  have newAge {x s} (h : toBoard W x s) : T'.age x=T.now+1 := markAge_new h
  have oldBudget {t : Nat} (h : t≤T.now) : T'.capAt t=T.capAt t := if_pos h
  have thisBudget : T'.capAt (T.now+1)=M := by
    change markCap T.capAt T.now M M' (T.now+1)=M
    simp [markCap]
  have oldLabelAge {x} (h : Label (toBoard l) x) : T'.age x=T.age x ∧ T.age x≤T.now := by
    obtain ⟨s,hs⟩ := h
    exact ⟨oldAge hs,T.ageBound _ _ hs⟩
  have newLabelAge {x} (h : Label (toBoard W) x) : T'.age x=T.now+1 := by
    obtain ⟨s,hs⟩ := h
    exact newAge hs
  have embedOld {x} (h : Label (toBoard l) x) : Label (toBoard (l++W)) x :=
    label_append.mpr (Or.inl h)
  have embedNew {x} (h : Label (toBoard W) x) : Label (toBoard (l++W)) x :=
    label_append.mpr (Or.inr h)
  refine ⟨batch.good,?_,batch.block.shallow_preserved stock.depth,?_,
    batch.block.separated_preserved stock.separated,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,batch.block.neighbor_preserved stock.ordinaryLabel stock.geometricIsolation,
    batch.block.divDepth_preserved batch.good stock.divDepth stock.ordinaryLabel stock.stamped batch.avoid,?_,?_⟩
  · intro x s h
    exact (split h).elim (fun h => ext (stock.heads x s h)) (batch.headAfter x s)
  · intro x h
    exact (label_append.mp h).elim (stock.values x) (batch.labels x)
  · rintro x (h|h)
    · exact embedOld (stock.ordinaryLabel x h)
    · exact embedNew h
  · intro x h
    rcases label_append.mp h with h|h
    · exact (stock.kinds x h).imp_left Or.inl
    · exact Or.inl (Or.inr h)
  · exact fun _ _ h => ext (stock.seedKept h)
  · intro x s h
    rw [oldAge (stock.seedKept h)]
    exact stock.seedBirth x s h
  · rintro x (h|h)
    · rw [(oldLabelAge (stock.ordinaryLabel _ h)).1]
      exact stock.ordinaryAge _ h
    · rw [newLabelAge h]
      omega
  · rintro x (h|h)
    · obtain ⟨eq,bound⟩ := oldLabelAge (stock.ordinaryLabel _ h)
      rw [eq,oldBudget bound]
      exact stock.ordinaryBig _ h
    · rw [newLabelAge h,thisBudget]
      exact (batch.newSize _ h).1
  · rintro x (h|h)
    · exact stock.ordinaryMin _ h
    · exact (batch.newSize _ h).2
  · rintro x y (ox|nx) (oy|ny) eq rank
    · rw [(oldLabelAge (stock.ordinaryLabel _ ox)).1,(oldLabelAge (stock.ordinaryLabel _ oy)).1] at eq
      exact stock.cohortApart x y ox oy eq rank
    · obtain ⟨hx,bx⟩ := oldLabelAge (stock.ordinaryLabel _ ox)
      rw [hx,newLabelAge ny] at eq
      omega
    · obtain ⟨hy,by'⟩ := oldLabelAge (stock.ordinaryLabel _ oy)
      rw [hy,newLabelAge nx] at eq
      omega
    · exact batch.block.apart x y nx ny rank
  · have H : ClockStep T T' :=
      ⟨fun _ _ h => oldAge h,fun _ _ h => newAge h,fun _ h => oldBudget h⟩
    exact H.keep_cohort_pure stock.cohortPure stock.ordinaryLabel (fun _ => Iff.rfl) batch.pureBatch
  · intro k mem
    rcases List.mem_append.mp mem with mem|mem
    · obtain ⟨u⟩ := stock.stampOrigin k mem
      refine ⟨⟨u.value,u.slot,ext u.lab,u.depthPositive,?_,u.depth,?_,u.divides⟩⟩
      · rw [oldAge u.lab,oldBudget (T.ageBound _ _ u.lab)]
        exact u.bound
      · rw [oldAge u.lab]
        exact u.agePositive
    · obtain ⟨x,s,lx,pos,kb,kd,div⟩ := batch.origins k mem
      refine ⟨⟨x,s,newIn lx,pos,?_,kd,?_,div⟩⟩
      · rw [newAge lx,thisBudget]
        exact kb
      · rw [newAge lx]
        omega
  · rintro x s (ho|hn) atSlot
    · obtain ⟨t,ht⟩ := stock.ordinaryLabel _ ho
      have e := batch.good.unique atSlot (ext ht)
      rw [e]
      obtain ⟨k,mem,dk,rk⟩ := stock.stamped x _ ho ht
      exact ⟨k,List.mem_append.mpr (Or.inl mem),dk,rk⟩
    · obtain ⟨t,ht⟩ := hn
      have e := batch.good.unique atSlot (newIn ht)
      rw [e]
      obtain ⟨k,mem,dk,rk⟩ := batch.stamps x _ ⟨t,ht⟩ ht
      exact ⟨k,List.mem_append.mpr (Or.inr mem),dk,rk⟩

theorem protected_head {B : Board} (hd : Headed B) {x y : P} {s : Slot}
    (h : ProtectedAddress B x y s) : B (pos s.1) (s.1,0) := by
  obtain ⟨r,t,c,hr,_,_,_,rfl⟩ := h
  exact hd x r hr

theorem protected_depth_pos {B : Board} {x y : P} {s : Slot}
    (h : ProtectedAddress B x y s) : 0<s.2 := by
  obtain ⟨r,t,c,_,_,_,_,rfl⟩ := h
  exact Nat.add_pos_right _ c.property

theorem batch_changes_of_result {l : List Entry} {T : TimeLedger l}
    {M N : Nat} {K : List Stamp} {a b : P} {g y d u Z X W : Nat} {sZ sX sW : Slot}
    (stock : BoardStock l T K) (cap : capBoard l M)
    (res : BatchResult a.val b.val g y d u sX.2 sW.2 N K Z X W)
    (whereTo : TicketSlots (toBoard l) a b g sX sW sZ)
    (good : Good (toBoard (l++batchWrites g Z X W sZ sX sW)))
    (big : (M+2)^4≤N) (scale : (100*M)^20≤N) (nBig : 100≤N) (stampFit : 4*(M+8)≤N)
    (depths : WriteDepthsFit (batchWrites g Z X W sZ sX sW) N) :
    ∃ I, BatchChanges l (batchWrites g Z X W sZ sX sW) M K I := by
  let writes := batchWrites g Z X W sZ sX sW
  obtain ⟨I,how,source⟩ := res.stamps_for_writes (sZ:=sZ) nBig stampFit
  have small : M≤N := (cap_neighborhood_scale _).trans big
  refine ⟨I,⟨?_,good,?_,res.birth_block cap big depths,?_,?_,?_,?_,
    res.write_avoidance,positive_writes_pure (fun e h => (depths e h).1),?_,?_⟩⟩
  · intro v old newS oldH newH
    change (v.val,newS) ∈ writes at newH
    exact Nat.not_lt_of_ge ((cap _ _ oldH).trans small) (res.write_value newH).1
  · intro v s h
    change (v.val,s) ∈ writes at h
    rcases mem_batchWrites h with he|he|⟨ng,he⟩
    · have e : s=sX := congrArg Prod.snd he
      rw [e]
      rw [toBoard_append]
      exact write_ext (protected_head stock.heads whereTo.forX)
    · have e : s=sW := congrArg Prod.snd he
      rw [e]
      rw [toBoard_append]
      exact write_ext (protected_head stock.heads whereTo.forW)
    · have e : s=sZ := congrArg Prod.snd he
      rw [e]
      rw [toBoard_append]
      exact write_ext (protected_head stock.heads (whereTo.forZ ng))
  · rintro x ⟨s,hs⟩
    have ok := res.write_value (show (x.val,down s 1) ∈ writes from hs)
    exact ⟨ok.2.2.1,marked_nonsquare ok.2.1⟩
  · rintro x ⟨s,hs⟩
    exact (res.write_value (show (x.val,down s 1) ∈ writes from hs)).2.2.2
  · rintro x ⟨s,hs⟩
    have b := (res.write_value (show (x.val,down s 1) ∈ writes from hs)).1
    exact ⟨scale.trans_lt b,by omega⟩
  · rintro x w s ⟨r,hr⟩ hw
    have b := (res.write_value (show (x.val,down r 1) ∈ writes from hr)).1
    have ds := (depths (w.val,s) hw).2
    change 100*(s.2+1)≤N at ds
    omega
  · intro k hk
    obtain ⟨e,he,hM,hd,div,_⟩ := source k hk
    have pv : 0<e.1 := Nat.zero_lt_of_lt (res.write_value he).1
    exact ⟨⟨e.1,pv⟩,e.2,he,(depths e he).1,hM,hd,div⟩
  · intro x s _ hs
    obtain ⟨k,hk,_,dep,dv,_⟩ := how (x.val,s) hs
    exact ⟨k,hk,dep,dv⟩

-- A numerical ticket is actually paid and the complete geometric and
-- timestamp stock is maintained at the resulting board, with fresh stamps.
theorem pay_and_update_stock {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {a b : P} {g y d u : Nat} {sZ sX sW : Slot}
    (stock : BoardStock l T K)
    (ticket : Ticket b.val a.val g y d u sX.2 sW.2 K)
    (whereTo : TicketSlots (toBoard l) a b g sX sW sZ)
    (numerator : NumeratorReady (toBoard l) a b d u)
    (continuation : ContinuationReady (toBoard l) a b g y) :
    ∃ E : List Entry, ∃ T' : TimeLedger E, ∃ K' : List Stamp,
      Ext (toBoard l) (toBoard E) ∧ BoardStock E T' K' ∧ Done (toBoard E) a b ∧
      (g≠1 → Done (toBoard E) (add a b) (mul a b)) := by
  obtain ⟨M,cap⟩ := bounded_list l
  let N := (M+2)^4 + (100*M)^20 + 100*(sZ.2+sX.2+sW.2+10) + 4*(M+8) + 100
  have mN : M≤N := (cap_neighborhood_scale _).trans (by unfold N; omega)
  have capN : ∀ x s, toBoard l x s → x.val≤N := fun x s h => (cap _ _ h).trans mN
  obtain ⟨writes,Z,X,W,shape,res,ext,good,settled,joined⟩ :=
    choose_and_pay_ticket (N:=N) stock.good stock.separated capN ticket whereTo numerator continuation
  change writes = batchWrites g Z X W sZ sX sW at shape
  subst writes
  have atDepth : WriteDepthsFit (batchWrites g Z X W sZ sX sW) N :=
    writeDepthsFit_batch ⟨protected_depth_pos whereTo.forX,by unfold N; omega⟩
      ⟨protected_depth_pos whereTo.forW,by unfold N; omega⟩
      (fun h => ⟨protected_depth_pos (whereTo.forZ h),by unfold N; omega⟩)
  obtain ⟨I,update⟩ := batch_changes_of_result stock cap res whereTo good
    (by unfold N; omega) (by unfold N; omega) (by unfold N; omega) (by unfold N; omega) atDepth
  obtain ⟨M',cap'⟩ := bounded_list (l++batchWrites g Z X W sZ sX sW)
  exact ⟨_,_,K++I,ext,stock_append stock update cap',settled,joined⟩


theorem singleton_member {v x : P} {s t : Slot}
    (h : toBoard [(v.val,s)] x t) : x=v ∧ t=s := by
  have e : (x.val,t)=(v.val,s) := by simpa [toBoard] using h
  exact ⟨Subtype.eq (congrArg Prod.fst e),congrArg Prod.snd e⟩

structure BoardCarry {l E : List Entry} (T : TimeLedger l) (K : List Stamp)
    (T' : TimeLedger E) (K' : List Stamp) : Prop where
  grow : Ext (toBoard l) (toBoard E)
  ordinary : ∀ x, T.ordinary x → T'.ordinary x
  terminal : ∀ a b U, TerminalRecord T K a b U → TerminalRecord T' K' a b U

theorem BoardCarry.refl {l : List Entry} {T : TimeLedger l} {K : List Stamp} :
    BoardCarry T K T K :=
  ⟨fun _ _ h => h,fun _ h => h,fun _ _ _ h => h⟩

theorem BoardCarry.trans {l E F : List Entry} {T : TimeLedger l} {U : TimeLedger E} {V : TimeLedger F}
    {K I J : List Stamp} (first : BoardCarry T K U I) (second : BoardCarry U I V J) :
    BoardCarry T K V J :=
  ⟨fun _ _ h => second.grow (first.grow h),fun x h => second.ordinary x (first.ordinary x h),
    fun a b v h => second.terminal a b v (first.terminal a b v h)⟩

theorem fill_stock_above_with_carry {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {s : Slot} (floor : Nat) (stock : BoardStock l T K) (pos : 0<s.2)
    (head : toBoard l (Iteration.pos s.1) (s.1,0)) (empty : EmptySlot (toBoard l) s) :
    ∃ v : P, ∃ T' : TimeLedger (l++[(v.val,s)]), ∃ k : Stamp,
      BoardCarry T K T' (K++[k]) ∧
      BoardStock (l++[(v.val,s)]) T' (K++[k]) ∧
      toBoard (l++[(v.val,s)]) v s ∧ floor<v.val ∧ (∀ x t, toBoard l x t → x.val<v.val) ∧
      ∀ i ∈ K, ¬i.r∣v.val := by
  obtain ⟨M,cap⟩ := bounded_list l
  let N := (M+2)^4+(100*M)^20+100*(s.2+1)+4*(M+8)+100+floor
  have small : M≤N := (cap_neighborhood_scale _).trans (by unfold N; omega)
  obtain ⟨v,ok,nonzero,ex,gg,placed⟩ :=
    singleton_fill (N:=N) stock.good (fun x t h => (cap _ _ h).trans small) empty K
  let W : List Entry := [(v.val,s)]
  have vbig := ok.1
  obtain ⟨k,hk⟩ := stamp_of_marked ok.2.1
    (by unfold N; omega) (depth:=s.2) (M:=M) (by unfold N; omega)
  have C : BatchChanges l W M K [k] := by
    have isV {x} (la : Label (toBoard W) x) : x=v := by
      obtain ⟨r,hr⟩ := la
      exact (singleton_member hr).1
    refine ⟨?_,gg,?_,⟨cap,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · intro x t u hx hW
      have e := (singleton_member hW).1
      subst x
      exact Nat.not_lt_of_ge ((cap _ _ hx).trans small) vbig
    · intro x t h
      rw [(singleton_member h).2]
      exact ex head
    · intro x lab
      rw [isV lab]
      exact lt_of_le_of_lt (by unfold N; omega) vbig
    · intro x t h _
      obtain ⟨rfl,rfl⟩ := singleton_member h
      exact lt_of_le_of_lt (by unfold N; omega) vbig
    · intro x y hx hy rank
      rw [isV hx,isV hy] at rank
      omega
    · intro x h
      rw [isV h]
      exact ⟨ok.2.2.1,marked_nonsquare ok.2.1⟩
    · intro x h
      rw [isV h]
      exact ok.2.2.2
    · intro x h
      rw [isV h]
      unfold N at vbig
      omega
    · intro x w t lab h
      rw [isV lab,(singleton_member h).2]
      unfold N at vbig
      omega
    · intro x t h _ j hj _
      rw [(singleton_member h).1]
      exact nonzero j hj
    · exact positive_writes_pure (fun e h => by
        have e' : e=(v.val,s) := List.mem_singleton.mp h
        rw [e']
        exact pos)
    · intro j hj
      have e : j=k := by simpa using hj
      subst j
      exact ⟨v,s,List.mem_cons_self,pos,hk.1,hk.2.1,hk.2.2.1⟩
    · intro x t _ h
      obtain ⟨rfl,rfl⟩ := singleton_member h
      exact ⟨k,List.mem_cons_self,hk.2.1,hk.2.2.1⟩
  obtain ⟨M',cap'⟩ := bounded_list (l++W)
  let T' := T.makeNext M M' C.block.cap cap' stock.heads C.good C.fresh
    (fun x h => (cap_neighborhood_scale M).trans_lt (C.block.value x h)) C.low C.allDepth
  have H : ClockStep T T' :=
    ⟨fun _ _ h => markAge_old C.fresh h,fun _ _ h => markAge_new h,fun _ h => if_pos h⟩
  have kbound : ∀ j ∈ [k], j.bound=M := by
    intro j mem
    rw [List.mem_singleton.mp mem]
    exact hk.1
  have carry : BoardCarry T K T' (K++[k]) :=
    ⟨ex,(fun _ h => Or.inl h),fun _ _ _ h => H.keep_terminal cap kbound h⟩
  exact ⟨v,T',k,carry,stock_append stock C cap',placed,(show floor≤N by unfold N; omega).trans_lt vbig,
    fun x t h => ((cap _ _ h).trans small).trans_lt vbig,nonzero⟩

theorem fill_stock_above {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {s : Slot} (floor : Nat) (stock : BoardStock l T K) (pos : 0<s.2)
    (head : toBoard l (Iteration.pos s.1) (s.1,0)) (empty : EmptySlot (toBoard l) s) :
    ∃ v : P, ∃ T' : TimeLedger (l++[(v.val,s)]), ∃ k : Stamp,
      Ext (toBoard l) (toBoard (l++[(v.val,s)])) ∧
      BoardStock (l++[(v.val,s)]) T' (K++[k]) ∧
      toBoard (l++[(v.val,s)]) v s ∧ floor<v.val ∧ (∀ x t, toBoard l x t → x.val<v.val) ∧
      ∀ i ∈ K, ¬i.r∣v.val := by
  obtain ⟨v,T',k,e,g,atS,above,later,free⟩ := fill_stock_above_with_carry floor stock pos head empty
  exact ⟨v,T',k,e.grow,g,atS,above,later,free⟩

theorem fill_stock {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {s : Slot} (stock : BoardStock l T K) (pos : 0<s.2)
    (head : toBoard l (Iteration.pos s.1) (s.1,0)) (empty : EmptySlot (toBoard l) s) :
    ∃ v : P, ∃ T' : TimeLedger (l++[(v.val,s)]), ∃ k : Stamp,
      Ext (toBoard l) (toBoard (l++[(v.val,s)])) ∧
      BoardStock (l++[(v.val,s)]) T' (K++[k]) ∧
      toBoard (l++[(v.val,s)]) v s ∧ (∀ x t, toBoard l x t → x.val<v.val) ∧
      ∀ i ∈ K, ¬i.r∣v.val := by
  obtain ⟨v,T',k,e,g,atS,_,later,free⟩ := fill_stock_above 0 stock pos head empty
  exact ⟨v,T',k,e,g,atS,later,free⟩

theorem add_head_stock_with_carry {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {x : P} (stock : BoardStock l T K) (missing : ∀ s, ¬ toBoard l x s) :
    ∃ T' : TimeLedger (l++[(x.val,(x.val,0))]),
      BoardCarry T K T' K ∧
      BoardStock (l++[(x.val,(x.val,0))]) T' K ∧
      toBoard (l++[(x.val,(x.val,0))]) x (x.val,0) := by
  let W : List Entry := [(x.val,(x.val,0))]
  obtain ⟨ex,gg,newHead⟩ := add_head stock.good stock.heads missing
  obtain ⟨M,cap⟩ := bounded_list l
  have never : ∀ v : P, ¬ Label (toBoard W) v := by
    rintro v ⟨s,hs⟩
    have e : (down s 1).2=0 := congrArg Prod.snd (singleton_member hs).2
    change s.2+1=0 at e
    omega
  have C : BatchChanges l W M K [] := by
    refine ⟨?_,gg,?_,⟨cap,?_,?_,?_⟩,?_,?_,?_,?_,?_,head_only_batch_pure x,?_,?_⟩
    · intro a p q hp hq
      rw [(singleton_member hq).1] at hp
      exact missing _ hp
    · intro a q h
      obtain ⟨rfl,rfl⟩ := singleton_member h
      rw [canon_head]
      exact newHead
    · exact fun x h => False.elim (never x h)
    · intro a s h pos
      rw [(singleton_member h).2] at pos
      exact False.elim ((Nat.lt_irrefl 0) pos)
    · exact fun x _ h => False.elim (never x h)
    · exact fun x h => False.elim (never x h)
    · exact fun x h => False.elim (never x h)
    · exact fun x h => False.elim (never x h)
    · exact fun x _ _ h => False.elim (never x h)
    · intro a s h pos
      rw [(singleton_member h).2] at pos
      exact False.elim ((Nat.lt_irrefl 0) pos)
    · exact fun _ h => False.elim (List.not_mem_nil h)
    · exact fun x _ h => False.elim (never x h)
  obtain ⟨M',cap'⟩ := bounded_list (l++W)
  let T' := T.makeNext M M' C.block.cap cap' stock.heads C.good C.fresh
    (fun x h => (cap_neighborhood_scale M).trans_lt (C.block.value x h)) C.low C.allDepth
  have H : ClockStep T T' :=
    ⟨fun _ _ h => markAge_old C.fresh h,fun _ _ h => markAge_new h,fun _ h => if_pos h⟩
  have vac : ∀ k ∈ ([] : List Stamp), k.bound=M := fun _ h => False.elim (List.not_mem_nil h)
  have carry : BoardCarry T K T' K :=
    ⟨ex,(fun _ h => Or.inl h),fun a b v h => by
      simpa only [List.append_nil] using H.keep_terminal cap vac h⟩
  exact ⟨T',carry,by simpa only [List.append_nil] using stock_append stock C cap',newHead⟩


theorem add_head_stock {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    {x : P} (stock : BoardStock l T K) (missing : ∀ s, ¬ toBoard l x s) :
    ∃ T' : TimeLedger (l++[(x.val,(x.val,0))]),
      Ext (toBoard l) (toBoard (l++[(x.val,(x.val,0))])) ∧
      BoardStock (l++[(x.val,(x.val,0))]) T' K ∧
      toBoard (l++[(x.val,(x.val,0))]) x (x.val,0) := by
  obtain ⟨T',carry,g,here⟩ := add_head_stock_with_carry stock missing
  exact ⟨T',carry.grow,g,here⟩


end Iteration

#print axioms Iteration.stock_append
#print axioms Iteration.pay_and_update_stock
#print axioms Iteration.fill_stock
#print axioms Iteration.add_head_stock

