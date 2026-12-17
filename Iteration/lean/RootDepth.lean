import BoardStock
import AgeDepth

namespace Iteration

def RootLinkChronology {l : List Entry} (T : TimeLedger l) : Prop :=
  ∀ x v s, toBoard l x s → s.2=0 → toBoard l v (down s 1) →
    T.ordinary v → T.age x < T.age v

theorem stock_ordinary_geometric_result_ready {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) (strict : RootLinkChronology T)
    {a b u v z C : P} {s : Slot}
    (La : Link (toBoard l) a u) (Lb : Link (toBoard l) b v)
    (uc : u.val≤C.val) (vc : v.val≤C.val)
    (zOrd : T.ordinary z) (zAt : toBoard l z s)
    (out : z=add a b ∨ z=mul a b) : 10*s.2<C.val := by
  classical
  have ageZ := S.ordinaryAge z zOrd
  obtain ⟨zs,zls⟩ := S.ordinaryLabel z zOrd
  have zp : 0<s.2 := by rw [S.good.unique zAt zls]; simp [down]
  have sh := S.depth z s zAt zp
  have coveredBy {x w : P} (hx : z=x) (j : Link (toBoard l) x w) (wc : w.val≤C.val) :
      10*s.2<C.val := by
    subst x
    obtain ⟨t,p,q⟩ := j
    have eq := S.good.unique zAt p
    have h := S.depth w _ q (by simp [down])
    rw [eq]
    simp only [down] at h
    omega
  by_cases za : z=a
  · exact coveredBy za La uc
  by_cases zb : z=b
  · exact coveredBy zb Lb vc
  have smallA : a.val < z.val := by
    have ne : a.val≠z.val := fun e => za (Subtype.eq e.symm)
    rcases out with oz|oz
    · have e : z.val=a.val+b.val := congrArg Subtype.val oz
      have bp := b.property
      omega
    · have e : z.val=a.val*b.val := congrArg Subtype.val oz
      have le := Nat.le_mul_of_pos_right a.val b.property
      omega
  have smallB : b.val < z.val := by
    have ne : b.val≠z.val := fun e => zb (Subtype.eq e.symm)
    rcases out with oz|oz
    · have e : z.val=a.val+b.val := congrArg Subtype.val oz
      have ap := a.property
      omega
    · have e : z.val=a.val*b.val := congrArg Subtype.val oz
      have le := Nat.le_mul_of_pos_left b.val a.property
      omega
  let M := T.capAt (T.age z)
  have ordLabel {x : P} (lab : Label (toBoard l) x) (late : 0<T.age x) : T.ordinary x := by
    rcases S.kinds x lab with ord|⟨t,ht⟩
    · exact ord
    · have born := S.seedBirth x _ ht
      omega
  have lateWins {x : P} {t : Slot} (hx : toBoard l x t) (lab : Label (toBoard l) x)
      (late : T.age z<T.age x) : z.val<x.val :=
    ((T.rules.priorBudget z s _ zAt late).trans (cap_le_batch_scale _)).trans_lt
      (S.ordinaryBig _ (ordLabel lab (by omega)))
  have birthClass {x w : P} (xSmall : x.val<z.val) (j : Link (toBoard l) x w)
      (wc : w.val≤C.val) :
      (x.val≤M) ∨ (T.age x=T.age z ∧ T.ordinary x) ∨ (10*s.2<C.val) := by
    obtain ⟨t,xt,wt⟩ := j
    have column (h : t.2=0) : T.age x≤T.age w := by
      apply T.rules.columnAge x w (down t 1) _ wt
      have te : (t.1,0)=t := Prod.ext rfl h.symm
      simpa only [down,te] using xt
    have fromHead (h : t.2=0) (e : T.age z≤T.age x) : 10*s.2<C.val := by
      have lw : Label (toBoard l) w := ⟨t,wt⟩
      have oo : T.ordinary w := ordLabel lw (by have := column h; omega)
      have later := strict x w t xt h wt oo
      have big := lateWins wt lw (by omega)
      omega
    rcases Nat.lt_trichotomy (T.age x) (T.age z) with old|same|late
    · exact Or.inl (T.rules.priorBudget x t _ xt old)
    · by_cases h : t.2=0
      · exact Or.inr (Or.inr (fromHead h (by omega)))
      · exact Or.inr (Or.inl ⟨same,ordLabel (label_of_pos_slot xt (by omega)) (by omega)⟩)
    · by_cases h : t.2=0
      · exact Or.inr (Or.inr (fromHead h (by omega)))
      · have big := lateWins xt (label_of_pos_slot xt (by omega)) late
        omega
  have valOut : z.val=a.val+b.val ∨ z.val=a.val*b.val :=
    out.imp (congrArg Subtype.val) (congrArg Subtype.val)
  have beforePeer {x : P} (peer : T.age x=T.age z) (xo : T.ordinary x) : M<x.val := by
    have big := S.ordinaryBig x xo
    rw [peer] at big
    exact (cap_le_batch_scale M).trans_lt big
  rcases birthClass smallA La uc with oldA|⟨ageA,oa⟩|doneA <;>
    rcases birthClass smallB Lb vc with oldB|⟨ageB,ob⟩|doneB
  · have far := S.ordinaryBig z zOrd
    change (100*M)^20<z.val at far
    have dom := neighbor_le_batch_scale (show 0<M by have := a.property; omega) (Nat.le_refl M)
    change (M+2)^6≤(100*M)^20 at dom
    have q : (M+2)^2≤(M+2)^6 :=
      Nat.pow_le_pow_right (by omega : 0<M+2) (by decide)
    rcases valOut with h|h
    · have bnd : a.val+b.val≤(M+2)^2 := by nlinarith
      omega
    · have bnd : a.val*b.val≤(M+2)^2 := by
        rw [sq]
        exact Nat.mul_le_mul (by omega) (by omega)
      omega
  · have ap := S.cohortApart b z ob zOrd ageB smallB
    have big := beforePeer ageB ob
    rcases valOut with h|h
    · have gap := ap.gap
      omega
    · exact False.elim (ap.indiv ⟨a.val,by rw [h,Nat.mul_comm]⟩)
  · exact doneB
  · have ap := S.cohortApart a z oa zOrd ageA smallA
    have big := beforePeer ageA oa
    rcases valOut with h|h
    · have gap := ap.gap
      omega
    · exact False.elim (ap.indiv ⟨b.val,h⟩)
  · have aa := S.cohortApart a z oa zOrd ageA smallA
    have bb := S.cohortApart b z ob zOrd ageB smallB
    rcases valOut with h|h
    · have gap := aa.gap
      have gap' := bb.gap
      omega
    · rcases Nat.le_total a.val b.val with le|le
      · have ub := aa.limit
        rw [sq] at ub
        have lb := Nat.mul_le_mul_left a.val le
        omega
      · have ub := bb.limit
        rw [sq] at ub
        have lb := Nat.mul_le_mul_right b.val le
        omega
  · exact doneB
  · exact doneA
  · exact doneA
  · exact doneA

theorem stock_seed_label_shallow_of_ordinary_link {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {D x : P} {s : Slot} (dOrd : T.ordinary D)
    (atS : toBoard l x s) (sx : Label seed x) : 10*s.2<D.val := by
  obtain ⟨k,hk⟩ := sx
  have atSeed := S.seedKept hk
  have birth : T.age x=0 := S.seedBirth x _ hk
  have dx : 0<s.2 := by
    rw [S.good.unique atS atSeed]
    simp [down]
  have earlier : T.age x < T.age D := by rw [birth]; exact S.ordinaryAge _ dOrd
  have oldBound := T.rules.priorBudget x s (T.age D) atS earlier
  have large := S.ordinaryBig _ dOrd
  have capBound := cap_le_batch_scale (T.capAt (T.age D))
  have shallow := S.depth x s atS dx
  omega

theorem stock_seed_head_link_known {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {p D : P} {r : Slot} (head : r.2=0)
    (pAt : toBoard l p r) (DAt : toBoard l D (down r 1)) (dSeed : Label seed D) :
    p.val≤30 ∧ seed p r := by
  obtain ⟨k,hk⟩ := dSeed
  have address := S.good.unique DAt (S.seedKept hk)
  have dep : (down k 1).2=1 := by rw [←address]; simp [down,head]
  rcases seed_label_origin hk with ⟨i,hi,hv,_⟩|⟨a,b,w,hw,hv,depth⟩
  · have hb : (D.val,(i+1,1)) ∈ baseEntries := by
      apply List.mem_flatMap.mpr
      exact ⟨i,List.mem_range.mpr hi,by simp [hv]⟩
    have hd : seed D (i+1,1) := List.mem_append_left _ hb
    have hr := S.good.unique DAt (S.seedKept hd)
    have er1 : r.1=i+1 := congrArg Prod.fst hr
    have er : r=(i+1,0) := Prod.ext er1 head
    let u : P := ⟨i+1,Nat.succ_pos _⟩
    have su : seed u (i+1,0) := by
      apply List.mem_append_left _
      apply List.mem_flatMap.mpr
      exact ⟨i,List.mem_range.mpr hi,by simp [u]⟩
    have sameP := S.good.disjoint pAt (er.symm ▸ S.seedKept su)
    subst p
    exact ⟨show i+1≤30 by omega,er.symm ▸ su⟩
  · have cpos : 0 < 4^b := Nat.pow_pos (by decide)
    unfold C at depth
    omega

theorem stock_seed_first_predecessor_small {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {x w : P} (j : Link (toBoard l) x w)
    {t : Slot} (wSeed : seed w (down t 1)) (first : (down t 1).2=1) : x.val≤30 := by
  obtain ⟨r,hr,hw⟩ := j
  have e := congrArg Prod.snd (S.good.unique hw (S.seedKept wSeed))
  change r.2+1=(down t 1).2 at e
  exact (stock_seed_head_link_known S (by omega) hr hw ⟨t,wSeed⟩).1

set_option maxRecDepth 8000 in
theorem stock_seed_geometric_result_ready {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) {a b v z c : P} {s : Slot}
    (La : Link (toBoard l) a c) (Lb : Link (toBoard l) b v) (vc : v.val≤c.val)
    (zSeed : Label seed z) (zAt : toBoard l z s) (out : z=add a b ∨ z=mul a b) :
    10*s.2<c.val := by
  have cLab : Label (toBoard l) c := by obtain ⟨r,_,hr⟩ := La; exact ⟨r,hr⟩
  have vLab : Label (toBoard l) v := by obtain ⟨r,_,hr⟩ := Lb; exact ⟨r,hr⟩
  rcases S.kinds c cLab with co|⟨ct,cs⟩
  · exact stock_seed_label_shallow_of_ordinary_link S co zAt zSeed
  have largeC : 100*((down ct 1).2+1)<c.val := S.depth c _ (S.seedKept cs) (by simp [down])
  have maj : C 30 + 1 < (C 30)^20 := by decide +kernel
  obtain ⟨zt,zs⟩ := zSeed
  have posEq := S.good.unique zAt (S.seedKept zs)
  rw [posEq]
  rcases seed_label_origin cs with ⟨j,jSmall,cFirst,cOne⟩|⟨_,_,_,hc,ceq,_⟩
  · have cBound : c.val≤C 30 := by
      have Q : ∀ i ∈ List.range 30, C (i+1)≤C 30 := by decide +kernel
      rw [cFirst]
      exact Q j (List.mem_range.mpr jSmall)
    rcases seed_label_origin zs with ⟨_,_,_,zOne⟩|⟨_,_,_,zh,zeq,_⟩
    · rw [zOne]
      omega
    · have ab : a.val≤30 := stock_seed_first_predecessor_small S La cs cOne
      have bb : b.val≤30 := by
        rcases S.kinds v vLab with vo|⟨vt,vs⟩
        · have late := S.ordinaryAge v vo
          have ageC := S.seedBirth c _ cs
          have cap := T.rules.priorBudget c _ _ (S.seedKept cs) (show T.age c<T.age v by omega)
          have big := S.ordinaryBig v vo
          have E := cap_le_batch_scale (T.capAt (T.age v))
          omega
        · rcases seed_label_origin vs with ⟨_,_,_,vOne⟩|⟨_,_,_,vh,veq,_⟩
          · exact stock_seed_first_predecessor_small S Lb vs vOne
          · have big := seed_special_large vh
            omega
      have zBound : z.val≤900 := by
        rcases out with e|e
        · have e' : z.val=a.val+b.val := congrArg Subtype.val e
          omega
        · have e' : z.val=a.val*b.val := congrArg Subtype.val e
          rw [e']
          exact (Nat.mul_le_mul ab bb)
      have largeZ := seed_special_large zh
      have absurd : 900<(C 30)^20 := by decide +kernel
      omega
  · have large := seed_special_large hc
    have depth := (seed_label_bounds zs).2.2
    have margin : 10*(C 30) < (C 30)^20 := by decide +kernel
    omega

theorem stock_geometric_result_ready {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K) (strict : RootLinkChronology T)
    {a b v z c : P} {s : Slot} (La : Link (toBoard l) a c) (Lb : Link (toBoard l) b v)
    (vc : v.val≤c.val) (zAt : toBoard l z s) (out : z=add a b ∨ z=mul a b) :
    10*s.2<c.val := by
  by_cases head : s.2=0
  · obtain ⟨t,_,ct⟩ := La
    have big := S.depth c (down t 1) ct (by simp [down])
    change 100*(t.2+1+1)<c.val at big
    omega
  · have zLab := label_of_pos_slot zAt (by omega)
    rcases S.kinds _ zLab with ord|old
    · exact stock_ordinary_geometric_result_ready S strict La Lb (Nat.le_refl _) vc ord zAt out
    · exact stock_seed_geometric_result_ready S La Lb vc old zAt out

theorem stock_geometric_ready {l : List Entry} {T : TimeLedger l} {K : List Stamp}
    (S : BoardStock l T K)
    {a b v z c : P} {s : Slot} (La : Link (toBoard l) a c) (Lb : Link (toBoard l) b v)
    (vc : v.val≤c.val) (zAt : toBoard l z s) (out : z=add a b ∨ z=mul a b) :
    10*s.2<c.val :=
  stock_geometric_result_ready S (fun _ _ _ h d v o =>
    chronological_head_strict S.cohortPure h d v o) La Lb vc zAt out

end Iteration
#print axioms Iteration.stock_ordinary_geometric_result_ready
#print axioms Iteration.stock_seed_geometric_result_ready
#print axioms Iteration.stock_geometric_result_ready
#print axioms Iteration.stock_geometric_ready

