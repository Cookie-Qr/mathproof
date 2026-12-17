import Geometry
import Iteration.History

namespace Iteration

-- Ordered notation with an explicit swap constructor, so this is the
-- ancestor relation on unordered pairs without a quotient.
inductive Reaches (a b : P) : P → P → Prop
  | here : Reaches a b a b
  | next {x y : P} : Reaches a b x y → Reaches a b (add x y) (mul x y)
  | swap {x y : P} : Reaches a b x y → Reaches a b y x

theorem Reaches.trans {a b x y u v : P} (p : Reaches a b x y)
    (q : Reaches x y u v) : Reaches a b u v := by
  induction q with
  | here => exact p
  | next _ ih => exact .next ih
  | swap _ ih => exact .swap ih

theorem Reaches.bounds {a b x y : P} (p : Reaches a b x y) :
    a.val+b.val ≤ x.val+y.val := by
  induction p with
  | here => exact Nat.le_refl _
  | @next x y _ ih =>
    change _ ≤ (x.val+y.val)+(x.val*y.val)
    omega
  | swap _ ih => omega

theorem Reaches.product_dvd {a b x y : P} (p : Reaches a b x y) :
    a.val*b.val ∣ x.val*y.val := by
  induction p with
  | here => exact dvd_refl _
  | @next x y _ ih =>
    change _ ∣ (x.val+y.val)*(x.val*y.val)
    exact ih.trans ⟨x.val+y.val, mul_comm _ _⟩
  | swap _ ih => simpa [mul_comm] using ih

theorem Reaches.coordinates_dvd {a b x y : P} (p : Reaches a b x y) :
    (a.val ∣ x.val*y.val) ∧ (b.val ∣ x.val*y.val) :=
  ⟨(dvd_mul_right a.val b.val).trans p.product_dvd,
    (dvd_mul_left b.val a.val).trans p.product_dvd⟩

def axisBox (k : Nat) : Finset P :=
  (Finset.range (k+1)).image pos

theorem mem_axisBox {k : Nat} {a : P} (ha : a.val ≤ k) : a ∈ axisBox k := by
  apply Finset.mem_image.mpr
  refine ⟨a.val, Finset.mem_range.mpr (by omega), ?_⟩
  apply Subtype.eq
  exact max_eq_right (by have := a.property; omega)

def pairBox (k : Nat) : Finset (P × P) :=
  (axisBox k).product (axisBox k)

theorem mem_pairBox {k : Nat} {a b : P} (ha : a.val ≤ k) (hb : b.val ≤ k) :
    (a,b) ∈ pairBox k :=
  Finset.mem_product.mpr ⟨mem_axisBox ha,mem_axisBox hb⟩

noncomputable def ancestors (p : P × P) : Finset (P × P) := by
  classical
  exact (pairBox (p.1.val + p.2.val)).filter (fun q => Reaches q.1 q.2 p.1 p.2)

theorem mem_ancestors {a b x y : P} : (a,b) ∈ ancestors (x,y) ↔ Reaches a b x y := by
  classical
  rw [ancestors, Finset.mem_filter]
  refine ⟨And.right, fun reach => ⟨?_,reach⟩⟩
  change (a,b) ∈ pairBox (x.val+y.val)
  have h := reach.bounds
  exact mem_pairBox (by omega) (by omega)

noncomputable def closeAncestors (roots : Finset (P × P)) : Finset (P × P) := by
  classical
  exact roots.biUnion ancestors

theorem mem_closeAncestors {roots : Finset (P × P)} {a b : P} :
    (a,b) ∈ closeAncestors roots ↔ ∃ p ∈ roots, Reaches a b p.1 p.2 := by
  classical
  rw [closeAncestors, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨x,y⟩,hp,hm⟩
    exact ⟨(x,y),hp,mem_ancestors.mp hm⟩
  · rintro ⟨⟨x,y⟩,hp,hm⟩
    exact ⟨(x,y),hp,mem_ancestors.mpr hm⟩

theorem close_roots {roots : Finset (P × P)} {a b : P} (h : (a,b) ∈ roots) :
    (a,b) ∈ closeAncestors roots :=
  mem_closeAncestors.mpr ⟨(a,b),h,.here⟩

theorem close_trans {roots : Finset (P × P)} {a b x y : P} (h : (x,y) ∈ closeAncestors roots)
    (r : Reaches a b x y) : (a,b) ∈ closeAncestors roots := by
  obtain ⟨p,hp,rp⟩ := mem_closeAncestors.mp h
  exact mem_closeAncestors.mpr ⟨p,hp,r.trans rp⟩

-- Roots for the product and sum activation rules. A sum eligible for
-- deferral can be left out by the 'defer' predicate.
noncomputable def structuralRoots (n : P) (defer : P → P → Prop) : Finset (P × P) := by
  classical
  exact ((pairBox n.val).filter
    (fun p => mul p.1 p.2 = n ∨ (add p.1 p.2 = n ∧ ¬ defer p.1 p.2))).image
      (fun p => (add p.1 p.2, mul p.1 p.2))

theorem structural_root_mem {a b n : P} {defer : P → P → Prop}
    (activation : mul a b = n ∨ (add a b = n ∧ ¬ defer a b)) :
    (add a b, mul a b) ∈ structuralRoots n defer := by
  classical
  have box : (a,b) ∈ pairBox n.val := by
    apply mem_pairBox
    · rcases activation with hp|⟨hs,_⟩
      · rw [← hp]
        exact Nat.le_mul_of_pos_right _ b.property
      · rw [← hs]
        exact Nat.le_add_right _ _
    · rcases activation with hp|⟨hs,_⟩
      · rw [← hp]
        exact Nat.le_mul_of_pos_left _ a.property
      · rw [← hs]
        exact Nat.le_add_left _ _
  rw [structuralRoots]
  exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_filter.mpr ⟨box,activation⟩,rfl⟩

noncomputable def seenInputs (l : List Entry) (cut : Nat) : Finset P := by
  classical
  exact (l.toFinset.image (fun e => pos e.1)).filter (Before (toBoard l) cut)

theorem mem_seenInputs {l : List Entry} {cut : Nat} {a : P} :
    a ∈ seenInputs l cut ↔ Before (toBoard l) cut a := by
  classical
  rw [seenInputs,Finset.mem_filter]
  refine ⟨And.right,?_⟩
  intro h
  refine ⟨?_,h⟩
  obtain ⟨v,⟨s,hs,_⟩,_⟩ := h
  exact Finset.mem_image.mpr ⟨(a.val,s),by simpa using hs,
    Subtype.eq (max_eq_right (by have := a.property; omega))⟩

noncomputable def roundRoots (l : List Entry) (cut : Nat) (n : P)
    (defer : P → P → Prop) : Finset (P × P) := by
  classical
  exact (insert n (seenInputs l cut)).image (fun p => (n,p)) ∪ structuralRoots n defer

theorem round_pair_mem {l : List Entry} {cut : Nat} {n a : P} {defer : P → P → Prop}
    (seen : Seen (Before (toBoard l) cut) n a) :
    (n,a) ∈ roundRoots l cut n defer := by
  classical
  rw [roundRoots,Finset.mem_union]
  exact Or.inl (Finset.mem_image.mpr ⟨a,Finset.mem_insert.mpr
    (seen.elim (Or.inr ∘ mem_seenInputs.mpr) Or.inl),rfl⟩)

def SameChainPair (a b x y : P) : Prop := (a=x ∧ b=y) ∨ (a=y ∧ b=x)

theorem SameChainPair.symm {a b x y : P} (h : SameChainPair a b x y) :
    SameChainPair x y a b := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

theorem SameChainPair.trans {a b x y u v : P}
    (h : SameChainPair a b x y) (k : SameChainPair x y u v) :
    SameChainPair a b u v := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k
  · exact k.elim (fun q => Or.inr ⟨q.2,q.1⟩) (fun q => Or.inl ⟨q.2,q.1⟩)

theorem SameChainPair.flip {a b x y : P} (h : SameChainPair a b x y) :
    SameChainPair a b y x := by
  exact h.elim Or.inr Or.inl

def NonFork (x y : P) : Prop :=
  ¬ ((x.val=5 ∧ y.val=6) ∨ (x.val=6 ∧ y.val=5))

theorem ordinary_parent_unique {a b x y : P} (nf : NonFork (add a b) (mul a b))
    (h : SameChainPair (add a b) (mul a b) (add x y) (mul x y)) :
    SameChainPair a b x y := by
  have lift {i j k l : P} : (i.val=k.val ∧ j.val=l.val) ∨ (i.val=l.val ∧ j.val=k.val)
      → SameChainPair i j k l :=
    fun h => h.imp (fun t => ⟨Subtype.eq t.1,Subtype.eq t.2⟩)
      (fun t => ⟨Subtype.eq t.1,Subtype.eq t.2⟩)
  rcases h with ⟨ev,ew⟩|⟨ev,ew⟩
  · exact lift (pair_unique _ _ _ _ (congrArg Subtype.val ev) (congrArg Subtype.val ew))
  · have hs : a.val+b.val=x.val*y.val := congrArg Subtype.val ev
    have hp : a.val*b.val=x.val+y.val := congrArg Subtype.val ew
    apply lift
    rcases lt_trichotomy (a.val+b.val) (a.val*b.val) with lt|eq|gt
    · exact False.elim (nf (Or.inl (two_parents _ _ _ _ a.property b.property hs hp lt)))
    · exact pair_unique _ _ _ _ (eq.trans hp) (eq.symm.trans hs)
    · have hw := two_parents x.val y.val a.val b.val x.property y.property hp.symm hs.symm (by omega)
      exact False.elim (nf (Or.inr ⟨hs.trans hw.2,hp.trans hw.1⟩))

theorem Reaches.by_pair {a b x y : P} (h : SameChainPair a b x y) : Reaches a b x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .here
  · exact .swap .here

theorem Reaches.last {a b x y : P} (h : Reaches a b x y) :
    SameChainPair a b x y ∨ ∃ m n, Reaches a b m n ∧
      SameChainPair (add m n) (mul m n) x y := by
  induction h with
  | here => exact Or.inl (Or.inl ⟨rfl,rfl⟩)
  | @next m n h _ => exact Or.inr ⟨m,n,h,Or.inl ⟨rfl,rfl⟩⟩
  | swap _ ih =>
    rcases ih with eq|⟨m,n,h,eq⟩
    · exact Or.inl eq.flip
    · exact Or.inr ⟨m,n,h,eq.flip⟩

theorem Reaches.through_parent {a b x y u v : P} (h : Reaches a b u v)
    (q : SameChainPair (add x y) (mul x y) u v) (nf : NonFork (add x y) (mul x y)) :
    SameChainPair a b u v ∨ Reaches a b x y := by
  rcases h.last with he|⟨m,n,hm,hn⟩
  · exact Or.inl he
  · have eq := ordinary_parent_unique nf (q.trans hn.symm)
    exact Or.inr (hm.trans (Reaches.by_pair eq.symm))

def ChainClosed (R : Rel2) : Prop :=
  ∀ a b x y, R x y → Reaches a b x y → R a b

def withJoins (R Wait : Rel2) : Rel2 :=
  fun a b => R a b ∨ ∃ x y, R x y ∧ Wait x y ∧
    SameChainPair (add x y) (mul x y) a b

theorem joined_chain_closed {R Wait : Rel2} (closed : ChainClosed R)
    (notFork : ∀ a b, Wait a b → NonFork (add a b) (mul a b)) :
    ChainClosed (withJoins R Wait) := by
  intro a b u v haveUV reach
  rcases haveUV with h|⟨x,y,h,w,e⟩
  · exact Or.inl (closed _ _ _ _ h reach)
  · rcases reach.through_parent e (notFork x y w) with same|anc
    · exact Or.inr ⟨x,y,h,w,e.trans same.symm⟩
    · exact Or.inl (closed _ _ _ _ h anc)

theorem joined_saturated {R Wait : Rel2}
    (sym : ∀ a b, Wait a b → Wait b a)
    (separated : ∀ a b, Wait a b → ¬ Wait (add a b) (mul a b)) :
    ∀ a b, withJoins R Wait a b → Wait a b →
      withJoins R Wait (add a b) (mul a b) := by
  intro a b haveAB w
  rcases haveAB with h|⟨x,y,h,wx,e⟩
  · exact Or.inr ⟨a,b,h,w,Or.inl ⟨rfl,rfl⟩⟩
  · exfalso
    apply separated x y wx
    rcases e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact w
    · exact sym _ _ w

noncomputable def joinedFinset (A : Finset (P × P)) (Wait : Rel2) : Finset (P × P) := by
  classical
  let J := A.filter (fun p => Wait p.1 p.2)
  exact A ∪ J.image (fun p => (add p.1 p.2,mul p.1 p.2)) ∪
    J.image (fun p => (mul p.1 p.2,add p.1 p.2))

theorem mem_joinedFinset {A : Finset (P × P)} {Wait : Rel2} {a b : P} :
    (a,b) ∈ joinedFinset A Wait ↔ withJoins (fun x y => (x,y) ∈ A) Wait a b := by
  classical
  simp only [joinedFinset,Finset.mem_union,Finset.mem_image,Finset.mem_filter,
    Prod.exists,Prod.mk.injEq,withJoins,SameChainPair]
  constructor
  · rintro ((h | ⟨x,y,⟨hx,hw⟩,⟨hs,hp⟩⟩) | ⟨x,y,⟨hx,hw⟩,⟨hp,hs⟩⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x,y,hx,hw,Or.inl ⟨hs,hp⟩⟩
    · exact Or.inr ⟨x,y,hx,hw,Or.inr ⟨hs,hp⟩⟩
  · rintro (h | ⟨x,y,hx,hw,⟨hs,hp⟩|⟨hs,hp⟩⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr ⟨x,y,⟨hx,hw⟩,⟨hs,hp⟩⟩)
    · exact Or.inr ⟨x,y,⟨hx,hw⟩,⟨hp,hs⟩⟩

def unionWait (Wait New : Rel2) : Rel2 := fun a b => Wait a b ∨ New a b

noncomputable def roundPlan (l : List Entry) (cut : Nat) (n : P)
    (Wait New : Rel2) : Finset (P × P) :=
  joinedFinset (closeAncestors (roundRoots l cut n New)) (unionWait Wait New)

def recordDone (D : Rel2) (plan : Finset (P × P)) : Rel2 :=
  fun a b => D a b ∨ (a,b) ∈ plan

theorem close_chain_closed (roots : Finset (P × P)) :
    ChainClosed (fun a b => (a,b) ∈ closeAncestors roots) :=
  fun _ _ _ _ h p => close_trans h p

theorem round_plan_closed {l : List Entry} {cut : Nat} {n : P}
    {Wait New : Rel2} (nf : ∀ a b, unionWait Wait New a b → NonFork (add a b) (mul a b)) :
    ChainClosed (fun a b => (a,b) ∈ roundPlan l cut n Wait New) := by
  intro a b x y hm p
  exact mem_joinedFinset.mpr
    (joined_chain_closed (close_chain_closed _) nf a b x y (mem_joinedFinset.mp hm) p)

theorem round_plan_root {l : List Entry} {cut : Nat} {n a b : P} {Wait New : Rel2}
    (h : (a,b) ∈ roundRoots l cut n New) : (a,b) ∈ roundPlan l cut n Wait New :=
  mem_joinedFinset.mpr (Or.inl (close_roots h))

-- This is a concrete finite plan: once its equations are written, the
-- History invariants can be advanced without further infinite choices.
theorem round_plan_record {l : List Entry} {cut : Nat} {n : P} {D Wait New : Rel2} {plain : P → Prop}
    (closed : ChainClosed D)
    (np : ∀ a b, unionWait Wait New a b → ¬ D a b)
    (nf : ∀ a b, unionWait Wait New a b → NonFork (add a b) (mul a b))
    (sym : ∀ a b, unionWait Wait New a b → unionWait Wait New b a)
    (plainWait : ∀ a b, unionWait Wait New a b → plain (add a b))
    (gap : ∀ a b, plain (add a b) → ¬ plain (add (add a b) (mul a b))) :
    Round (Before (toBoard l) cut) D Wait n
      (recordDone D (roundPlan l cut n Wait New)) New plain := by
  have sep : ∀ a b, unionWait Wait New a b →
      ¬ unionWait Wait New (add a b) (mul a b) :=
    fun a b h h' => gap a b (plainWait a b h) (plainWait _ _ h')
  have structural (a b : P) (activation : mul a b = n ∨ (add a b = n ∧ ¬ New a b)) :
      (add a b, mul a b) ∈ roundPlan l cut n Wait New := by
    classical
    apply round_plan_root
    rw [roundRoots,Finset.mem_union]
    exact Or.inr (structural_root_mem activation)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,plainWait,gap⟩
  · exact fun _ _ h => Or.inl h
  · exact fun _ h => Or.inr (round_plan_root (round_pair_mem h))
  · intro a h
    exact Or.inr (round_plan_closed nf a n n a (round_plan_root (round_pair_mem h)) (.swap .here))
  · exact fun a b h => Or.inr (structural a b (Or.inl h))
  · intro a b h
    by_cases w : New a b
    · exact Or.inr w
    · exact Or.inl (Or.inr (structural a b (Or.inr ⟨h,w⟩)))
  · intro a b paid
    rcases paid with old|pr
    · exact Or.inl (closed _ _ _ _ old (.next .here))
    · exact Or.inr (round_plan_closed nf _ _ _ _ pr (.next .here))
  · intro a b hw paid
    rcases paid with old|pr
    · exact False.elim (np a b hw old)
    · exact Or.inr (mem_joinedFinset.mpr
        (joined_saturated sym sep a b (mem_joinedFinset.mp pr) hw))

end Iteration

#print axioms Iteration.Reaches.coordinates_dvd
#print axioms Iteration.mem_ancestors
#print axioms Iteration.structural_root_mem
#print axioms Iteration.round_pair_mem
#print axioms Iteration.joined_chain_closed
#print axioms Iteration.joined_saturated
#print axioms Iteration.mem_joinedFinset
#print axioms Iteration.round_plan_record

