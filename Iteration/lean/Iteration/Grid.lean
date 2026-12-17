import Iteration.Original
namespace Iteration

abbrev Slot := Nat × Nat
def down (s : Slot) (n : Nat) : Slot := (s.1, s.2 + n)
abbrev Board := P → Slot → Prop

structure Good (B : Board) : Prop where
  unique : ∀ {x s t}, B x s → B x t → s = t
  disjoint : ∀ {x y s}, B x s → B y s → x = y

def Jump (B : Board) (x y z : P) : Prop :=
  ∃ s t v, B x s ∧ B y t ∧ B v (down t 1) ∧ B z (down s v.val)

def Done (B : Board) (a b : P) : Prop :=
  ∃ u v w, Jump B a b u ∧ Jump B b a v ∧ Jump B (add a b) (mul a b) w ∧
    u.val + v.val = q (a.val*b.val)*w.val

structure Complete (B : Board)  : Prop extends Good B where
  total : ∀ x, ∃ s, B x s
  below : ∀ {x s}, B x s → ∃ y, B y (down s 1)
  solved : ∀ a b, Done B a b

theorem realize {B : Board} (h : Complete B) : StrongProblem := by
  have exists_step (x : P) : ∃ y, ∀ s, B x s → B y (down s 1) := by
    obtain ⟨s,hs⟩ := h.total x
    obtain ⟨y,hy⟩ := h.below hs
    exact ⟨y, fun t ht => (h.unique hs ht) ▸ hy⟩
  let f := fun x => Classical.choose (exists_step x)
  have step (x s) (hs : B x s) : B (f x) (down s 1) :=
    Classical.choose_spec (exists_step x) s hs
  have walk (x s) (hs : B x s) (k : Nat) : B (iter f x k) (down s k) := by
    induction k with
    | zero => exact hs
    | succ k ih => exact step _ _ ih
  have readJump {x y z} (j : Jump B x y z) : F f x y = z := by
    obtain ⟨s,t,v,hx,hy,hv,hz⟩ := j
    have e := h.disjoint (step y t hy) hv
    subst v
    exact h.disjoint (walk _ _ hx _) hz
  refine ⟨f, ?_, ?_⟩
  · intro a b
    obtain ⟨u,v,w,hu,hv,hw,eq⟩ := h.solved a b
    rw [readJump hu, readJump hv, readJump hw]
    exact eq
  · intro x y e
    obtain ⟨s,hx⟩ := h.total x
    obtain ⟨t,hy⟩ := h.total y
    have hs := step _ _ hx
    rw [e] at hs
    have he := h.unique hs (step _ _ hy)
    have st : s = t := by simpa [down, Prod.ext_iff] using he
    exact h.disjoint (st ▸ hx) hy

def Ext (B D : Board) := ∀ ⦃x s⦄, B x s → D x s
theorem liftJump {B D : Board} (e : Ext B D) {x y z} (j : Jump B x y z) :
    Jump D x y z := by
  obtain ⟨s,t,v,hx,hy,hv,hz⟩ := j
  exact ⟨s,t,v,e hx,e hy,e hv,e hz⟩

theorem liftDone {B D : Board} (e : Ext B D) {a b} (j : Done B a b) :
    Done D a b := by
  obtain ⟨u,v,w,hu,hv,hw,eq⟩ := j
  exact ⟨u,v,w,liftJump e hu,liftJump e hv,liftJump e hw,eq⟩

structure Run (A : Nat → Board) : Prop where
  good : ∀ n, Good (A n)
  mono : ∀ i j, i ≤ j → Ext (A i) (A j)
  total : ∀ x, ∃ i s, A i x s
  fill : ∀ i x s, A i x s → ∃ j y, A j y (down s 1)
  solve : ∀ a b, ∃ i, Done (A i) a b

theorem limit {A} (h : Run A) : Complete (fun x s => ∃ i, A i x s) := by
  constructor
  · constructor
    · rintro x s t ⟨i,hi⟩ ⟨j,hj⟩
      exact (h.good (max i j)).unique (h.mono i _ (Nat.le_max_left i j) hi)
        (h.mono j _ (Nat.le_max_right i j) hj)
    · rintro x y s ⟨i,hi⟩ ⟨j,hj⟩
      exact (h.good (max i j)).disjoint (h.mono i _ (Nat.le_max_left i j) hi)
        (h.mono j _ (Nat.le_max_right i j) hj)
  · intro x
    obtain ⟨i,s,hs⟩ := h.total x
    exact ⟨s,i,hs⟩
  · rintro x s ⟨i,hi⟩
    obtain ⟨j,y,hy⟩ := h.fill i x s hi
    exact ⟨y,j,hy⟩
  · intro a b
    obtain ⟨i,hi⟩ := h.solve a b
    exact liftDone (fun _ _ hx => ⟨i,hx⟩) hi

theorem run_suffices {A} (h : Run A) : StrongProblem := realize (limit h)

end Iteration

