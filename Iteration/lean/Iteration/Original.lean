import Std

namespace Iteration

abbrev P := {x : Nat // 0 < x}
def add (a b : P) : P := ⟨a.val + b.val, Nat.add_pos_left a.property _⟩
def mul (a b : P) : P := ⟨a.val * b.val, Nat.mul_pos a.property b.property⟩
def q (p : Nat) := 2^p - 1

def iter (f : P → P) (x : P) : Nat → P
  | 0 => x
  | k+1 => f (iter f x k)

def F (f : P → P) (a b : P) := iter f a (f b).val

-- Exact cross multiplication. In particular this is not truncated division.
def Solves (f : P → P) : Prop :=
  ∀ a b : P, (F f a b).val + (F f b a).val =
    q (a.val*b.val) * (F f (add a b) (mul a b)).val
def Problem : Prop := ∃ f : P → P, Solves f
def StrongProblem : Prop := ∃ f : P → P, Solves f ∧ ∀ x y, f x = f y → x = y

theorem denominator_positive (f : P → P) (a b : P) :
    0 < (F f (add a b) (mul a b)).val := (F f (add a b) (mul a b)).property

theorem forget (h : StrongProblem) : Problem := by
  obtain ⟨f, hf, _⟩ := h
  exact ⟨f,hf⟩

theorem iter_add (f : P → P) (x : P) (i j : Nat) :
    iter f (iter f x i) j = iter f x (i+j) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg f ih

theorem commute (f : P → P) (a b c : P) :
    F f (F f a b) c = F f (F f a c) b := by
  unfold F
  rw [iter_add, iter_add, Nat.add_comm]

-- A globally one-to-one bivariate table cannot possibly be iterated.
theorem no_global_table_injection (f : P → P)
    (h : ∀ a b c d, F f a b = F f c d → b = d) : False := by
  have h12 := h _ _ _ _ (commute f ⟨1, by decide⟩ ⟨1, by decide⟩ ⟨2, by decide⟩)
  have hval := congrArg Subtype.val h12
  contradiction

end Iteration

