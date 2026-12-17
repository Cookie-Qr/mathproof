import FrontierPrep
import RoundPlan

namespace Iteration

def OnlyNewHeads (B E : Board) : Prop :=
  ∀ x s, E x s → ¬ B x s → s=(x.val,0)

theorem only_new_heads_trans {B E F : Board} (h : OnlyNewHeads B E)
    (h' : OnlyNewHeads E F) : OnlyNewHeads B F := by
  classical
  intro x s hf notOld
  by_cases he : E x s
  · exact h x s he notOld
  · exact h' x s hf he

theorem only_new_heads_label {B E : Board} (ext : Ext B E) (h : OnlyNewHeads B E) :
    ∀ x, Label E x ↔ Label B x := by
  classical
  intro x
  constructor
  · rintro ⟨s,hs⟩
    by_cases old : B x (down s 1)
    · exact ⟨s,old⟩
    · have eq := h x (down s 1) hs old
      have sd : s.2+1=0 := congrArg Prod.snd eq
      omega
  · rintro ⟨s,hs⟩
    exact ⟨s,ext hs⟩

theorem adding_head_only {l : List Entry} {x : P} :
    OnlyNewHeads (toBoard l) (toBoard (l++[(x.val,(x.val,0))])) := by
  intro y s hs no
  rw [toBoard_append] at hs
  rcases hs with h|h
  · exact False.elim (no h)
  · have e : (y.val,s)=(x.val,(x.val,0)) := by simpa [toBoard] using h
    have ye : y.val=x.val := congrArg Prod.fst e
    rw [ye]
    exact congrArg Prod.snd e

theorem headed_extend {B E : Board} (ext : Ext B E) (old : Headed B) (fresh : OnlyNewHeads B E) :
    Headed E := by
  classical
  intro x s h
  by_cases oldX : B x s
  · exact ext (old _ _ oldX)
  · have e := fresh _ _ h oldX
    subst s
    rw [canon_head]
    exact h

theorem only_new_heads_shallow {B E : Board} (old : ShallowLabels B) (fresh : OnlyNewHeads B E) :
    ShallowLabels E := by
  classical
  intro x s h pos
  by_cases hs : B x s
  · exact old _ _ hs pos
  · have ds : s.2=0 := congrArg Prod.snd (fresh _ _ h hs)
    omega

theorem locate_all_heads {l : List Entry} (good : Good (toBoard l))
    (headed : Headed (toBoard l)) (needed : List P) :
    ∃ E : List Entry, Ext (toBoard l) (toBoard E) ∧ Good (toBoard E) ∧ Headed (toBoard E) ∧
      OnlyNewHeads (toBoard l) (toBoard E) ∧ ∀ x ∈ needed, ∃ s, toBoard E x s := by
  classical
  induction needed generalizing l with
  | nil => exact ⟨l,(fun _ _ h => h),good,headed,(fun _ _ x h => False.elim (h x)),by simp⟩
  | cons a as ih =>
    have run {l' : List Entry} (ext : Ext (toBoard l) (toBoard l')) (g : Good (toBoard l'))
        (hi : Headed (toBoard l')) (fresh : OnlyNewHeads (toBoard l) (toBoard l'))
        (known : ∃ s, toBoard l' a s) :
        ∃ E : List Entry, Ext (toBoard l) (toBoard E) ∧ Good (toBoard E) ∧ Headed (toBoard E) ∧
          OnlyNewHeads (toBoard l) (toBoard E) ∧ ∀ x ∈ a::as, ∃ s, toBoard E x s := by
      obtain ⟨E,e,g',h',f',tail⟩ := ih g hi
      refine ⟨E,(fun _ _ h => e (ext h)),g',h',only_new_heads_trans fresh f',?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · obtain ⟨s,hs⟩ := known
        exact ⟨s,e hs⟩
      · exact tail x ht
    by_cases known : ∃ s, toBoard l a s
    · exact run (fun _ _ h => h) good headed (fun _ _ x h => False.elim (h x)) known
    · have missing : ∀ s, ¬ toBoard l a s := fun s hs => known ⟨s,hs⟩
      obtain ⟨ext,g,newH⟩ := add_head good headed missing
      exact run ext g (headed_extend ext headed adding_head_only) adding_head_only ⟨_,newH⟩

theorem locate_round_heads {B : Board} {l : List Entry} {cut : Nat} {c n : P}
    (L : Layer B (toBoard l) cut c n) (headed : Headed (toBoard l)) (needed : List P) :
    ∃ E : List Entry, Layer B (toBoard E) cut c n ∧ Ext (toBoard l) (toBoard E) ∧
      Headed (toBoard E) ∧ OnlyNewHeads (toBoard l) (toBoard E) ∧
      ∀ x ∈ needed, ∃ s, toBoard E x s := by
  obtain ⟨E,ext,g,h,f,loc⟩ := locate_all_heads L.good headed needed
  have EE := layer_grow L g ext (fun v lab no => False.elim (no ((only_new_heads_label ext f v).mp lab)))
  exact ⟨E,EE,ext,h,f,loc⟩

def inputsFor (p : P × P) : List P :=
  let s := add p.1 p.2
  let q := mul p.1 p.2
  [p.1,p.2,s,q,add s q,mul s q]

noncomputable def allPlanInputs (plan : Finset (P × P)) : List P :=
  plan.toList.flatMap inputsFor

theorem plan_input_mem {plan : Finset (P × P)} {a b x : P}
    (h : (a,b) ∈ plan) (hx : x ∈ inputsFor (a,b)) :
    x ∈ allPlanInputs plan := by
  apply List.mem_flatMap.mpr
  exact ⟨(a,b),Finset.mem_toList.mpr h,hx⟩

end Iteration

#print axioms Iteration.locate_round_heads
#print axioms Iteration.plan_input_mem

