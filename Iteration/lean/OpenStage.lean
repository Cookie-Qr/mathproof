import StockCarry
import WaitSweep

namespace Iteration

theorem prepare_stock_block_carry (S : StockBook) (cut : Nat)
    (pending : ∃ c : P, cut≤c.val ∧ Label S.board c) :
    ∃ (E : StockBook) (c n : P), StockCarry S E ∧ Layer S.board E.board cut c n ∧
      AllNewShallow S.board E.board c := by
  classical
  obtain ⟨c,hc,⟨s,hs⟩,least⟩ := least_label pending
  by_cases known : ∃ n, S.board n s
  · obtain ⟨n,hn⟩ := known
    exact ⟨S,c,n,BoardCarry.refl,⟨S.valid.good,(fun _ _ h => h),hc,⟨s,hn,hs⟩,
      fun v lab lt => ⟨lab,least v lab lt⟩⟩,fun _ _ h no => False.elim (no h)⟩
  · have empty : EmptySlot S.board s := fun x hx => known ⟨x,hx⟩
    have deep : 0<s.2 := by
      by_contra! lt
      have e : s=(s.1,0) := Prod.ext rfl (by omega)
      have here : S.board (pos s.1) (s.1,0) := S.valid.heads c (down s 1) hs
      rw [←e] at here
      exact empty _ here
    obtain ⟨n,T,k,carry,gg,placed,_,big,_⟩ :=
      fill_stock_above_with_carry 0 S.valid deep (S.valid.heads c (down s 1) hs) empty
    let E : StockBook := ⟨S.entries++[(n.val,s)],T,S.marks++[k],gg⟩
    have h := S.valid.depth c (down s 1) hs (by simp [down])
    change 100*(s.2+1+1)<c.val at h
    refine ⟨E,c,n,carry,⟨gg.good,carry.grow,hc,⟨s,placed,carry.grow hs⟩,?_⟩,
      singleton_new_shallow (by omega)⟩
    intro v lv lt
    rcases label_is_new_value lv with old|eq
    · exact ⟨old,least v old lt⟩
    · subst v
      exact False.elim ((Nat.not_lt_of_ge (big c _ hs).le) lt)

theorem StockBook.locate_finite_carry (S : StockBook) (A : List P) :
    ∃ E : StockBook, StockCarry S E ∧ OnlyNewHeads S.board E.board ∧
      ∀ x ∈ A, ∃ t, E.board x t := by
  classical
  induction A generalizing S with
  | nil => exact ⟨S,BoardCarry.refl,(fun _ _ q z => False.elim (z q)),by simp⟩
  | cons x xs ih =>
    obtain ⟨Q,sq,⟨s,hs⟩,only⟩ := S.open_or_locate_carry x
    obtain ⟨E,qe,newH,loc⟩ := ih Q
    refine ⟨E,sq.trans qe,only_new_heads_trans only newH,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨s,qe.grow hs⟩
    · exact loc v hv

theorem link_prepared_inputs_carry {B : Board} {cut : Nat} {c n : P} (S : StockBook)
    (L : Layer B S.board cut c n) (A : List P)
    (ready : ∀ x ∈ A, ∃ s, S.board x s ∧ (down s 1).2<c.val) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (∀ x ∈ A, ∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  classical
  induction A generalizing S with
  | nil => exact ⟨S,BoardCarry.refl,L,by simp,fun _ _ h no => False.elim (no h)⟩
  | cons x xs ih =>
    obtain ⟨s,hs,ds⟩ := ready x List.mem_cons_self
    obtain ⟨Q,sq,layer,⟨v,link⟩,sh⟩ := complete_stock_input_carry S L hs ds
    have rdy : ∀ a ∈ xs, ∃ t, Q.board a t ∧ (down t 1).2<c.val := by
      intro a ha
      obtain ⟨t,atT,small⟩ := ready a (List.mem_cons_of_mem _ ha)
      exact ⟨t,sq.grow atT,small⟩
    obtain ⟨E,qe,final,linked,qsh⟩ := ih Q layer rdy
    refine ⟨E,sq.trans qe,final,?_,all_new_shallow_comp sh qsh⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨v,liftLink qe.grow link⟩
    · exact linked a ha

end Iteration

#print axioms Iteration.prepare_stock_block_carry
#print axioms Iteration.link_prepared_inputs_carry

