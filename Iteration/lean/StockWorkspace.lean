import BoardStock
import HeadPreparation

namespace Iteration

structure StockBook where
  entries : List Entry
  time : TimeLedger entries
  marks : List Stamp
  valid : BoardStock entries time marks

def StockBook.board (S : StockBook) : Board := toBoard S.entries

def state_stock (S : RoundState) (kept : Ext seed (toBoard S.entries)) : StockBook :=
  ⟨S.entries,S.clock,S.stamps,⟨S.good,S.heads,S.depth,S.values,S.separated,
    S.ordinaryLabel,S.kinds,kept,S.seedBirth,S.ordinaryAge,S.ordinaryBig,S.ordinaryMin,
    S.cohortApart,S.cohortPure,S.geometricIsolation,S.divDepth,S.stampOrigin,S.stamped⟩⟩

noncomputable def seedStock : StockBook := state_stock seedState (fun _ _ h => h)

theorem prepare_stock_block (S : StockBook) (cut : Nat)
    (pending : ∃ c, cut≤c.val ∧ Label S.board c) :
    ∃ (E : StockBook) (c n : P), Layer S.board E.board cut c n := by
  classical
  obtain ⟨c,hc,⟨s,hs⟩,least⟩ := least_label pending
  by_cases known : ∃ n, S.board n s
  · obtain ⟨n,hn⟩ := known
    exact ⟨S,c,n,⟨S.valid.good,(fun _ _ h => h),hc,⟨s,hn,hs⟩,
      fun v lab lt => ⟨lab,least v lab lt⟩⟩⟩
  · have empty : EmptySlot S.board s := fun x hx => known ⟨x,hx⟩
    have deep : 0<s.2 := by
      by_contra! lt
      have e : s=(s.1,0) := Prod.ext rfl (by omega)
      have here : S.board (pos s.1) (s.1,0) := S.valid.heads c (down s 1) hs
      rw [←e] at here
      exact empty _ here
    obtain ⟨n,T,k,ext,gg,placed,big,_⟩ := fill_stock S.valid deep (S.valid.heads c (down s 1) hs) empty
    let E : StockBook := ⟨S.entries++[(n.val,s)],T,S.marks++[k],gg⟩
    refine ⟨E,c,n,⟨gg.good,ext,hc,⟨s,placed,ext hs⟩,?_⟩⟩
    intro v lv lt
    rcases label_is_new_value lv with old|eq
    · exact ⟨old,least v old lt⟩
    · subst v
      exact False.elim ((Nat.not_lt_of_ge (big c _ hs).le) lt)

theorem StockBook.open_or_locate (S : StockBook) (x : P) :
    ∃ E : StockBook, Ext S.board E.board ∧ (∃ t, E.board x t) ∧ OnlyNewHeads S.board E.board := by
  classical
  by_cases p : ∃ s, S.board x s
  · exact ⟨S,fun _ _ h => h,p,fun _ _ q z => False.elim (z q)⟩
  · obtain ⟨T,e,book,j⟩ := add_head_stock S.valid (fun t h => p ⟨t,h⟩)
    exact ⟨⟨S.entries++[(x.val,(x.val,0))],T,S.marks,book⟩,e,⟨_,j⟩,adding_head_only⟩

theorem StockBook.locate_finite (S : StockBook) (A : List P) :
    ∃ E : StockBook, Ext S.board E.board ∧ OnlyNewHeads S.board E.board ∧
      ∀ x ∈ A, ∃ t, E.board x t := by
  classical
  induction A generalizing S with
  | nil => exact ⟨S,(fun _ _ h => h),(fun _ _ q z => False.elim (z q)),by simp⟩
  | cons x xs ih =>
    obtain ⟨Q,sq,⟨s,hs⟩,only⟩ := S.open_or_locate x
    obtain ⟨E,qe,newH,loc⟩ := ih Q
    refine ⟨E,(fun _ _ h => qe (sq h)),only_new_heads_trans only newH,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨s,qe hs⟩
    · exact loc v hv

theorem complete_stock_input {B : Board} {cut : Nat} {c n x : P} (S : StockBook)
    (L : Layer B S.board cut c n) {s : Slot} (row : S.board x s) (depth : (down s 1).2<c.val) :
    ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      (∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  classical
  by_cases known : ∃ v, S.board v (down s 1)
  · obtain ⟨v,hv⟩ := known
    exact ⟨S,(fun _ _ h => h),L,⟨v,s,row,hv⟩,fun _ _ a b => False.elim (b a)⟩
  · have empty : EmptySlot S.board (down s 1) := fun a p => known ⟨a,p⟩
    obtain ⟨v,T,k,e,book,placed,big,_⟩ := fill_stock (s:=down s 1) S.valid (by simp [down])
      (S.valid.heads x s row) empty
    have vc : c.val<v.val := by
      obtain ⟨t,_,ct⟩ := L.active
      exact big _ _ ct
    refine ⟨⟨S.entries++[(v.val,down s 1)],T,S.marks++[k],book⟩, e,
      singleton_layer_grow L book.good (Or.inl vc),⟨v,s,e row,placed⟩,singleton_new_shallow depth⟩

theorem link_prepared_inputs {B : Board} {cut : Nat} {c n : P} (S : StockBook)
    (L : Layer B S.board cut c n) (A : List P)
    (ready : ∀ x ∈ A, ∃ s, S.board x s ∧ (down s 1).2<c.val) :
    ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      (∀ x ∈ A, ∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  classical
  induction A generalizing S with
  | nil =>
    exact ⟨S,(fun _ _ h => h),L,by simp,fun _ _ h n => False.elim (n h)⟩
  | cons x xs ih =>
    obtain ⟨s,hs,ds⟩ := ready x List.mem_cons_self
    obtain ⟨Q,sq,layer,⟨v,link⟩,sh⟩ := complete_stock_input S L hs ds
    have rdy : ∀ a ∈ xs, ∃ t, Q.board a t ∧ (down t 1).2<c.val := by
      intro a ha
      obtain ⟨t,atT,small⟩ := ready a (List.mem_cons_of_mem _ ha)
      exact ⟨t,sq atT,small⟩
    obtain ⟨E,qe,final,linked,qsh⟩ := ih Q layer rdy
    refine ⟨E,fun _ _ h => qe (sq h),final,?_,all_new_shallow_comp sh qsh⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨v,liftLink qe link⟩
    · exact linked a ha

end Iteration

#print axioms Iteration.prepare_stock_block
#print axioms Iteration.StockBook.locate_finite
#print axioms Iteration.link_prepared_inputs

