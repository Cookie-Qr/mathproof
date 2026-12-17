import StockFinish

namespace Iteration

abbrev StockCarry (S E : StockBook) := BoardCarry S.time S.marks E.time E.marks

theorem StockBook.open_or_locate_carry (S : StockBook) (x : P) :
    ∃ E : StockBook, StockCarry S E ∧ (∃ t, E.board x t) ∧ OnlyNewHeads S.board E.board := by
  classical
  by_cases p : ∃ s, S.board x s
  · exact ⟨S,BoardCarry.refl,p,fun _ _ q z => False.elim (z q)⟩
  · obtain ⟨T,e,book,j⟩ := add_head_stock_with_carry S.valid (fun t h => p ⟨t,h⟩)
    exact ⟨⟨S.entries++[(x.val,(x.val,0))],T,S.marks,book⟩,e,⟨_,j⟩,adding_head_only⟩

theorem complete_stock_input_carry {B : Board} {cut : Nat} {c n x : P} (S : StockBook)
    (L : Layer B S.board cut c n) {s : Slot} (row : S.board x s) (depth : (down s 1).2<c.val) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  classical
  by_cases known : ∃ v, S.board v (down s 1)
  · obtain ⟨v,hv⟩ := known
    exact ⟨S,BoardCarry.refl,L,⟨v,s,row,hv⟩,fun _ _ a b => False.elim (b a)⟩
  · have empty : EmptySlot S.board (down s 1) := fun a p => known ⟨a,p⟩
    obtain ⟨v,T,k,e,book,placed,_,big,_⟩ := fill_stock_above_with_carry (s:=down s 1) 0
      S.valid (by simp [down]) (S.valid.heads x s row) empty
    have vc : c.val<v.val := by
      obtain ⟨t,_,ct⟩ := L.active
      exact big _ _ ct
    refine ⟨⟨S.entries++[(v.val,down s 1)],T,S.marks++[k],book⟩, e,
      singleton_layer_grow L book.good (Or.inl vc),⟨v,s,e.grow row,placed⟩,singleton_new_shallow depth⟩

theorem stock_cover_requested_carry {B : Board} {cut : Nat} {c n x : P}
    (S : StockBook) (L : Layer B S.board cut c n) (small : x.val≤c.val) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  obtain ⟨P,ex,⟨s,hx⟩,only⟩ := S.open_or_locate_carry x
  have LP := preserve_layer_for_new_heads L P.valid.good ex.grow only
  have cLarge : 1<c.val := by
    obtain ⟨r,_,R⟩ := LP.active
    have h := P.valid.depth c (down r 1) R (by simp [down])
    change 100*(r.2+1+1)<c.val at h
    omega
  have hs : (down s 1).2<c.val := by
    change s.2+1<c.val
    by_cases e : s.2=0
    · omega
    · have h := P.valid.depth x s hx (by omega)
      omega
  obtain ⟨E,qe,LE,v,small2⟩ := complete_stock_input_carry P LP hx hs
  have small1 : AllNewShallow S.board P.board c := by
    intro v t h hn
    rw [only v t h hn]
    exact c.property
  exact ⟨E,ex.trans qe,LE,v,all_new_shallow_comp small1 small2⟩

theorem stock_leave_pending_carry {B : Board} {cut : Nat} {c n : P}
    (S : StockBook) (L : Layer B S.board cut c n) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val<v.val ∧ Label E.board v := by
  obtain ⟨M,cap⟩ := bounded_list S.entries
  let x : P := ⟨M+1,Nat.succ_pos _⟩
  have noneX : ∀ s, ¬ S.board x s := by
    intro s h
    have a : M+1≤M := cap x s h
    omega
  obtain ⟨T,e,freshStock,headX⟩ := add_head_stock_with_carry S.valid noneX
  let Q : StockBook := ⟨S.entries++[(x.val,(x.val,0))],T,S.marks,freshStock⟩
  have LQ : Layer B Q.board cut c n := singleton_layer_grow L freshStock.good (Or.inr rfl)
  have free : EmptySlot Q.board (x.val,1) := by
    intro v h
    change toBoard (S.entries++[(x.val,(x.val,0))]) v (x.val,1) at h
    rw [toBoard_append] at h
    rcases h with old|newH
    · have hd := S.valid.heads v (x.val,1) old
      change S.board (pos x.val) (x.val,0) at hd
      rw [canon_head] at hd
      exact noneX _ hd
    · simp [toBoard] at newH
  obtain ⟨v,T',k,f,gg,placed,_,big,_⟩ := fill_stock_above_with_carry (s:=(x.val,1)) 0 Q.valid
    (by change 0<(1:Nat); decide) (by simpa only [canon_head] using headX) free
  have larger : c.val<v.val := by
    obtain ⟨s,_,h⟩ := LQ.active
    exact big _ _ h
  have cLarge : 1<c.val := by
    obtain ⟨s,_,h⟩ := L.active
    have pp := S.valid.depth c _ h (by simp [down])
    change 100*(s.2+1+1)<c.val at pp
    omega
  refine ⟨⟨Q.entries++[(v.val,(x.val,1))],T',Q.marks++[k],gg⟩,
    e.trans f,singleton_layer_grow LQ gg.good (Or.inl larger),
    all_new_shallow_comp (singleton_new_shallow c.property) (singleton_new_shallow cLarge),
    v,larger,?_⟩
  exact ⟨(x.val,0),placed⟩

theorem stock_finish_round_carry {B : Board} {cut : Nat} {c n x : P}
    (S : StockBook) (L : Layer B S.board cut c n) :
    ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (x.val≤cut → ∃ v, Link E.board x v) ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val+1≤v.val ∧ Label E.board v := by
  classical
  have go (Q : StockBook) (sq : StockCarry S Q) (LQ : Layer B Q.board cut c n)
      (low : AllNewShallow S.board Q.board c)
      (covered : x.val≤cut → ∃ v, Link Q.board x v) :
      ∃ E : StockBook, StockCarry S E ∧ Layer B E.board cut c n ∧
      (x.val≤cut → ∃ v, Link E.board x v) ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val+1≤v.val ∧ Label E.board v := by
    obtain ⟨E,qe,L',newLow,v,big,lab⟩ := stock_leave_pending_carry Q LQ
    refine ⟨E,sq.trans qe,L',?_,all_new_shallow_comp low newLow,v,by omega,lab⟩
    intro hx
    obtain ⟨w,hw⟩ := covered hx
    exact ⟨w,liftLink qe.grow hw⟩
  by_cases h : x.val≤cut
  · obtain ⟨Q,ext,LQ,covered,low⟩ := stock_cover_requested_carry S L (h.trans L.increasing)
    exact go Q ext LQ low (fun _ => covered)
  · exact go S BoardCarry.refl L (fun _ _ j k => False.elim (k j)) (fun p => False.elim (h p))

end Iteration

#print axioms Iteration.stock_finish_round_carry

