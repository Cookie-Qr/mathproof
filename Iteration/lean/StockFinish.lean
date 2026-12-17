import StockWorkspace

namespace Iteration

theorem preserve_layer_for_new_heads {B E F : Board} {cut : Nat} {c n : P}
    (L : Layer B E cut c n) (g : Good F) (e : Ext E F) (h : OnlyNewHeads E F) :
    Layer B F cut c n := by
  apply layer_grow L g e
  intro v lab missing
  exact False.elim (missing ((only_new_heads_label e h v).mp lab))

theorem stock_cover_requested {B : Board} {cut : Nat} {c n x : P}
    (S : StockBook) (L : Layer B S.board cut c n) (small : x.val≤c.val) :
    ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      (∃ v, Link E.board x v) ∧ AllNewShallow S.board E.board c := by
  obtain ⟨P,ex,⟨s,hx⟩,only⟩ := S.open_or_locate x
  have LP := preserve_layer_for_new_heads L P.valid.good ex only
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
  obtain ⟨E,qe,LE,v,small2⟩ := complete_stock_input P LP hx hs
  have small1 : AllNewShallow S.board P.board c := by
    intro v t h hn
    rw [only v t h hn]
    exact c.property
  exact ⟨E,(fun _ _ h => qe (ex h)),LE,v,all_new_shallow_comp small1 small2⟩

theorem stock_leave_pending {B : Board} {cut : Nat} {c n : P}
    (S : StockBook) (L : Layer B S.board cut c n) :
    ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val<v.val ∧ Label E.board v := by
  obtain ⟨M,cap⟩ := bounded_list S.entries
  let x : P := ⟨M+1,Nat.succ_pos _⟩
  have noneX : ∀ s, ¬ S.board x s := by
    intro s h
    have a : M+1≤M := cap x s h
    omega
  obtain ⟨T,e,freshStock,headX⟩ := add_head_stock S.valid noneX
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
  obtain ⟨v,T',k,f,gg,placed,big,_⟩ := fill_stock Q.valid (s:=(x.val,1))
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
    (fun _ _ h => f (e h)),singleton_layer_grow LQ gg.good (Or.inl larger),
    all_new_shallow_comp (singleton_new_shallow c.property) (singleton_new_shallow cLarge),
    v,larger,?_⟩
  exact ⟨(x.val,0),placed⟩

theorem stock_finish_round {B : Board} {cut : Nat} {c n x : P}
    (S : StockBook) (L : Layer B S.board cut c n) :
    ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      (x.val≤cut → ∃ v, Link E.board x v) ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val+1≤v.val ∧ Label E.board v := by
  classical
  have go (Q : StockBook) (sq : Ext S.board Q.board) (LQ : Layer B Q.board cut c n)
      (low : AllNewShallow S.board Q.board c)
      (covered : x.val≤cut → ∃ v, Link Q.board x v) :
      ∃ E : StockBook, Ext S.board E.board ∧ Layer B E.board cut c n ∧
      (x.val≤cut → ∃ v, Link E.board x v) ∧
      AllNewShallow S.board E.board c ∧ ∃ v : P, c.val+1≤v.val ∧ Label E.board v := by
    obtain ⟨E,qe,L',newLow,v,big,lab⟩ := stock_leave_pending Q LQ
    refine ⟨E,(fun _ _ h => qe (sq h)),L',?_,all_new_shallow_comp low newLow,v,by omega,lab⟩
    intro hx
    obtain ⟨w,hw⟩ := covered hx
    exact ⟨w,liftLink qe hw⟩
  by_cases h : x.val≤cut
  · obtain ⟨Q,ext,LQ,covered,low⟩ := stock_cover_requested S L (h.trans L.increasing)
    exact go Q ext LQ low (fun _ => covered)
  · exact go S (fun _ _ j => j) L (fun _ _ j k => False.elim (k j)) (fun p => False.elim (h p))

end Iteration

#print axioms Iteration.stock_finish_round

