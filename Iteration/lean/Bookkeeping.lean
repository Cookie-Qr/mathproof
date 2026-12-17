import RoundLogic
import LivePayment

namespace Iteration

def enterPaid (D : Rel2) (a b : P) (g : Nat) : Rel2 :=
  fun x y => D x y ∨ SameChainPair a b x y ∨
    (g≠1 ∧ SameChainPair (add a b) (mul a b) x y)

theorem enter_paid_sym {D : Rel2} {a b : P} {g : Nat} (sym : SymmetricPairs D) :
    SymmetricPairs (enterPaid D a b g) := by
  rintro x y (d|same|⟨join,childSame⟩)
  · exact Or.inl (sym _ _ d)
  · exact Or.inr (Or.inl same.flip)
  · exact Or.inr (Or.inr ⟨join,childSame.flip⟩)

theorem ready_ancestor_or_self {D : Rel2} {a b x y : P}
    (closed : ChainClosed D) (ready : ReadyFor D a b) (anc : Reaches x y a b) :
    D x y ∨ SameChainPair a b x y := by
  rcases anc.last with equal|⟨u,v,r,h⟩
  · exact Or.inr equal.symm
  · exact Or.inl (closed _ _ _ _ (ready _ _ h) r)

theorem enter_paid_closed {D : Rel2} {a b : P} {g : Nat}
    (closed : ChainClosed D) (ready : ReadyFor D a b)
    (forkless : g≠1 → NonFork (add a b) (mul a b)) :
    ChainClosed (enterPaid D a b g) := by
  rintro x y u v (old|same|⟨join,childSame⟩) anc
  · exact Or.inl (closed _ _ _ _ old anc)
  · have r := anc.trans (Reaches.by_pair same.symm)
    exact (ready_ancestor_or_self closed ready r).imp_right Or.inl
  · rcases anc.through_parent childSame (forkless join) with same|r
    · exact Or.inr (Or.inr ⟨join,childSame.trans same.symm⟩)
    · exact (ready_ancestor_or_self closed ready r).imp_right Or.inl

def unpaidAfter (D W : Rel2) : Rel2 := fun a b => W a b ∧ ¬ D a b

theorem unpaid_after_sym {D W : Rel2} (d : SymmetricPairs D) (w : SymmetricPairs W) :
    SymmetricPairs (unpaidAfter D W) := by
  intro a b h
  exact ⟨w _ _ h.1,fun p => h.2 (d _ _ p)⟩

theorem chainPair_mem {a b x y : P} {D : Rel2} (sym : SymmetricPairs D)
    (q : SameChainPair a b x y) (p : D x y) : D a b := by
  rcases q with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact p
  · exact sym _ _ p

theorem chain_pair_child_eq {a b x y : P} (h : SameChainPair a b x y) :
    add a b=add x y ∧ mul a b=mul x y := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩
  · exact ⟨add_input_comm _ _,Subtype.eq (Nat.mul_comm _ _)⟩

theorem paid_wait_has_paid_child {Old : P → Prop} {D W : Rel2} {a b : P} {g : Nat}
    (H : History Old D W) (symW : SymmetricPairs W)
    (joined : W a b ↔ g≠1) :
    ∀ x y, W x y → enterPaid D a b g x y → child (enterPaid D a b g) x y := by
  intro x y w p
  rcases p with d|same|⟨j,childSame⟩
  · exact False.elim (H.pending x y w d)
  · have h := joined.mp (chainPair_mem symW same w)
    have e := chain_pair_child_eq same
    exact Or.inr (Or.inr ⟨h,Or.inl e⟩)
  · have wx := chainPair_mem symW childSame w
    exact False.elim (H.separated a b (joined.mpr j) wx)

theorem interim_paid_history {Old : P → Prop} {D W : Rel2} {a b : P} {g : Nat}
    (H : History Old D W) (closed : ChainClosed D) (ready : ReadyFor D a b)
    (forkless : g≠1 → NonFork (add a b) (mul a b))
    (symW : SymmetricPairs W) (joined : W a b ↔ g≠1) :
    History Old (enterPaid D a b g) (unpaidAfter (enterPaid D a b g) W) := by
  have cl := enter_paid_closed closed ready forkless (g:=g)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact fun a b ha hb => Or.inl (H.pairs a b ha hb)
  · intro x y p
    have q := H.prod x y p
    exact ⟨Or.inl q.1,Or.inl q.2⟩
  · intro x y s
    rcases H.rev x y s with d|w
    · exact Or.inl (Or.inl d)
    · by_cases f : enterPaid D a b g x y
      · exact Or.inl (paid_wait_has_paid_child H symW joined x y w f)
      · exact Or.inr ⟨w,f⟩
  · exact fun x y h => cl _ _ _ _ h (.next .here)
  · exact fun _ _ p => p.2
  · exact fun x y p u => H.separated x y p.1 u.1

theorem payment_record_real {S E : StockBook} {D : Rel2} {a b : P} {g floor : Nat}
    (Pmt : PaymentRecord S E a b g floor) (old : ∀ x y, D x y → Done S.board x y) :
    ∀ x y, enterPaid D a b g x y → Done E.board x y := by
  intro x y h
  rcases h with d|same|⟨ng,same⟩
  · exact liftDone Pmt.grow (old _ _ d)
  · have p := Pmt.paid
    rcases same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact p
    · exact flipDone p
  · have p := Pmt.joined ng
    rcases same with ⟨hx,hy⟩|⟨hx,hy⟩
    · rwa [hx,hy] at p
    · have q := flipDone p
      rwa [hx,hy] at q

theorem payment_terminal_real {S E : StockBook} {D : Rel2} {a b : P} {g floor : Nat}
    (Pmt : PaymentRecord S E a b g floor)
    (old : ∀ x y, D x y → ¬ child D x y →
      ∃ U, TerminalRecord S.time S.marks (add x y) (mul x y) U) :
    ∀ x y, enterPaid D a b g x y → ¬ child (enterPaid D a b g) x y →
      ∃ U, TerminalRecord E.time E.marks (add x y) (mul x y) U := by
  intro x y h childOpen
  rcases h with d|same|⟨ng,same⟩
  · obtain ⟨U,t⟩ := old _ _ d (fun c => childOpen (Or.inl c))
    exact ⟨U,Pmt.carryTerminal _ _ _ t⟩
  · have e := chain_pair_child_eq same
    by_cases ng : g=1
    · rw [←e.1,←e.2]
      exact Pmt.terminalSingle ng
    · exact False.elim (childOpen (Or.inr (Or.inr ⟨ng,Or.inl e⟩)))
  · have e := chain_pair_child_eq same
    rw [←e.1,←e.2]
    exact Pmt.terminalJoined ng

end Iteration

#print axioms Iteration.interim_paid_history
#print axioms Iteration.payment_record_real
#print axioms Iteration.payment_terminal_real

