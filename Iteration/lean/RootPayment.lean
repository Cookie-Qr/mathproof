import ReadyPayment
import StockCarry
import WaitSweep

namespace Iteration

structure RootPrefix (S E : StockBook) (a b U c : P) : Prop where
  carry : StockCarry S E
  reads : Jump E.board b a U
  big : ∀ v s, E.board v s → ¬ S.board v s → ∀ x t, S.board x t → x.val<v.val
  auxiliary : ∀ v s, E.board v s → ¬ S.board v s →
    s.2<c.val ∨ ProtectedAddress S.board b a s

theorem make_root_prefix {base : RoundState} {c n a b u : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    {s : Slot} (row : Q.stock.board b s) (depth : s.2<c.val)
    (link : Link Q.stock.board a u) (small : u.val<c.val → 10*s.2<c.val) :
    ∃ E U, RootPrefix Q.stock E a b U c := by
  classical
  obtain ⟨t,ht,hu⟩ := link
  let target := down s u.val
  by_cases occupied : ∃ U, Q.stock.board U target
  · obtain ⟨U,hU⟩ := occupied
    exact ⟨Q.stock,U,⟨BoardCarry.refl,⟨s,t,u,row,ht,hu,hU⟩,
      (fun _ _ h no _ _ _ => False.elim (no h)),(fun _ _ h no => False.elim (no h))⟩⟩
  · have empty : EmptySlot Q.stock.board target := fun v h => occupied ⟨v,h⟩
    have positive : 0<target.2 := Nat.add_pos_right _ u.property
    obtain ⟨U,T,k,carry,stock,actual,_,large,_⟩ := fill_stock_above_with_carry (s:=target) 0
      Q.stock.valid positive (Q.stock.valid.heads b s row) empty
    let E : StockBook := ⟨Q.stock.entries++[(U.val,target)],T,Q.stock.marks++[k],stock⟩
    refine ⟨E,U,⟨carry,⟨s,t,u,carry.grow row,carry.grow ht,carry.grow hu,actual⟩,?_,?_⟩⟩
    · intro v w vh nv x r bx
      change toBoard (Q.stock.entries++[(U.val,target)]) v w at vh
      rw [toBoard_append] at vh
      rcases vh with old|added
      · exact False.elim (nv old)
      · rw [(singleton_member added).1]
        exact large _ _ bx
    · intro v w vh nv
      change toBoard (Q.stock.entries++[(U.val,target)]) v w at vh
      rw [toBoard_append] at vh
      rcases vh with old|added
      · exact False.elim (nv old)
      · rw [(singleton_member added).2]
        by_cases early : u.val<c.val
        · obtain ⟨r,_,rc⟩ := Q.layer.active
          exact Or.inl (early_numerator_slot Q.stock.valid.separated
            ⟨t,ht,hu⟩ ⟨r,rc⟩ early (small early))
        · have le : c.val≤u.val := by omega
          exact Or.inr ⟨s,t,u,row,ht,hu,by omega,rfl⟩

theorem RootPrefix.empty_other {S E : StockBook} {a b U c x y : P} {s : Slot}
    (pre : RootPrefix S E a b U c) (addr : ProtectedAddress S.board x y s)
    (later : c.val≤s.2) (disjoint : ¬ (x=b ∧ y=a)) (empty : EmptySlot S.board s) :
    EmptySlot E.board s := by
  intro v hv
  rcases pre.auxiliary v s hv (empty v) with early|claimed
  · omega
  · exact disjoint (protected_address_inj S.valid.good S.valid.separated addr claimed)

theorem RootPrefix.compose_payment {S E F : StockBook} {a b U c : P} {g : Nat}
    (pre : RootPrefix S E a b U c) (paid : PaymentRecord E F a b g c.val) :
    PaymentRecord S F a b g c.val := by
  classical
  refine ⟨(fun _ _ h => paid.grow (pre.carry.grow h)),paid.paid,paid.joined,paid.terminalSingle,
    paid.terminalJoined,?_,?_,?_,?_⟩
  · intro v s h no x t hOld
    by_cases ready : E.board v s
    · exact pre.big v s ready no x t hOld
    · exact paid.newValueBig v s h ready x t (pre.carry.grow hOld)
  · exact fun x h => paid.ordinaryGrow x (pre.carry.ordinary x h)
  · intro v s h no depth
    by_cases filled : E.board v s
    · rcases pre.auxiliary v s filled no with early|addr
      · omega
      · exact ⟨b,a,lift_protected_address paid.grow (lift_protected_address pre.carry.grow addr),
          Or.inl (Or.inr ⟨rfl,rfl⟩)⟩
    · exact paid.writesClaimed v s h filled depth
  · exact fun a b U h => paid.carryTerminal a b U (pre.carry.terminal a b U h)

def RootPrefix.ticketBook {base : RoundState} {c n a b U : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀} {E : StockBook}
    (pre : RootPrefix Q.stock E a b U c) : TicketBook :=
  ⟨E.entries,E.time,E.marks,Q.paid,Q.waiting,E.valid.good,E.valid.values,
    E.valid.geometricIsolation,E.valid.ordinaryLabel,E.valid.stampOrigin,Q.ticketBook.originalPaid,
    (fun x y h => pre.carry.ordinary _ (Q.waitTag x y h)),
    (fun x y h => reverse_wait_lift pre.carry.grow (Q.waitReal x y h)),
    (fun x y h w => by
      obtain ⟨V,r⟩ := Q.terminal x y h w
      exact ⟨V,pre.carry.terminal _ _ _ r⟩)⟩

theorem deferred_lift_prefix {base : RoundState} {c n a b U : P} {g y : Nat}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀} {E : StockBook}
    (pre : RootPrefix Q.stock E a b U c) (d : DeferredData Q.ticketBook a b g y) :
    DeferredData pre.ticketBook a b g y := by
  refine ⟨?_,d.2.1,?_⟩
  · cases d.1 with
    | single => exact .single
    | joined Y read eq => exact .joined Y (liftJump pre.carry.grow read) eq
  · intro ng
    obtain ⟨s,hs⟩ := d.2.2 ng
    exact ⟨s,pre.carry.grow hs⟩

theorem WorkPhase.output_floor {base : RoundState} {c n a b : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀} {s : Slot}
    (openP : ¬ Q.paid a b) (prodInput : Q.input (mul a b))
    (address : ProtectedAddress Q.stock.board (add a b) (mul a b) s) : c.val≤s.2 := by
  obtain ⟨t,v,hp,link,dt⟩ := prodInput
  have lower := input_block_ge base.roundFacts.frontier Q.layer link (fresh_output Q.history a b openP).1
  exact lower.trans (protected_exponent_link Q.stock.valid.good address link)

theorem WorkPhase.pay_root_with_fill {base : RoundState} {c n a b u v : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a b) (diff : a≠b)
    (noParent : ∀ x y, ¬ OrientedParent x y a b) (noParent' : ∀ x y, ¬ OrientedParent x y b a)
    (first : Link Q.stock.board a u) (second : Link Q.stock.board b v) (largest : u.val≤v.val)
    (current : Q.inputsAt a b)
    (more : Q.waiting a b → Q.inputsAt (add a b) (mul a b))
    (shallow : ∀ r, Q.stock.board b r → u.val<c.val → 10*r.2<c.val) :
    ∃ E g, PaymentRecord Q.stock E a b g c.val ∧ (Q.waiting a b ↔ g≠1) := by
  obtain ⟨s,_,row,_,sd⟩ := current.1
  obtain ⟨addrW,emptyW⟩ := Q.empty_root_main openP noParent noParent' row sd first second largest
  obtain ⟨g,y,d,eq⟩ := Q.ticketBook.defer_data (a:=a) (b:=b)
  obtain ⟨sx,sz,slots⟩ := Q.prepare_slots openP current (fun h => more (eq.mpr h)) addrW emptyW
  obtain ⟨r,_,rowB,_,rd⟩ := current.2.1
  obtain ⟨P,U,pre⟩ := make_root_prefix rowB rd first (shallow _ rowB)
  let T := pre.ticketBook
  have ww : c.val≤(down s v.val).2 :=
    (largest_input_current_or_later base.roundFacts.frontier Q.layer Q.history openP first second largest).trans
      (Nat.le_add_left _ _)
  have wz : g≠1 → c.val≤sz.2 := fun ng =>
    Q.output_floor (fun h => openP (Q.history.back a b h)) (more (eq.mpr ng)).2.2.2 (slots.forZ ng)
  have wx : c.val≤sx.2 := Q.output_floor openP current.2.2.2 slots.forX
  have noX : ¬ (add a b=b ∧ mul a b=a) := by
    intro h
    have e : a.val+b.val=b.val := congrArg Subtype.val h.1
    have := a.property
    omega
  have noZ : ¬ (add (add a b) (mul a b)=b ∧ mul (add a b) (mul a b)=a) := by
    intro h
    have e := congrArg Subtype.val h.1
    change a.val+b.val+a.val*b.val=b.val at e
    have := a.property
    omega
  have slots' : TicketSlots P.board a b g sx (down s v.val) sz :=
    ⟨lift_protected_address pre.carry.grow slots.forX,lift_protected_address pre.carry.grow slots.forW,
      (fun ng => lift_protected_address pre.carry.grow (slots.forZ ng)),
      pre.empty_other slots.forX wx noX slots.emptyX,
      pre.empty_other slots.forW ww (fun t => diff t.1) slots.emptyW,
      (fun ng => pre.empty_other (slots.forZ ng) (wz ng) noZ (slots.emptyZ ng))⟩
  have d' := deferred_lift_prefix pre d
  obtain ⟨⟨k,eu⟩,_⟩ := P.valid.values U (jump_is_label pre.reads)
  have t := T.root_ticket diff d' pre.reads eu (liftLink pre.carry.grow first)
    (liftLink pre.carry.grow second) largest slots'.forX slots'.forW
  obtain ⟨E,paid⟩ := paid_stock_record t slots' (.forward U pre.reads eu) d'.1
  exact ⟨E,g,pre.compose_payment paid,eq⟩

theorem WorkPhase.pay_ready {base : RoundState} {c n a b : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a b) (ready : ReadyFor Q.paid a b)
    (current : Q.inputsAt a b) (more : Q.waiting a b → Q.inputsAt (add a b) (mul a b))
    (deepA : ∀ s, Q.stock.board a s → 10*s.2<c.val)
    (deepB : ∀ s, Q.stock.board b s → 10*s.2<c.val) :
    ∃ E g, PaymentRecord Q.stock E a b g c.val ∧ (Q.waiting a b ↔ g≠1) := by
  classical
  let s := add a b
  let p := mul a b
  have symS : s=add b a := add_input_comm _ _
  have symP : p=mul b a := Subtype.eq (Nat.mul_comm _ _)
  have flipOpen : ¬ Q.paid b a := fun h => openP (Q.paidSym _ _ h)
  have flipMore : Q.waiting b a → Q.inputsAt (add b a) (mul b a) := by
    intro h
    rw [←symS,←symP]
    exact more (Q.waitSym _ _ h)
  have returnFlip : (∃ E g, PaymentRecord Q.stock E b a g c.val ∧ (Q.waiting b a ↔ g≠1)) →
      ∃ E g, PaymentRecord Q.stock E a b g c.val ∧ (Q.waiting a b ↔ g≠1) := by
    rintro ⟨E,g,pm,eq⟩
    exact ⟨E,g,pm.reverse,⟨(fun w => eq.mp (Q.waitSym _ _ w)),fun w => Q.waitSym _ _ (eq.mpr w)⟩⟩
  by_cases diag : a=b
  · subst b
    exact Q.pay_diagonal openP current more
  by_cases par : ∃ x y, OrientedParent x y b a
  · obtain ⟨x,y,p⟩ := par
    exact Q.pay_from_parent openP diag p (ready _ _ (Or.inr p)) current more
  by_cases par' : ∃ x y, OrientedParent x y a b
  · obtain ⟨x,y,p⟩ := par'
    exact returnFlip (Q.pay_from_parent flipOpen (Ne.symm diag) p
      (ready _ _ (Or.inl p)) (WorkPhase.inputsAt_flip current) flipMore)
  have no : ∀ x y, ¬ OrientedParent x y b a := fun x y p => par ⟨x,y,p⟩
  have no' : ∀ x y, ¬ OrientedParent x y a b := fun x y p => par' ⟨x,y,p⟩
  obtain ⟨_,u,_,La,_⟩ := current.1
  obtain ⟨_,v,_,Lb,_⟩ := current.2.1
  rcases le_total u.val v.val with ab|ba
  · exact Q.pay_root_with_fill openP diag no' no La Lb ab current more (fun s h _ => deepB s h)
  · exact returnFlip (Q.pay_root_with_fill flipOpen (Ne.symm diag) no no' Lb La ba
      (WorkPhase.inputsAt_flip current) flipMore (fun s h _ => deepA s h))


end Iteration

#print axioms Iteration.make_root_prefix
#print axioms Iteration.RootPrefix.compose_payment
#print axioms Iteration.WorkPhase.pay_root_with_fill
#print axioms Iteration.WorkPhase.pay_ready

