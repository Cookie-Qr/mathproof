import WorkPhase
import SlotReadiness
import AddressFacts

namespace Iteration

def WorkPhase.input {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (Q : WorkPhase base c n plan W₀) (x : P) : Prop :=
  ∃ s v, Q.stock.board x s ∧ Link Q.stock.board x v ∧ s.2<c.val

def WorkPhase.inputsAt {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (Q : WorkPhase base c n plan W₀) (a b : P) : Prop :=
  Q.input a ∧ Q.input b ∧ Q.input (add a b) ∧ Q.input (mul a b)

theorem WorkPhase.empty_output {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    {Q : WorkPhase base c n plan W₀} {a b : P}
    (openP : ¬ Q.paid a b) (sumInput : Q.input (add a b)) (prodInput : Q.input (mul a b)) :
    ∃ sx, ProtectedAddress Q.stock.board (add a b) (mul a b) sx ∧ EmptySlot Q.stock.board sx := by
  obtain ⟨s,_,row,_,sd⟩ := sumInput
  obtain ⟨_,v,_,link,_⟩ := prodInput
  have p56 := Q.keep _ _ (base.originalPaid (pos 5) (pos 6) (by unfold SeedPaid; decide))
  have p44 := Q.keep _ _ (base.originalPaid (pos 4) (pos 4) (by unfold SeedPaid; decide))
  exact ⟨_,output_empty_slot base.roundFacts.frontier Q.layer Q.history Q.paidSym p56 p44
    Q.stock.valid.separated Q.reserved openP row sd link⟩

theorem WorkPhase.prepare_slots {base : RoundState} {c n a b : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    {sw : Slot} {g : Nat}
    (openP : ¬ Q.paid a b) (here : Q.inputsAt a b)
    (joined : g≠1 → Q.inputsAt (add a b) (mul a b))
    (atW : ProtectedAddress Q.stock.board a b sw) (emptyW : EmptySlot Q.stock.board sw) :
    ∃ sx sz, TicketSlots Q.stock.board a b g sx sw sz := by
  obtain ⟨sx,addr,empty⟩ := Q.empty_output openP here.2.2.1 here.2.2.2
  by_cases ng : g=1
  · exact ⟨sx,sx,⟨addr,atW,(fun h => False.elim (h ng)),empty,emptyW,(fun h => False.elim (h ng))⟩⟩
  · have openChild : ¬ child Q.paid a b := fun h => openP (Q.history.back _ _ h)
    have j := joined ng
    obtain ⟨sz,addrZ,emptyZ⟩ := Q.empty_output openChild j.2.2.1 j.2.2.2
    exact ⟨sx,sz,⟨addr,atW,(fun _ => addrZ),empty,emptyW,(fun _ => emptyZ)⟩⟩

theorem WorkPhase.empty_root_main {base : RoundState} {c n a b u v : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    {s : Slot} (openP : ¬ Q.paid a b)
    (noParent : ∀ x y, ¬ OrientedParent x y a b) (noParent' : ∀ x y, ¬ OrientedParent x y b a)
    (row : Q.stock.board a s) (sd : s.2<c.val)
    (first : Link Q.stock.board a u) (second : Link Q.stock.board b v) (largest : u.val≤v.val) :
    ProtectedAddress Q.stock.board a b (down s v.val) ∧ EmptySlot Q.stock.board (down s v.val) := by
  have k := largest_input_current_or_later base.roundFacts.frontier Q.layer Q.history openP first second largest
  have addr := address_from_current_or_later row sd second k
  exact ⟨addr.protected,root_empty_slot Q.stock.valid.good Q.stock.valid.separated Q.reserved
    openP noParent noParent' addr⟩

theorem WorkPhase.pay_diagonal {base : RoundState} {c n a : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a a) (current : Q.inputsAt a a)
    (more : Q.waiting a a → Q.inputsAt (add a a) (mul a a)) :
    ∃ E g, PaymentRecord Q.stock E a a g c.val ∧ (Q.waiting a a ↔ g≠1) := by
  have p44 := Q.keep _ _ (base.originalPaid (pos 4) (pos 4) (by unfold SeedPaid; decide))
  have noParent : ∀ x y, ¬ OrientedParent x y a a := fun _ _ => open_diagonal_no_parent p44 openP
  obtain ⟨s,v,row,link,sd⟩ := current.1
  obtain ⟨addrW,emptyW⟩ := Q.empty_root_main openP noParent noParent row sd link link (Nat.le_refl _)
  obtain ⟨g,y,d,eq⟩ := Q.ticketBook.defer_data (a:=a) (b:=a)
  obtain ⟨sx,sz,slots⟩ := Q.prepare_slots openP current (fun h => more (eq.mpr h)) addrW emptyW
  have t := Q.ticketBook.diagonal_ticket openP d slots.forX slots.forW
  obtain ⟨E,paid⟩ := paid_stock_record t slots (.diagonal rfl) d.1
  exact ⟨E,g,paid,eq⟩

theorem WorkPhase.pay_known_root {base : RoundState} {c n a b U u v : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a b) (diff : a≠b)
    (noParent : ∀ x y, ¬ OrientedParent x y a b) (noParent' : ∀ x y, ¬ OrientedParent x y b a)
    (first : Link Q.stock.board a u) (second : Link Q.stock.board b v) (largest : u.val≤v.val)
    (knownU : Jump Q.stock.board b a U) (current : Q.inputsAt a b)
    (more : Q.waiting a b → Q.inputsAt (add a b) (mul a b)) :
    ∃ E g, PaymentRecord Q.stock E a b g c.val ∧ (Q.waiting a b ↔ g≠1) := by
  obtain ⟨s,_,row,_,sd⟩ := current.1
  obtain ⟨addrW,emptyW⟩ := Q.empty_root_main openP noParent noParent' row sd first second largest
  obtain ⟨⟨k,eu⟩,_⟩ := Q.stock.valid.values U (jump_is_label knownU)
  obtain ⟨g,y,d,eq⟩ := Q.ticketBook.defer_data (a:=a) (b:=b)
  obtain ⟨sx,sz,slots⟩ := Q.prepare_slots openP current (fun h => more (eq.mpr h)) addrW emptyW
  have t := Q.ticketBook.root_ticket diff d knownU eu first second largest slots.forX slots.forW
  obtain ⟨E,paid⟩ := paid_stock_record t slots (.forward U knownU eu) d.1
  exact ⟨E,g,paid,eq⟩

theorem WorkPhase.pay_from_parent {base : RoundState} {c n a b x y : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a b) (diff : a≠b)
    (parent : OrientedParent x y b a) (already : Q.paid x y)
    (current : Q.inputsAt a b)
    (more : Q.waiting a b → Q.inputsAt (add a b) (mul a b)) :
    ∃ E g, PaymentRecord Q.stock E a b g c.val ∧ (Q.waiting a b ↔ g≠1) := by
  have notChild : ¬ child Q.paid x y := by
    intro old
    apply openP
    exact Q.paidSym _ _ (show Q.paid b a from parent.1 ▸ parent.2 ▸ old)
  obtain ⟨r,_,row,_,dr⟩ := current.1
  obtain ⟨_,v,_,link,_⟩ := current.2.1
  have p56 := Q.keep _ _ (base.originalPaid (pos 5) (pos 6) (by unfold SeedPaid; decide))
  have p44 := Q.keep _ _ (base.originalPaid (pos 4) (pos 4) (by unfold SeedPaid; decide))
  have rr : Q.stock.board (mul x y) r := parent.2.symm ▸ row
  have ll : Link Q.stock.board (add x y) v := parent.1.symm ▸ link
  obtain ⟨ar,em⟩ := reverse_empty_slot base.roundFacts.frontier Q.layer Q.history Q.paidSym Q.waitSym
    p56 p44 Q.stock.valid.separated Q.reserved already notChild rr dr ll
  have addr : ProtectedAddress Q.stock.board a b (down r v.val) := parent.1 ▸ parent.2 ▸ ar
  obtain ⟨g,w,d,eq⟩ := Q.ticketBook.defer_data (a:=a) (b:=b)
  obtain ⟨sx,sz,slots⟩ := Q.prepare_slots openP current (fun h => more (eq.mpr h)) addr em
  obtain ⟨k,rdy,t⟩ := Q.ticketBook.incoming_ticket diff d parent already notChild slots.forX slots.forW
  obtain ⟨E,paid⟩ := paid_stock_record t slots rdy d.1
  exact ⟨E,g,paid,eq⟩

theorem WorkPhase.inputsAt_flip {base : RoundState} {c n a b : P} {plan : Finset (P × P)} {W₀ : Rel2}
    {Q : WorkPhase base c n plan W₀} (h : Q.inputsAt a b) : Q.inputsAt b a := by
  have m : mul b a=mul a b := Subtype.eq (Nat.mul_comm _ _)
  rw [inputsAt,add_input_comm b a,m]
  exact ⟨h.2.1,h.1,h.2.2.1,h.2.2.2⟩

theorem WorkPhase.pay_ready_with_companion {base : RoundState} {c n a b : P}
    {plan : Finset (P × P)} {W₀ : Rel2} {Q : WorkPhase base c n plan W₀}
    (openP : ¬ Q.paid a b) (ready : ReadyFor Q.paid a b)
    (current : Q.inputsAt a b)
    (more : Q.waiting a b → Q.inputsAt (add a b) (mul a b))
    (companion : ∀ x y u v, SameChainPair a b x y →
      Link Q.stock.board x u → Link Q.stock.board y v → u.val≤v.val →
        ∃ U, Jump Q.stock.board y x U) :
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
  · obtain ⟨U,read⟩ := companion a b u v (Or.inl ⟨rfl,rfl⟩) La Lb ab
    exact Q.pay_known_root openP diag no' no La Lb ab read current more
  · obtain ⟨U,read⟩ := companion b a v u (Or.inr ⟨rfl,rfl⟩) Lb La ba
    exact returnFlip (Q.pay_known_root flipOpen (Ne.symm diag) no no' Lb La ba read
      (WorkPhase.inputsAt_flip current) flipMore)


end Iteration

#print axioms Iteration.WorkPhase.pay_diagonal
#print axioms Iteration.WorkPhase.pay_known_root
#print axioms Iteration.WorkPhase.pay_from_parent
#print axioms Iteration.WorkPhase.pay_ready_with_companion

