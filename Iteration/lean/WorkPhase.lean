import Bookkeeping
import TicketReadiness

namespace Iteration

theorem payment_prescribed_old {Old : P → Prop} {D W : Rel2} {a b x y : P} {g : Nat}
    (H : History Old D W) (symD : SymmetricPairs D) (symW : SymmetricPairs W)
    (join : W a b ↔ g≠1) (old : Prescribed D W x y) :
    Prescribed (enterPaid D a b g) (unpaidAfter (enterPaid D a b g) W) x y := by
  classical
  cases old with
  | numerator h => exact .numerator (Or.inl h)
  | output h i j p => exact .output h i j (Or.inl p)
  | reverse h i j p =>
    by_cases n : enterPaid D a b g h i
    · have c := paid_wait_has_paid_child H symW join h i p n
      have c' := enter_paid_sym (a:=a) (b:=b) (g:=g) symD _ _ c
      exact .numerator (show enterPaid D a b g x y from j.2 ▸ j.1 ▸ c')
    · exact .reverse h i j ⟨p,n⟩

theorem batch_role_is_prescribed {D W : Rel2} {a b x y : P} {g : Nat}
    (role : BatchRole a b g x y) :
    Prescribed (enterPaid D a b g) (unpaidAfter (enterPaid D a b g) W) x y := by
  rcases role with same|out|⟨join,childOut⟩
  · exact .numerator (Or.inr (Or.inl same))
  · exact .output a b out (Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩)))
  · exact .output (add a b) (mul a b) childOut (Or.inr (Or.inr ⟨join,Or.inl ⟨rfl,rfl⟩⟩))

structure WorkPhase (base : RoundState) (c n : P) (plan : Finset (P × P)) (W₀ : Rel2) where
  stock : StockBook
  layer : Layer (toBoard base.entries) stock.board base.cut c n
  planClosed : ChainClosed (fun a b => (a,b) ∈ plan)
  paid : Rel2
  waiting : Rel2
  history : History (Before (toBoard base.entries) base.cut) paid waiting
  paidClosed : ChainClosed paid
  paidSym : SymmetricPairs paid
  waitSym : SymmetricPairs waiting
  waitsExact : ∀ a b, waiting a b ↔ W₀ a b ∧ ¬ paid a b
  keep : ∀ a b, base.paid a b → paid a b
  within : ∀ a b, paid a b → base.paid a b ∨ (a,b) ∈ plan
  waitTag : ∀ a b, waiting a b → stock.time.ordinary (add a b)
  waitTime : WaitSeen (Seen (Before (toBoard base.entries) base.cut) n) waiting
  waitReal : ∀ a b, waiting a b → reverse_wait_value stock.board a b
  paidReal : ∀ a b, paid a b → Done stock.board a b
  terminal : ∀ a b, paid a b → ¬ child paid a b →
    ∃ U, TerminalRecord stock.time stock.marks (add a b) (mul a b) U
  reserved : ProtectedReservations stock.board c.val paid waiting

def WorkPhase.ticketBook {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (P : WorkPhase base c n plan W₀) : TicketBook :=
  ⟨P.stock.entries,P.stock.time,P.stock.marks,P.paid,P.waiting,P.stock.valid.good,
    P.stock.valid.values,P.stock.valid.geometricIsolation,P.stock.valid.ordinaryLabel,
    P.stock.valid.stampOrigin,fun a b h => P.keep a b (base.originalPaid a b h),
    P.waitTag,P.waitReal,P.terminal⟩

noncomputable def WorkPhase.pay {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (P : WorkPhase base c n plan W₀) {a b : Iteration.P} {g : Nat} {E : StockBook}
    (Pmt : PaymentRecord P.stock E a b g c.val) (task : (a,b) ∈ plan) (ready : ReadyFor P.paid a b)
    (join : P.waiting a b ↔ g≠1) (partner : g≠1 → (add a b,mul a b) ∈ plan) :
    WorkPhase base c n plan W₀ := by
  let D' := enterPaid P.paid a b g
  let W' := unpaidAfter D' P.waiting
  have grows : ∀ x y, P.paid x y → D' x y := fun _ _ h => Or.inl h
  have nf : g≠1 → NonFork (add a b) (mul a b) := by
    intro ng bad
    have big := P.stock.valid.ordinaryMin _ (P.waitTag a b (join.mpr ng))
    rcases bad with ⟨eq,_⟩|⟨eq,_⟩ <;> omega
  have L' : Layer (toBoard base.entries) E.board base.cut c n := by
    apply layer_grow P.layer E.valid.good Pmt.grow
    intro v hv no
    obtain ⟨s,hs⟩ := hv
    obtain ⟨r,_,oc⟩ := P.layer.active
    exact Pmt.newValueBig v _ hs (fun old => no ⟨s,old⟩) c _ oc
  have sym : SymmetricPairs D' := enter_paid_sym P.paidSym
  refine ⟨E,L',P.planClosed,D',W',interim_paid_history P.history P.paidClosed ready nf P.waitSym join,
    enter_paid_closed P.paidClosed ready nf,sym,unpaid_after_sym sym P.waitSym,?_,
    (fun x y h => grows x y (P.keep x y h)),?_,?_,?_,?_,
    payment_record_real Pmt P.paidReal,payment_terminal_real Pmt P.terminal,?_⟩
  · intro x y
    constructor
    · exact fun h => ⟨(P.waitsExact _ _).mp h.1 |>.1,h.2⟩
    · rintro ⟨h,notPaid⟩
      exact ⟨(P.waitsExact _ _).mpr ⟨h,fun old => notPaid (grows _ _ old)⟩,notPaid⟩
  · intro x y h
    rcases h with old|pair|⟨ng,childPair⟩
    · exact P.within _ _ old
    · exact Or.inr (P.planClosed x y a b task (Reaches.by_pair pair.symm))
    · exact Or.inr (P.planClosed x y _ _ (partner ng) (Reaches.by_pair childPair.symm))
  · exact fun x y h => Pmt.ordinaryGrow _ (P.waitTag x y h.1)
  · exact fun x y h => P.waitTime x y h.1
  · intro x y h
    obtain ⟨Y,read,big⟩ := P.waitReal x y h.1
    exact ⟨Y,liftJump Pmt.grow read,big⟩
  · refine grow_protected_reservations Pmt.grow (Nat.le_refl _) P.reserved
      (fun x y h => payment_prescribed_old P.history P.paidSym P.waitSym join h) ?_
    intro v s haveV notOld deep
    obtain ⟨x,y,addr,role⟩ := Pmt.writesClaimed v s haveV notOld deep
    exact ⟨x,y,addr,batch_role_is_prescribed role⟩

theorem before_seed_extend_waits {Old : P → Prop} {D W New : Rel2}
    (H : History Old D W) (newOpen : ∀ a b, New a b → ¬ D a b)
    (separated : ∀ a b, unionWait W New a b → ¬ child (unionWait W New) a b) :
    History Old D (unionWait W New) := by
  refine ⟨H.pairs,H.prod,?_,H.back,?_,separated⟩
  · exact fun a b old => (H.rev a b old).imp_right Or.inl
  · rintro a b (w|w)
    · exact H.pending a b w
    · exact newOpen a b w

noncomputable def WorkPhase.start {base : RoundState} {c n : P} {plan : Finset (P × P)}
    (closed : ChainClosed (fun a b => (a,b) ∈ plan)) (New : Rel2) (S : StockBook)
    (L : Layer (toBoard base.entries) S.board base.cut c n)
    (symNew : SymmetricPairs New) (newUnpaid : ∀ a b, New a b → ¬ base.paid a b)
    (newSum : ∀ a b, New a b → add a b=n)
    (tag : ∀ a b, unionWait base.waiting New a b → S.time.ordinary (add a b))
    (real : ∀ a b, unionWait base.waiting New a b → reverse_wait_value S.board a b)
    (record : ∀ a b, base.paid a b → ¬ child base.paid a b →
      ∃ U, TerminalRecord S.time S.marks (add a b) (mul a b) U)
    (reserved : ProtectedReservations S.board c.val base.paid (unionWait base.waiting New)) :
    WorkPhase base c n plan (unionWait base.waiting New) := by
  have his := base.roundFacts.history
  have sep : ∀ a b, unionWait base.waiting New a b → ¬ child (unionWait base.waiting New) a b :=
    fun a b h w =>
      ordinary_wait_gap S.valid.ordinaryLabel S.valid.geometricIsolation a b (tag _ _ h) (tag _ _ w)
  have hist := before_seed_extend_waits his newUnpaid sep
  refine ⟨S,L,closed,base.paid,unionWait base.waiting New,hist,history_chain_closed his base.paidSym,
    base.paidSym,?_,?_,(fun _ _ h => h),(fun _ _ h => Or.inl h),tag,?_,real,
    (fun _ _ h => liftDone L.ext (base.roundFacts.paidReal _ _ h)),record,reserved⟩
  · intro a b h
    exact h.imp (base.waitSym _ _) (symNew _ _)
  · exact fun a b => ⟨fun h => ⟨h,hist.pending _ _ h⟩,And.left⟩
  · rintro a b (h|h)
    · exact Or.inl (base.roundFacts.waitSeen _ _ h)
    · exact Or.inr (newSum _ _ h)

-- The concrete local payment record is all the finite plan executor needs.
-- The callback must establish a genuine syntactic payment and show that
-- any joined successor was included in the same plan.
theorem WorkPhase.run {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (P : WorkPhase base c n plan W₀)
    (one : ∀ (Q : WorkPhase base c n plan W₀) a b, (a,b) ∈ plan →
      ¬ Q.paid a b → ReadyFor Q.paid a b →
      ∃ (E : StockBook) (g : Nat), PaymentRecord Q.stock E a b g c.val ∧
        (Q.waiting a b ↔ g≠1) ∧ (g≠1 → (add a b,mul a b) ∈ plan)) :
    ∃ Q : WorkPhase base c n plan W₀, Ext P.stock.board Q.stock.board ∧
      ∀ a b, (a,b) ∈ plan → Q.paid a b := by
  let grow : WorkPhase base c n plan W₀ → WorkPhase base c n plan W₀ → Prop :=
    fun P Q => Ext P.stock.board Q.stock.board
  have growRefl : ∀ P, grow P P := fun _ _ _ h => h
  have growTrans : ∀ P Q R, grow P Q → grow Q R → grow P R :=
    fun _ _ _ e f _ _ h => f (e h)
  have step : ∀ (Q : WorkPhase base c n plan W₀) a b, (a,b) ∈ plan → ¬ Q.paid a b →
      ReadyFor Q.paid a b → ∃ Q', grow Q Q' ∧
        (∀ x y, Q.paid x y → Q'.paid x y) ∧ Q'.paid a b := by
    intro Q a b h o ready
    obtain ⟨E,g,record,join,partner⟩ := one Q a b h o ready
    exact ⟨Q.pay record h ready join partner,record.grow,
      (fun _ _ h => Or.inl h),Or.inr (Or.inl (Or.inl ⟨rfl,rfl⟩))⟩
  obtain ⟨Q,e,_,all⟩ := settle_ready_plan plan P.planClosed WorkPhase.paid grow growRefl growTrans step P
  exact ⟨Q,e,all⟩

theorem WorkPhase.paid_at_end {base : RoundState} {c n : P} {plan : Finset (P × P)} {W₀ : Rel2}
    (P : WorkPhase base c n plan W₀) (all : ∀ a b, (a,b) ∈ plan → P.paid a b) :
    P.paid = recordDone base.paid plan := by
  funext a b
  exact propext ⟨P.within a b,fun h => h.elim (P.keep a b) (all a b)⟩


end Iteration

#print axioms Iteration.WorkPhase.pay
#print axioms Iteration.WorkPhase.start
#print axioms Iteration.WorkPhase.run

