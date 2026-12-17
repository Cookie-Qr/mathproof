import StockWorkspace
import TerminalHistory

namespace Iteration

def BatchRole (a b : P) (g : Nat) (x y : P) : Prop :=
  SameChainPair a b x y ∨ OrientedParent a b x y ∨
    (g≠1 ∧ OrientedParent (add a b) (mul a b) x y)

structure PaymentRecord (S E : StockBook) (a b : P) (g floor : Nat) : Prop where
  grow : Ext S.board E.board
  paid : Done E.board a b
  joined : g≠1 → Done E.board (add a b) (mul a b)
  terminalSingle : g=1 → ∃ U, TerminalRecord E.time E.marks (add a b) (mul a b) U
  terminalJoined : g≠1 → ∃ U, TerminalRecord E.time E.marks
    (add (add a b) (mul a b)) (mul (add a b) (mul a b)) U
  newValueBig : ∀ v s, E.board v s → ¬ S.board v s → ∀ x t, S.board x t → x.val<v.val
  ordinaryGrow : ∀ x, S.time.ordinary x → E.time.ordinary x
  writesClaimed : ∀ v s, E.board v s → ¬ S.board v s → floor≤s.2 →
    ∃ x y, ProtectedAddress E.board x y s ∧ BatchRole a b g x y
  carryTerminal : ∀ x y U, TerminalRecord S.time S.marks x y U → TerminalRecord E.time E.marks x y U

theorem clock_step_append {l W : List Entry} {M M' : Nat} {T : TimeLedger l}
    {K I : List Stamp} (stock : BoardStock l T K) (batch : BatchChanges l W M K I)
    (capNew : capBoard (l++W) M') :
    let T' := T.makeNext M M' batch.block.cap capNew stock.heads batch.good batch.fresh
      (fun x h => (cap_neighborhood_scale M).trans_lt (batch.block.value x h)) batch.low batch.allDepth
    ClockStep T T' := by
  exact ⟨fun _ _ h => markAge_old batch.fresh h,fun _ _ h => markAge_new h,fun _ h => if_pos h⟩

theorem protected_operands {B : Board} {a b : P} {s : Slot} (h : ProtectedAddress B a b s) :
    ∃ r t, B a r ∧ B b t := by
  obtain ⟨r,t,_,hr,ht,_,_,_⟩ := h
  exact ⟨r,t,hr,ht⟩

theorem paid_stock_record {S : StockBook} {a b : P} {g y d u floor : Nat} {sZ sX sW : Slot}
    (ticket : Ticket b.val a.val g y d u sX.2 sW.2 S.marks)
    (whereTo : TicketSlots S.board a b g sX sW sZ)
    (numerator : NumeratorReady S.board a b d u)
    (continuation : ContinuationReady S.board a b g y) :
    ∃ E : StockBook, PaymentRecord S E a b g floor := by
  obtain ⟨M,cap⟩ := bounded_list S.entries
  let N := (M+2)^4 + (100*M)^20 + 100*(sZ.2+sX.2+sW.2+10) + 4*(M+8) + 100
  have mN : M≤N := (cap_neighborhood_scale _).trans (by unfold N; omega)
  have capN : ∀ x s, S.board x s → x.val≤N := fun x s h => (cap _ _ h).trans mN
  obtain ⟨writes,Z,X,W,shape,res,ext,good,settled,joined⟩ :=
    choose_and_pay_ticket (N:=N) S.valid.good S.valid.separated capN ticket whereTo numerator continuation
  change writes = batchWrites g Z X W sZ sX sW at shape
  subst writes
  have atDepth : WriteDepthsFit (batchWrites g Z X W sZ sX sW) N :=
    writeDepthsFit_batch ⟨protected_depth_pos whereTo.forX,by unfold N; omega⟩
      ⟨protected_depth_pos whereTo.forW,by unfold N; omega⟩
      (fun h => ⟨protected_depth_pos (whereTo.forZ h),by unfold N; omega⟩)
  obtain ⟨I,update⟩ := batch_changes_of_result S.valid cap res whereTo good
    (by unfold N; omega) (by unfold N; omega) (by unfold N; omega) (by unfold N; omega) atDepth
  let L := S.entries++batchWrites g Z X W sZ sX sW
  obtain ⟨M',cap'⟩ := bounded_list L
  let T' := S.time.makeNext M M' update.block.cap cap' S.valid.heads update.good update.fresh
    (fun x h => (cap_neighborhood_scale M).trans_lt (update.block.value x h)) update.low update.allDepth
  let E : StockBook := ⟨L,T', S.marks++I,stock_append S.valid update cap'⟩
  have C : ClockStep S.time T' := clock_step_append S.valid update cap'
  have newBound : ∀ k ∈ I, k.bound=M := fun k mem => by
    obtain ⟨_,_,_,_,hb,_,_⟩ := update.origins k mem
    exact hb
  refine ⟨E,⟨ext,settled,joined,?_,?_,?_,(fun _ h => Or.inl h),?_,?_⟩⟩
  · intro ng
    let v : P := ⟨X,Nat.zero_lt_of_lt res.xOK.1⟩
    have atCell : toBoard (batchWrites g Z X W sZ sX sW) v sX := by
      simp [toBoard,batchWrites,ng,v]
    have j : Jump E.board (add a b) (mul a b) v := by
      change Jump (toBoard L) _ _ _
      rw [toBoard_append]
      exact write_jump whereTo.forX atCell
    obtain ⟨r,t,hr,ht⟩ := protected_operands whereTo.forX
    refine ⟨v,C.fresh_terminal cap newBound hr ht atCell j ?_⟩
    intro k mem
    simpa only [v,ng,if_true] using res.write_terminal_free k mem
  · intro ng
    let v : P := ⟨Z,Nat.zero_lt_of_lt res.zOK.1⟩
    have atCell : toBoard (batchWrites g Z X W sZ sX sW) v sZ := by
      simp [toBoard,batchWrites,ng,v]
    have j : Jump E.board (add (add a b) (mul a b)) (mul (add a b) (mul a b)) v := by
      change Jump (toBoard L) _ _ _
      rw [toBoard_append]
      exact write_jump (whereTo.forZ ng) atCell
    obtain ⟨r,t,hr,ht⟩ := protected_operands (whereTo.forZ ng)
    refine ⟨v,C.fresh_terminal cap newBound hr ht atCell j ?_⟩
    intro k mem
    simpa only [v,ng,if_false] using res.write_terminal_free k mem
  · intro v s written missing x t old
    change toBoard L v s at written
    rw [toBoard_append] at written
    rcases written with already|fresh
    · exact False.elim (missing already)
    · exact (capN _ _ old).trans_lt (res.write_value fresh).1
  · intro v s haveV notOld _
    change toBoard L v s at haveV
    rw [toBoard_append] at haveV
    rcases haveV with old|newV
    · exact False.elim (notOld old)
    · change (v.val,s) ∈ batchWrites g Z X W sZ sX sW at newV
      rcases mem_batchWrites newV with eq|eq|⟨ng,eq⟩
      · have e : s=sX := congrArg Prod.snd eq
        rw [e]
        exact ⟨_,_,lift_protected_address ext whereTo.forX,Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
      · have e : s=sW := congrArg Prod.snd eq
        rw [e]
        exact ⟨_,_,lift_protected_address ext whereTo.forW,Or.inl (Or.inl ⟨rfl,rfl⟩)⟩
      · have e : s=sZ := congrArg Prod.snd eq
        rw [e]
        exact ⟨_,_,lift_protected_address ext (whereTo.forZ ng),Or.inr (Or.inr ⟨ng,rfl,rfl⟩)⟩
  · exact fun _ _ _ h => C.keep_terminal cap newBound h

theorem PaymentRecord.reverse {S E : StockBook} {a b : P} {g floor : Nat}
    (h : PaymentRecord S E a b g floor) : PaymentRecord S E b a g floor := by
  have s := add_input_comm b a
  have p : mul b a=mul a b := Subtype.eq (Nat.mul_comm _ _)
  refine ⟨h.grow,flipDone h.paid,?_,?_,?_,h.newValueBig,h.ordinaryGrow,?_,h.carryTerminal⟩
  · intro ng
    rw [s,p]
    exact h.joined ng
  · intro ng
    rw [s,p]
    exact h.terminalSingle ng
  · intro ng
    rw [s,p]
    exact h.terminalJoined ng
  · intro v t ht fresh low
    obtain ⟨x,y,addr,role⟩ := h.writesClaimed v t ht fresh low
    refine ⟨x,y,addr,?_⟩
    unfold BatchRole at role ⊢
    rw [s,p]
    rcases role with same|out|both
    · exact Or.inl (SameChainPair.trans (Or.inr ⟨rfl,rfl⟩) same)
    · exact Or.inr (Or.inl ⟨s.trans out.1,p.trans out.2⟩)
    · exact Or.inr (Or.inr both)


end Iteration

#print axioms Iteration.paid_stock_record

