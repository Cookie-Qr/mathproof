import TicketWrite

namespace Iteration

theorem choose_singleton_label (K : List Stamp) (N : Nat) :
    ∃ v, LabelsOK N v ∧ ∀ k ∈ K, ¬ k.r ∣ v := by
  let L : List Form := [(2,0)]
  have pos : ∀ f ∈ L, 0 < f.1 := by
    intro f hf
    have he : f = (2,0) := by simpa [L] using hf
    subst f
    decide
  obtain ⟨R,uniq,co,safe⟩ := rules_for K L (by simp [L])
  obtain ⟨t,_,modt,avoid,result⟩ :=
    select_batch R uniq L pos N 16 1 (by decide) co
  obtain ⟨large, mark⟩ := result (2,0) (by simp [L])
  have low : Low (2*t) := by
    refine ⟨dvd_mul_right _ _,?_⟩
    have odds := modt.of_dvd (by decide : 2 ∣ 16)
    change t % 2 = 1 % 2 at odds
    rintro ⟨v,hv⟩
    omega
  refine ⟨2*t,⟨by simpa using large,by simpa using mark,low⟩,?_⟩
  intro k hk
  exact no_div_line (Nat.zero_add _).symm
    (safe t avoid k hk (2,0) (by simp [L]) (.inl (k.small (by decide) (by decide))))

def Headed (B : Board) : Prop :=
  ∀ x s, B x s → B (pos s.1) (s.1,0)

theorem singleton_fill {l : List Entry} {N : Nat} {s : Slot} (good : Good (toBoard l))
    (bound : ∀ x t, toBoard l x t → x.val ≤ N)
    (empty : EmptySlot (toBoard l) s) (K : List Stamp) :
    ∃ v : P, LabelsOK N v.val ∧ (∀ k ∈ K, ¬ k.r ∣ v.val) ∧
      Ext (toBoard l) (toBoard (l++[(v.val,s)])) ∧
      Good (toBoard (l++[(v.val,s)])) ∧ toBoard (l++[(v.val,s)]) v s := by
  obtain ⟨v,h,free⟩ := choose_singleton_label K N
  let p : P := ⟨v,Nat.zero_lt_of_lt h.1⟩
  let W : List Entry := [(v,s)]
  obtain ⟨e,g⟩ := apply_fresh_writes (writes:=W) good
    (by simp [W]) (by simp [W]) bound
    (by
      rintro j hj
      have he : j = (v,s) := by simpa [W] using hj
      subst j
      exact h.1)
    (by
      rintro j hj
      have he : j = (v,s) := by simpa [W] using hj
      subst j
      exact empty)
  refine ⟨p,h,free,e,g,?_⟩
  rw [toBoard_append]
  exact Or.inr List.mem_cons_self

theorem least_label {B : Board} {cut : Nat} (pending : ∃ c : P, cut ≤ c.val ∧ Label B c) :
    ∃ c : P, cut ≤ c.val ∧ Label B c ∧ ∀ v : P, Label B v → v.val < c.val → v.val < cut := by
  classical
  let Q (k : Nat) := ∃ c : P, c.val = k ∧ cut ≤ c.val ∧ Label B c
  have existsQ : ∃ k, Q k := by
    obtain ⟨c,hc,lab⟩ := pending
    exact ⟨c.val,c,rfl,hc,lab⟩
  obtain ⟨c,hc,ck,lc⟩ := Nat.find_spec existsQ
  refine ⟨c,ck,lc,?_⟩
  intro v lv close
  by_contra! bad
  have cg := Nat.find_min' existsQ (show Q v.val from ⟨v,rfl,bad,lv⟩)
  omega

theorem label_is_new_value {l : List Entry} {new : P} {s : Slot} {v : P}
    (h : Label (toBoard (l++[(new.val,s)])) v) :
    Label (toBoard l) v ∨ v = new := by
  obtain ⟨t,ht⟩ := h
  rw [toBoard_append] at ht
  rcases ht with old|newH
  · exact Or.inl ⟨t,old⟩
  · have key : (v.val,down t 1) = (new.val,s) := by simpa [toBoard] using newH
    exact Or.inr (Subtype.eq (congrArg Prod.fst key))

-- Preparation of a layer is separate from paying its finite plan:
-- make the least pending label's predecessor exist and use only a fresh
-- label larger than every old value if the predecessor slot is empty.
theorem prepare_layer {l : List Entry} {cut N : Nat} (good : Good (toBoard l))
    (heads : Headed (toBoard l))
    (bound : ∀ x s, toBoard l x s → x.val ≤ N)
    (pending : ∃ c : P, cut ≤ c.val ∧ Label (toBoard l) c) (K : List Stamp) :
    ∃ c n : P, ∃ E : List Entry,
      Layer (toBoard l) (toBoard E) cut c n ∧
      (E=l ∨ ∃ s : Slot, 0<s.2 ∧ E=l++[(n.val,s)] ∧ LabelsOK N n.val ∧
        ∀ k ∈ K, ¬ k.r ∣ n.val) := by
  classical
  obtain ⟨c,hc,⟨s,hs⟩,least⟩ := least_label pending
  have cN := bound c (down s 1) hs
  by_cases h : ∃ n : P, toBoard l n s
  · obtain ⟨n,h⟩ := h
    exact ⟨c,n,l,⟨good,(fun _ _ j => j),hc,⟨s,h,hs⟩,
      fun v lab hv => ⟨lab,least v lab hv⟩⟩,Or.inl rfl⟩
  · have empty : EmptySlot (toBoard l) s := fun x wx => h ⟨x,wx⟩
    have positive : 0 < s.2 := by
      by_contra! le
      have eq : s = (s.1,0) := Prod.ext rfl (by omega)
      have hd : toBoard l (pos s.1) (s.1,0) := heads c (down s 1) hs
      rw [← eq] at hd
      exact empty _ hd
    obtain ⟨n,nOK,nfree,e,g,ns⟩ := singleton_fill good bound empty K
    refine ⟨c,n,l++[(n.val,s)],⟨g,e,hc,⟨s,ns,e hs⟩,?_⟩,
      Or.inr ⟨s,positive,rfl,nOK,nfree⟩⟩
    intro v vLab low
    rcases label_is_new_value vLab with old|eq
    · exact ⟨old,least v old low⟩
    · have large := nOK.1
      subst v
      omega

theorem before_after_layer {B E : Board} {cut : Nat} {c n : P}
    (F : Frontier B cut) (L : Layer B E cut c n) (x : P) :
    Before E (c.val+1) x ↔ Seen (Before B cut) n x := by
  constructor
  · rintro ⟨v,link,lt⟩
    by_cases eq : v.val=c.val
    · have vEq : v=c := Subtype.eq eq
      subst v
      exact Or.inr (predecessor_unique L.good link L.active)
    · exact Or.inl ⟨v,freeze F L x v link (by omega)⟩
  · rintro (⟨v,link,lt⟩|rfl)
    · exact ⟨v,liftLink L.ext link,by have := L.increasing; omega⟩
    · exact ⟨c,L.active,Nat.lt_succ_self _⟩

theorem layer_grow {B E F : Board} {cut : Nat} {c n : P}
    (layer : Layer B E cut c n) (good : Good F) (ext : Ext E F)
    (newLab : ∀ v, Label F v → ¬ Label E v → c.val < v.val) :
    Layer B F cut c n := by
  refine ⟨good,fun _ _ e => ext (layer.ext e),layer.increasing,liftLink ext layer.active,?_⟩
  intro v h lt
  by_cases old : Label E v
  · exact layer.noEarlier v old lt
  · exact False.elim ((Nat.not_lt_of_ge (Nat.le_of_lt lt)) (newLab v h old))

theorem singleton_layer_grow {B : Board} {l : List Entry} {cut : Nat} {c n v : P} {s : Slot}
    (L : Layer B (toBoard l) cut c n)
    (good : Good (toBoard (l++[(v.val,s)]))) (big : c.val < v.val ∨ s.2=0) :
    Layer B (toBoard (l++[(v.val,s)])) cut c n := by
  apply layer_grow L good
  · rw [toBoard_append]
    exact write_ext
  · intro w registered h
    obtain ⟨t,ht⟩ := registered
    rw [toBoard_append] at ht
    rcases ht with old|newH
    · exact False.elim (h ⟨t,old⟩)
    · have key : (w.val,down t 1) = (v.val,s) := by simpa [toBoard] using newH
      have eq := congrArg Prod.fst key
      have ds := congrArg (fun j : Entry => j.2.2) key
      change t.2+1=s.2 at ds
      rcases big with h|h <;> omega

theorem canon_head (x : P) : pos x.val = x := by
  apply Subtype.eq
  exact max_eq_right (by have := x.property; omega)

theorem add_head {l : List Entry} {x : P} (g : Good (toBoard l))
    (headed : Headed (toBoard l)) (notHere : ∀ s, ¬ toBoard l x s) :
    let E := toBoard (l++[(x.val,(x.val,0))])
    Ext (toBoard l) E ∧ Good E ∧ E x (x.val,0) := by
  dsimp only
  rw [toBoard_append]
  refine ⟨write_ext,write_good g (board_good (by simp) (by simp)) ?_ ?_,Or.inr List.mem_cons_self⟩
  · intro v s t old newH
    have eq : (v.val,t) = (x.val,(x.val,0)) := by simpa [toBoard] using newH
    have ve : v=x := Subtype.eq (congrArg Prod.fst eq)
    subst v
    exact notHere s old
  · intro v w s old newH
    have eq : (w.val,s) = (x.val,(x.val,0)) := by simpa [toBoard] using newH
    have se : s = (x.val,0) := congrArg Prod.snd eq
    subst s
    have hx := headed v (x.val,0) old
    rw [canon_head] at hx
    exact notHere _ hx

def AllNewShallow (B E : Board) (c : P) : Prop :=
  ∀ x s, E x s → ¬ B x s → s.2<c.val

theorem all_new_shallow_comp {B E F : Board} {c : P}
    (h : AllNewShallow B E c) (h' : AllNewShallow E F c) : AllNewShallow B F c := by
  classical
  intro x s hf nb
  by_cases he : E x s
  · exact h x s he nb
  · exact h' x s hf he

theorem singleton_new_shallow {l : List Entry} {v c : P} {s : Slot} (low : s.2<c.val) :
    AllNewShallow (toBoard l) (toBoard (l++[(v.val,s)])) c := by
  intro x t h old
  rw [toBoard_append] at h
  rcases h with h|h
  · exact False.elim (old h)
  · have hh : (x.val,t) = (v.val,s) := by simpa [toBoard] using h
    have te : t=s := congrArg Prod.snd hh
    rwa [te]

theorem fill_known_successor {B : Board} {l : List Entry} {cut N : Nat} {c n x : P} {s : Slot}
    (L : Layer B (toBoard l) cut c n) (atS : toBoard l x s)
    (low : (down s 1).2 < c.val)
    (bound : ∀ v t, toBoard l v t → v.val ≤ N) (K : List Stamp) :
    ∃ E : List Entry, (∃ v, Link (toBoard E) x v) ∧
      Layer B (toBoard E) cut c n ∧ AllNewShallow (toBoard l) (toBoard E) c := by
  classical
  by_cases h : ∃ v : P, toBoard l v (down s 1)
  · obtain ⟨v,hv⟩ := h
    exact ⟨l,⟨v,s,atS,hv⟩,L,fun _ _ ht old => False.elim (old ht)⟩
  · have empty : EmptySlot (toBoard l) (down s 1) := fun v hv => h ⟨v,hv⟩
    obtain ⟨v,vlarge,_,e,gg,placed⟩ := singleton_fill L.good bound empty K
    have cN : c.val ≤ N := by
      obtain ⟨u,_,uc⟩ := L.active
      exact bound _ _ uc
    exact ⟨l++[(v.val,down s 1)],⟨v,s,e atS,placed⟩,
      singleton_layer_grow L gg (Or.inl (lt_of_le_of_lt cN vlarge.1)),
      singleton_new_shallow low⟩

def ShallowLabels (B : Board) : Prop :=
  ∀ x s, B x s → 0<s.2 → 100*(s.2+1) < x.val

theorem cover_one_small_input {B : Board} {l : List Entry} {cut N : Nat} {c n x : P}
    (L : Layer B (toBoard l) cut c n) (headed : Headed (toBoard l))
    (shallow : ShallowLabels (toBoard l))
    (small : x.val ≤ c.val) (bound : ∀ v t, toBoard l v t → v.val ≤ N) (K : List Stamp) :
    ∃ E : List Entry, (∃ v, Link (toBoard E) x v) ∧
      Layer B (toBoard E) cut c n ∧ AllNewShallow (toBoard l) (toBoard E) c := by
  classical
  have cBig : 1 < c.val := by
    obtain ⟨t,_,h⟩ := L.active
    have hh := shallow c _ h (by simp [down])
    change 100*(t.2+1+1) < c.val at hh
    omega
  by_cases there : ∃ t, toBoard l x t
  · obtain ⟨t,atT⟩ := there
    apply fill_known_successor L atT _ bound K
    by_cases z : t.2=0
    · simpa [down,z] using cBig
    · have xx := shallow x t atT (by omega)
      change t.2+1<c.val
      omega
  · have miss : ∀ t, ¬ toBoard l x t := fun t ht => there ⟨t,ht⟩
    let l' := l++[(x.val,(x.val,0))]
    obtain ⟨_,gg,here⟩ := add_head L.good headed miss
    have L' : Layer B (toBoard l') cut c n := singleton_layer_grow L gg (Or.inr rfl)
    have xN : x.val ≤ N := by
      obtain ⟨t,_,h⟩ := L.active
      exact small.trans (bound _ _ h)
    have b' : ∀ v s, toBoard l' v s → v.val ≤ N := by
      intro v s h
      unfold l' at h
      rw [toBoard_append] at h
      rcases h with h|h
      · exact bound _ _ h
      · have he : (v.val,s) = (x.val,(x.val,0)) := by simpa [toBoard] using h
        have ve : v.val=x.val := congrArg Prod.fst he
        rwa [ve]
    obtain ⟨E,j,le,hl⟩ := fill_known_successor L' here (by simpa [down] using cBig) b' K
    exact ⟨E,j,le,all_new_shallow_comp (singleton_new_shallow (by exact c.property)) hl⟩


-- A finite board can always open a wholly new column at the end of
-- the current round, leaving another label to process in the next one.
theorem ensure_new_pending {B : Board} {l : List Entry} {cut N : Nat} {c n : P}
    (L : Layer B (toBoard l) cut c n) (heads : Headed (toBoard l))
    (room : 1<c.val) (bound : ∀ x s, toBoard l x s → x.val≤N) (K : List Stamp) :
    ∃ E : List Entry, Layer B (toBoard E) cut c n ∧ AllNewShallow (toBoard l) (toBoard E) c ∧
      ∃ v, c.val<v.val ∧ Label (toBoard E) v := by
  let x : P := ⟨N+1,Nat.succ_pos _⟩
  have missing : ∀ s, ¬ toBoard l x s := by
    intro s hs
    have bad := bound x s hs
    change N+1≤N at bad
    omega
  let l' := l++[(x.val,(x.val,0))]
  obtain ⟨_,gg,hx⟩ := add_head L.good heads missing
  have L' : Layer B (toBoard l') cut c n := singleton_layer_grow L gg (Or.inr rfl)
  have cN : c.val≤N := by
    obtain ⟨u,_,h⟩ := L.active
    exact bound _ _ h
  have cap' : ∀ y s, toBoard l' y s → y.val≤N+1 := by
    intro y s hs
    unfold l' at hs
    rw [toBoard_append] at hs
    rcases hs with hs|hs
    · have hb := bound _ _ hs
      omega
    · have eq : (y.val,s)=(x.val,(x.val,0)) := by simpa [toBoard] using hs
      have value : y.val=x.val := congrArg Prod.fst eq
      rw [value]
  have empty : EmptySlot (toBoard l') (x.val,1) := by
    intro y hs
    unfold l' at hs
    rw [toBoard_append] at hs
    rcases hs with hs|hs
    · have hd := heads y (x.val,1) hs
      change toBoard l (pos x.val) (x.val,0) at hd
      rw [canon_head] at hd
      exact missing _ hd
    · simp [toBoard] at hs
  obtain ⟨v,large,_,_,good,placed⟩ := singleton_fill L'.good cap' empty K
  have over : c.val<v.val := lt_of_le_of_lt (by omega : c.val≤N+1) large.1
  exact ⟨l'++[(v.val,(x.val,1))],singleton_layer_grow L' good (Or.inl over),
    all_new_shallow_comp (singleton_new_shallow c.property) (singleton_new_shallow room),
    v,over,⟨(x.val,0),placed⟩⟩

end Iteration

#print axioms Iteration.choose_singleton_label
#print axioms Iteration.prepare_layer
#print axioms Iteration.before_after_layer
#print axioms Iteration.singleton_layer_grow
#print axioms Iteration.cover_one_small_input
#print axioms Iteration.ensure_new_pending

