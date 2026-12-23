import ResolveLazyProviders
import Straight

/-! The archives that provide one name. A name's row has an entry for each
archive that defines it, in the order of the archives, with the first
member that does and the first that does so with a strong definition. The
members can arrive in any order. -/
open Aeneas Aeneas.Std Result bald_resolve_lazy_providers
open core.slice.Slice
namespace ProviderRows
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Order := bald_resolve_scan_order.ScanOrder

/-- The input number of a member. It is stored with one added. -/
def number (m : MemberIndex) : Nat := m.inner.val.val - 1

/-- The first input of the archive that contains an input. -/
def archive (o : Order) (i : Nat) : Nat := (o.start.val[i]?.map (·.val)).getD 0

/-- Members of one archive are neighbours. -/
def Grouped (o : Order) : Prop :=
  ∀ i j, i ≤ j → j < o.start.val.length → archive o i ≤ archive o j

theorem number_inj {a b : MemberIndex} (h : number a = number b) : a = b := by
  obtain ⟨⟨x,hx⟩⟩ := a
  obtain ⟨⟨y,hy⟩⟩ := b
  have hx' : x.val ≠ 0 := fun e => hx (by scalar_tac)
  have hy' : y.val ≠ 0 := fun e => hy (by scalar_tac)
  simp only [number] at h
  have : x = y := (UScalar.eq_equiv _ _).mpr (by omega)
  subst this
  rfl

theorem index_exact (m : MemberIndex) : ∃ u, m.index = ok u ∧ u.val = number m := by
  obtain ⟨⟨x,hx⟩⟩ := m
  have pos : 1 ≤ x.val := by
    rcases Nat.eq_zero_or_pos x.val with h | h
    · exact (hx (by scalar_tac)).elim
    · exact h
  obtain ⟨y,sub,wrap,ey⟩ := Straight.minus32 x 1#u32 pos
  refine ⟨UScalar.cast .Usize y,?_,?_⟩
  · unfold MemberIndex.index
    simp only [core.num.nonzero.NonZero.get,bind_ok]
    first | exact Straight.pass sub _ | exact Straight.pass (congrArg ok wrap) _
  · rw [Std.U32.cast_Usize_val_eq]
    simp only [number]
    have : (1#u32).val = 1 := rfl
    omega

theorem start_exact (o : Order) (i : Std.Usize) (h : i.val < o.start.val.length) :
    ∃ u, o.archive_start i = ok u ∧ u.val = archive o i.val := by
  obtain ⟨x,run,eq⟩ := Straight.result (alloc.vec.Vec.index_usize_spec o.start i h)
  refine ⟨UScalar.cast .Usize x,?_,?_⟩
  · unfold bald_resolve_scan_order.ScanOrder.archive_start
    exact Straight.pass run _
  · rw [Std.U32.cast_Usize_val_eq]
    simp [archive,List.getElem?_eq_getElem h,eq]

theorem same_exact (a b : MemberIndex) :
    core.cmp.PartialEq.ne.trait_default MemberIndex.Insts.CoreCmpPartialEqMemberIndex a b =
      ok (decide (number a ≠ number b)) := by
  have eq : MemberIndex.Insts.CoreCmpPartialEqMemberIndex.eq a b = ok (decide (number a = number b)) := by
    have iff : a.inner.val = b.inner.val ↔ number a = number b := by
      refine ⟨fun h => by rw [number,number,h],fun h => by rw [number_inj h]⟩
    change ok (decide (a.inner.val = b.inner.val)) = _
    simp only [iff]
  change core.cmp.PartialEq.ne.default MemberIndex.Insts.CoreCmpPartialEqMemberIndex.eq a b = _
  unfold core.cmp.PartialEq.ne.default
  rw [eq]
  by_cases h : number a = number b <;> simp [h]

/-- Rust inserts anywhere up to the end. -/
theorem insert_at {T} (v : alloc.vec.Vec T) (i : Std.Usize) (x : T) (h : i.val ≤ v.val.length)
    (room : v.val.length < Usize.max) : ∃ w, alloc.vec.Vec.insert v i x = ok w ∧ w.val = v.val.insertIdx i.val x := by
  unfold alloc.vec.Vec.insert
  sorry

/-! ## A row -/

/-- A definition of the name: the member, and whether the definition is strong. -/
abbrev Claim := Nat × Bool

/-- `m` is the first member of archive `a` with such a claim. -/
def First (o : Order) (cs : List Claim) (strong : Bool) (a m : Nat) : Prop :=
  (∃ c ∈ cs, c.1 = m ∧ (strong = true → c.2 = true)) ∧ archive o m = a ∧
    ∀ c ∈ cs, archive o c.1 = a → (strong = true → c.2 = true) → m ≤ c.1

/-- The row of one archive. -/
structure Entry (o : Order) (cs : List Claim) (p : Provider) : Prop where
  first : First o cs false (archive o (number p.member)) (number p.member)
  strong : match p.strong with
    | some m => First o cs true (archive o (number p.member)) (number m)
    | none => ∀ c ∈ cs, c.2 = true → archive o c.1 ≠ archive o (number p.member)

def key (o : Order) (p : Provider) : Nat := archive o (number p.member)

/-- The row lists these claims. -/
structure Lists (o : Order) (l : List Provider) (cs : List Claim) : Prop where
  sorted : (l.map (key o)).Pairwise (· < ·)
  entries : ∀ p ∈ l, Entry o cs p
  all : ∀ c ∈ cs, archive o c.1 ∈ l.map (key o)

theorem none_yet (o : Order) : Lists o [] [] := ⟨by simp,by simp,by simp⟩

/-- Where an archive belongs in a row, and whether it is there. -/
def Slot (o : Order) (l : List Provider) (a : Nat) : core.result.Result Std.Usize Std.Usize → Prop
  | .Ok i => ∃ h : i.val < l.length, key o l[i.val] = a
  | .Err i => i.val ≤ l.length ∧ ∀ j (h : j < l.length), if j < i.val then key o l[j] < a else a < key o l[j]

variable {o : Order} {l : List Provider} {cs : List Claim}

theorem Lists.lt (h : Lists o l cs) {i j : Nat} (hj : j < l.length) (ij : i < j) : key o l[i] < key o l[j] := by
  have := List.pairwise_iff_getElem.mp h.sorted i j (by simp; omega) (by simpa using hj) ij
  simpa using this

/-- Claims of another archive do not change an entry. -/
theorem Entry.keep {p : Provider} (h : Entry o cs p) (c : Claim) (other : archive o c.1 ≠ key o p) :
    Entry o (cs ++ [c]) p := by
  have grow : ∀ b m, First o cs b (key o p) m → First o (cs ++ [c]) b (key o p) m := by
    rintro b m ⟨⟨d,mem,x⟩,at_,least⟩
    refine ⟨⟨d,by simp [mem],x⟩,at_,fun e he ha hb => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact least e he ha hb
    · rw [List.mem_singleton.mp he] at ha; exact (other ha).elim
  refine ⟨grow _ _ h.first,?_⟩
  obtain ⟨pm,ps⟩ := p
  have s := h.strong
  cases ps with
  | some x => exact grow _ _ s
  | none =>
    intro e he hb
    rcases List.mem_append.mp he with he | he
    · exact s e he hb
    · rw [List.mem_singleton.mp he]; exact other

theorem First.join {b a m} (h : First o cs b a m) (c : Claim) (at_ : archive o c.1 = a) :
    First o (cs ++ [c]) b a (if (b = true → c.2 = true) ∧ c.1 < m then c.1 else m) := by
  obtain ⟨⟨d,mem,x⟩,am,least⟩ := h
  split
  · rename_i t
    refine ⟨⟨c,by simp,rfl,t.1⟩,at_,fun e he ha hb => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact Nat.le_trans (Nat.le_of_lt t.2) (least e he ha hb)
    · rw [List.mem_singleton.mp he]
  · rename_i t
    refine ⟨⟨d,by simp [mem],x⟩,am,fun e he ha hb => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact least e he ha hb
    · have := List.mem_singleton.mp he
      subst this
      exact Nat.le_of_not_lt fun lt => t ⟨hb,lt⟩

/-- A new claim for an archive that already has an entry. -/
def joined (p : Provider) (m : MemberIndex) (real : Bool) : Provider :=
  { member := if number m < number p.member then m else p.member
    strong := if real then
        match p.strong with
        | none => some m
        | some old => if number m < number old then some m else some old
      else p.strong }

theorem Entry.join {p : Provider} (h : Entry o cs p) (m : MemberIndex) (real : Bool)
    (same : archive o (number m) = key o p) :
    Entry o (cs ++ [(number m,real)]) (joined p m real) ∧ key o (joined p m real) = key o p := by
  have place : key o (joined p m real) = key o p := by
    unfold key joined
    split
    · exact same
    · rfl
  refine ⟨⟨?_,?_⟩,place⟩
  · change First o _ false (key o (joined p m real)) _
    rw [place]
    convert h.first.join (number m,real) same using 1
    · rfl
    · by_cases t : number m < number p.member <;> simp [joined,t]
  · have s : match p.strong with
        | some x => First o cs true (key o p) (number x)
        | none => ∀ c ∈ cs, c.2 = true → archive o c.1 ≠ key o p := h.strong
    have goal_ : match (joined p m real).strong with
        | some x => First o (cs ++ [(number m,real)]) true (key o p) (number x)
        | none => ∀ c ∈ cs ++ [(number m,real)], c.2 = true → archive o c.1 ≠ key o p := by
      cases real <;> cases e : p.strong <;> simp only [e] at s <;> simp only [joined,e,Bool.false_eq_true,ite_true,ite_false]
      · intro c hc hb
        rcases List.mem_append.mp hc with hc | hc
        · exact s c hc hb
        · rw [List.mem_singleton.mp hc] at hb; cases hb
      · have := s.join (number m,false) same
        simpa using this
      · refine ⟨⟨(number m,true),by simp⟩,same,fun c hc ha hb => ?_⟩
        rcases List.mem_append.mp hc with hc | hc
        · exact (s c hc (hb rfl) ha).elim
        · rw [List.mem_singleton.mp hc]
      · rename_i old
        have := s.join (number m,true) same
        simp only [implies_true,true_and] at this
        by_cases lt : number m < number old <;> simp only [lt,ite_true,ite_false] at this ⊢ <;> exact this
    rw [← place] at goal_
    exact goal_

theorem Entry.fresh (m : MemberIndex) (real : Bool) (new : ∀ c ∈ cs, archive o c.1 ≠ archive o (number m)) :
    Entry o (cs ++ [(number m,real)]) ⟨m,if real then some m else none⟩ := by
  have one : ∀ b, (b = true → real = true) → First o (cs ++ [(number m,real)]) b (archive o (number m)) (number m) := by
    intro b hb
    refine ⟨⟨(number m,real),by simp,rfl,hb⟩,rfl,fun c hc ha _ => ?_⟩
    rcases List.mem_append.mp hc with hc | hc
    · exact (new c hc ha).elim
    · rw [List.mem_singleton.mp hc]
  refine ⟨one false (by simp),?_⟩
  cases real
  · intro c hc hb
    rcases List.mem_append.mp hc with hc | hc
    · exact new c hc
    · rw [List.mem_singleton.mp hc] at hb; cases hb
  · exact one true (by simp)

/-- The entry of this archive takes in the claim. -/
theorem Lists.update (h : Lists o l cs) (m : MemberIndex) (real : Bool) {i : Nat} (hi : i < l.length)
    (same : key o l[i] = archive o (number m)) :
    Lists o (l.set i (joined l[i] m real)) (cs ++ [(number m,real)]) := by
  have new := (h.entries _ (List.getElem_mem hi)).join m real same.symm
  have keys : (l.set i (joined l[i] m real)).map (key o) = l.map (key o) := by
    rw [List.map_set,new.2]
    apply List.ext_getElem (by simp)
    intro j _ _
    by_cases e : i = j <;> simp [e]
  refine ⟨keys ▸ h.sorted,fun p hp => ?_,fun c hc => ?_⟩
  · obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    rw [List.length_set] at hj
    by_cases e : i = j
    · subst e; simpa using new.1
    · simp only [List.getElem_set_ne e]
      refine (h.entries _ (List.getElem_mem hj)).keep _ ?_
      rw [← same]
      rcases Nat.lt_or_gt_of_ne e with lt | lt
      · exact Nat.ne_of_lt (h.lt hj lt)
      · exact Nat.ne_of_gt (h.lt hi lt)
  · rw [keys]
    rcases List.mem_append.mp hc with hc | hc
    · exact h.all c hc
    · rw [List.mem_singleton.mp hc,← same]
      exact List.mem_map_of_mem (List.getElem_mem hi)

private theorem split_at_ {α} (l : List α) (i : Nat) (x : α) (h : i ≤ l.length) : l.insertIdx i x = l.take i ++ x :: l.drop i := by
  induction i generalizing l with
  | zero => simp
  | succ i ih =>
    cases l with
    | nil => simp at h
    | cons y l => simp [ih l (by simpa using h)]

/-- A new archive gets an entry in its place. -/
theorem Lists.add (h : Lists o l cs) (m : MemberIndex) (real : Bool) {i : Nat} (hi : i ≤ l.length)
    (place : ∀ j (h : j < l.length), if j < i then key o l[j] < archive o (number m) else archive o (number m) < key o l[j]) :
    Lists o (l.insertIdx i ⟨m,if real then some m else none⟩) (cs ++ [(number m,real)]) := by
  have parts : l.insertIdx i ⟨m,if real then some m else none⟩ = l.take i ++ ⟨m,if real then some m else none⟩ :: l.drop i :=
    split_at_ l i _ hi
  have left : ∀ p ∈ l.take i, key o p < archive o (number m) := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    rw [List.length_take] at hj
    have := place j (by omega)
    rw [ite_eq_left (show j < i by omega)] at this
    simpa using this
  have right : ∀ p ∈ l.drop i, archive o (number m) < key o p := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
    rw [List.length_drop] at hj
    have := place (i+j) (by omega)
    rw [ite_eq_right (show ¬ i + j < i by omega)] at this
    simpa using this
  have other : ∀ p ∈ l, key o p ≠ archive o (number m) := by
    intro p hp
    rw [← List.take_append_drop i l] at hp
    rcases List.mem_append.mp hp with hp | hp
    · exact Nat.ne_of_lt (left p hp)
    · exact Nat.ne_of_gt (right p hp)
  have fresh : ∀ c ∈ cs, archive o c.1 ≠ archive o (number m) := by
    intro c hc
    obtain ⟨p,hp,e⟩ := List.mem_map.mp (h.all c hc)
    rw [← e]; exact other p hp
  have sorted := h.sorted
  rw [← List.take_append_drop i l,List.map_append,List.pairwise_append] at sorted
  rw [parts]
  refine ⟨?_,fun p hp => ?_,fun c hc => ?_⟩
  · rw [List.map_append,List.map_cons,List.pairwise_append,List.pairwise_cons]
    refine ⟨sorted.1,⟨?_,sorted.2.1⟩,?_⟩
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact right p hp
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
        exact left p hp
      · exact sorted.2.2 a ha b hb
  · rcases List.mem_append.mp hp with hp | hp
    · exact (h.entries p (List.mem_of_mem_take hp)).keep _ (other p (List.mem_of_mem_take hp)).symm
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .fresh m real fresh
      · exact (h.entries p (List.mem_of_mem_drop hp)).keep _ (other p (List.mem_of_mem_drop hp)).symm
  · rcases List.mem_append.mp hc with hc | hc
    · have := h.all c hc
      rw [← List.take_append_drop i l,List.map_append,List.mem_append] at this
      rw [List.map_append,List.map_cons,List.mem_append,List.mem_cons]
      tauto
    · rw [List.mem_singleton.mp hc]
      simp [key]

/-! ## The Rust function -/

theorem last_exact (l : List Provider) : l.getLast? = if h : 0 < l.length then some l[l.length-1] else none := by
  cases l with
  | nil => rfl
  | cons x xs => simp [List.getLast?_eq_some_getLast,List.getLast_eq_getElem]

/-- Every member has a place in the table of archives. -/
def Inside (o : Order) (l : List Provider) : Prop := ∀ p ∈ l, number p.member < o.start.val.length

theorem find_exact {s : Slice Provider} (h : Lists o s.val cs) (inside : Inside o s.val) (a : Std.Usize) :
    ∃ r, binary_search_by_key insert.closure.Insts.CoreOpsFunctionFnMutTupleShared2ProviderUsize
      core.cmp.OrdUsize s a o = ok r ∧ Slot o s.val a.val r := by
  let lo := s.val.findIdx fun p => decide (a.val ≤ key o p)
  have le : lo ≤ s.val.length := List.findIdx_le_length
  have below : ∀ j (hj : j < s.val.length), j < lo → key o s.val[j] < a.val := by
    intro j hj lt
    have := List.not_of_lt_findIdx lt
    simpa using this
  have at_ : ∀ hl : lo < s.val.length, a.val ≤ key o s.val[lo] := by
    intro hl
    have := List.findIdx_getElem (w := hl)
    simpa using this
  have above : ∀ j (hj : j < s.val.length), lo < j → a.val < key o s.val[j] := fun j hj lt =>
    Nat.lt_of_le_of_lt (at_ (by omega)) (h.lt hj lt)
  let cmp := binary_search_by_key.compare insert.closure.Insts.CoreOpsFunctionFnMutTupleShared2ProviderUsize
    core.cmp.OrdUsize a
  have step : ∀ i (x : i < s.val.length), cmp.call_mut o s.val[i] = ok (compare (key o s.val[i]) a.val,o) := by
    intro i x
    obtain ⟨u,r1,e1⟩ := index_exact s.val[i].member
    obtain ⟨v,r2,e2⟩ := start_exact o u (by rw [e1]; exact inside _ (List.getElem_mem x))
    simp only [cmp,insert.closure.Insts.CoreOpsFunctionFnMutTupleShared2ProviderUsize.call_mut,r1,r2,bind_ok]
    rw [key,← e1,← e2]
    simp [liftFun2,core.cmp.impls.OrdUsize.cmp]
  unfold binary_search_by_key
  by_cases hit : ∃ hl : lo < s.val.length, key o s.val[lo] = a.val
  · obtain ⟨hl,eq⟩ := hit
    have order : binary_search_by.ordered cmp s o lo (lo+1) := by
      intro i x
      rw [step i x]
      rcases Nat.lt_trichotomy i lo with c | c | c
      · rw [Nat.compare_eq_lt.mpr (below i x c),ite_eq_left c]
      · subst c; rw [Nat.compare_eq_eq.mpr eq]; simp
      · rw [Nat.compare_eq_gt.mpr (above i x c),ite_eq_right (by omega),ite_eq_right (by omega)]
    refine ⟨_,binary_search_by.eq cmp s o _ _ (Nat.le_succ _) hl order,?_⟩
    simp only [binary_search_by.answer,Nat.lt_succ_self,ite_true]
    exact ⟨hl,eq⟩
  · have order : binary_search_by.ordered cmp s o lo lo := by
      intro i x
      rw [step i x]
      rcases Nat.lt_trichotomy i lo with c | c | c
      · rw [Nat.compare_eq_lt.mpr (below i x c),ite_eq_left c]
      · subst c
        have ne : key o s.val[lo] ≠ a.val := fun e => hit ⟨x,e⟩
        rw [Nat.compare_eq_gt.mpr (Nat.lt_of_le_of_ne (at_ x) ne.symm)]; simp
      · rw [Nat.compare_eq_gt.mpr (above i x c),ite_eq_right (by omega),ite_eq_right (by omega)]
    refine ⟨_,binary_search_by.eq cmp s o _ _ (Nat.le_refl _) le order,?_⟩
    simp only [binary_search_by.answer,Nat.lt_irrefl,ite_false]
    refine ⟨le,fun j hj => ?_⟩
    change if j < lo then _ else _
    split
    · exact below j hj ‹_›
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt ‹_›) with c | c
      · exact above j hj c
      · subst c; exact Nat.lt_of_le_of_ne (at_ hj) fun e => hit ⟨hj,e.symm⟩

/-- Adding a member's definition to a row gives the row of all claims so
far. The result says whether the archive already had another member. -/
theorem insert_exact {v : alloc.vec.Vec Provider} (h : Lists o v.val cs) (good : Grouped o) (inside : Inside o v.val)
    (m : MemberIndex) (real : Bool) (known : number m < o.start.val.length) (room : v.val.length < Usize.max) :
    ∃ w b, bald_resolve_lazy_providers.insert o v m real = ok (b,w) ∧ Lists o w.val (cs ++ [(number m,real)]) ∧
      Inside o w.val ∧ (b = true ↔ ∃ p ∈ v.val, key o p = archive o (number m) ∧ number p.member ≠ number m) := by
  obtain ⟨n,run1,en⟩ := index_exact m
  obtain ⟨a,run2,ea⟩ := start_exact o n (en ▸ known)
  rw [en] at ea
  have dv : (alloc.vec.Vec.deref v).val = v.val := by unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
  -- What the Rust does once it knows the place.
  let act : core.result.Result Std.Usize Std.Usize → Result (Bool × alloc.vec.Vec Provider) := fun position =>
    match position with
    | .Ok index => do
      let (prior, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Provider) v index
      let duplicate ← core.cmp.PartialEq.ne.trait_default MemberIndex.Insts.CoreCmpPartialEqMemberIndex prior.member m
      let i1 ← MemberIndex.index prior.member
      let mi ← if n < i1 then ok m else ok prior.member
      if real then
        let b ← core.option.Option.is_none_or insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleMemberIndexBool prior.strong m
        if b then ok (duplicate,index_mut_back { member := mi, strong := some m })
        else ok (duplicate,index_mut_back { prior with member := mi })
      else ok (duplicate,index_mut_back { prior with member := mi })
    | .Err index => do
      let o1 ← core.bool.Bool.then_some real m
      let list1 ← alloc.vec.Vec.insert v index ({ member := m, strong := o1 } : Provider)
      ok (false,list1)
  have acts : ∀ r, Slot o v.val a.val r → ∃ w b, act r = ok (b,w) ∧ Lists o w.val (cs ++ [(number m,real)]) ∧
      Inside o w.val ∧ (b = true ↔ ∃ p ∈ v.val, key o p = archive o (number m) ∧ number p.member ≠ number m) := by
    intro r slot
    cases r with
    | Ok i =>
      obtain ⟨hi,same⟩ := slot
      rw [ea] at same
      obtain ⟨u,run3,eu⟩ := index_exact v.val[i.val].member
      have less : n < u ↔ number m < number v.val[i.val].member := by rw [← en,← eu]; exact Iff.rfl
      refine ⟨v.set i (joined v.val[i.val] m real),decide (number v.val[i.val].member ≠ number m),?_,?_,?_,?_⟩
      · have back : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Provider) v i =
            ok (v.val[i.val],v.set i) := by
          obtain ⟨⟨x,f⟩,run,e⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i hi)
          refine (alloc.vec.Vec.index_mut_slice_index v i).trans (run.trans ?_)
          exact congrArg ok (Prod.ext e.1 e.2)
        refine (Straight.pass back _).trans ((Straight.pass (same_exact _ _) _).trans ((Straight.pass run3 _).trans ?_))
        have first : (if n < u then ok m else ok v.val[i.val].member) =
            ok (if number m < number v.val[i.val].member then m else v.val[i.val].member) := by
          by_cases c : number m < number v.val[i.val].member
          · rw [ite_eq_left (less.mpr c),ite_eq_left c]
          · rw [ite_eq_right (fun x => c (less.mp x)),ite_eq_right c]
        refine (Straight.pass first _).trans ?_
        unfold joined
        cases real with
        | false => rfl
        | true =>
          simp only [ite_true]
          cases strong : v.val[i.val].strong with
          | none =>
            refine (Straight.pass (x := true) rfl _).trans ?_
            rfl
          | some old =>
            obtain ⟨q,run4,eq⟩ := index_exact old
            have test : core.option.Option.is_none_or insert.closure_1.Insts.CoreOpsFunctionFnOnceTupleMemberIndexBool
                (some old) m = ok (decide (number m < number old)) := by
              refine (Straight.pass run1 _).trans ((Straight.pass run4 _).trans ?_)
              rw [← en,← eq]; rfl
            refine (Straight.pass test _).trans ?_
            by_cases c : number m < number old <;> simp [c]
      · simpa using h.update m real hi same
      · intro p hp
        rcases List.mem_or_eq_of_mem_set (by simpa using hp) with hp | rfl
        · exact inside p hp
        · by_cases lt : number m < number v.val[i.val].member
          · simpa [joined,lt] using known
          · simpa [joined,lt] using inside _ (List.getElem_mem hi)
      · rw [decide_eq_true_eq]
        refine ⟨fun ne => ⟨_,List.getElem_mem hi,same,ne⟩,?_⟩
        rintro ⟨p,hp,k,ne⟩
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
        have : j = i.val := by
          rcases Nat.lt_trichotomy j i.val with c | c | c
          · have := h.lt hi c; omega
          · exact c
          · have := h.lt hj c; omega
        subst this
        exact ne
    | Err i =>
      obtain ⟨hi,place⟩ := slot
      rw [ea] at place
      obtain ⟨w,run3,ew⟩ := insert_at v i ⟨m,if real then some m else none⟩ hi room
      refine ⟨w,false,?_,?_,?_,?_⟩
      · simp only [act,core.bool.Bool.then_some,bind_ok,run3]
      · rw [ew]; exact h.add m real hi place
      · rw [ew]
        intro p hp
        rcases (List.mem_insertIdx hi).mp hp with rfl | hp
        · exact known
        · exact inside p hp
      · simp only [Bool.false_eq_true,false_iff]
        rintro ⟨p,hp,k,_⟩
        obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hp
        have := place j hj
        split at this <;> omega
  have found : ∃ r, (match v.val.getLast? with
      | none => (ok (.Err 0#usize) : Result (core.result.Result Std.Usize Std.Usize))
      | some last => do
        let i1 ← MemberIndex.index last.member
        let i2 ← bald_resolve_scan_order.ScanOrder.archive_start o i1
        if i2 = a then do
          let i4 ← alloc.vec.Vec.len v - 1#usize
          ok (.Ok i4)
        else if n > i1 then ok (.Err (alloc.vec.Vec.len v))
        else (binary_search_by_key insert.closure.Insts.CoreOpsFunctionFnMutTupleShared2ProviderUsize
            core.cmp.OrdUsize (alloc.vec.Vec.deref v) a o)) = ok r ∧ Slot o v.val a.val r := by
    rw [last_exact]
    by_cases some_ : 0 < v.val.length
    · have hl : v.val.length - 1 < v.val.length := by omega
      simp only [some_,_root_.dite_true]
      obtain ⟨u,r1,e1⟩ := index_exact v.val[v.val.length-1].member
      obtain ⟨x,r2,e2⟩ := start_exact o u (e1 ▸ inside _ (List.getElem_mem hl))
      rw [e1] at e2
      simp only [r1,r2,bind_ok]
      by_cases same : x = a
      · obtain ⟨y,r3,e3⟩ := Straight.result (UScalar.sub_spec (x := alloc.vec.Vec.len v) (y := 1#usize) some_)
        refine ⟨.Ok y,?_,?_⟩
        · rw [ite_eq_left same]
          exact Straight.pass r3 _
        · have ey : y.val = v.val.length - 1 := e3.1
          refine ⟨by omega,?_⟩
          simp only [ey]
          rw [← same]; exact e2.symm
      · rw [ite_eq_right same]
        have ne : x.val ≠ a.val := fun e => same ((UScalar.eq_equiv _ _).mpr e)
        by_cases later : n > u
        · rw [ite_eq_left later]
          refine ⟨_,rfl,Nat.le_refl _,fun j hj => ?_⟩
          have lj : j < (alloc.vec.Vec.len v).val := hj
          rw [ite_eq_left lj]
          have top : key o v.val[v.val.length-1] < a.val := by
            have le := good (number v.val[v.val.length-1].member) (number m)
              (by rw [← e1,← en]; exact Nat.le_of_lt later) known
            rw [← ea,← e2] at le
            unfold key
            omega
          rcases Nat.lt_or_eq_of_le (Nat.le_sub_one_of_lt hj) with c | c
          · exact Nat.lt_trans (h.lt hl c) top
          · subst c; exact top
        · rw [ite_eq_right later]
          have look := find_exact (s := alloc.vec.Vec.deref v) (cs := cs) (by rw [dv]; exact h) (by rw [dv]; exact inside) a
          rwa [dv] at look
    · simp only [some_,_root_.dite_false]
      exact ⟨_,rfl,Nat.zero_le _,fun j hj => by omega⟩
  obtain ⟨r,run3,slot⟩ := found
  obtain ⟨w,b,run4,rest⟩ := acts r slot
  refine ⟨w,b,?_,rest⟩
  unfold bald_resolve_lazy_providers.insert
  refine (Straight.pass run1 _).trans ((Straight.pass run2 _).trans ?_)
  refine (Straight.pass (show core.slice.Slice.last (alloc.vec.Vec.deref v) = ok v.val.getLast? by rw [← dv]; rfl) _).trans ?_
  exact (Straight.pass run3 _).trans run4

#print axioms insert_exact
#print axioms find_exact
#print axioms Lists.add
#print axioms Lists.update
end ProviderRows
