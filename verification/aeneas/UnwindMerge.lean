import Straight
import MachoUnwindWrite

/-! Kept and added unwind entries merge into the order of a stable sort, so
the first entry at an address is a function if there is one, and a kept
entry before an added one. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write
open core.iter.traits.iterator core.iter.adapters.peekable
namespace UnwindMerge

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Item := bald_macho_unwind_table.UnwindEntry

/-- An entry that only ends the function before it. -/
def Boundary (e : Item) : Bool := e.encoding.val = 0 ∧ e.lsda_off = none

/-- Address order, with functions before boundaries. -/
def key (e : Item) : Nat := 2 * e.func_off.val + (Boundary e).toNat

theorem boundary_run (e : Item) : is_empty e = ok (Boundary e) := by
  unfold is_empty Boundary
  by_cases zero : e.encoding = 0#u32
  · cases h : e.lsda_off <;> simp [zero,h]
  · have : e.encoding.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    simp [zero,this]

theorem key_run (e : Item) : ∃ k, entry_key e = ok k ∧ k.val = key e := by
  have wide : (core.convert.num.FromU64U32.from e.func_off).val = e.func_off.val := by simp
  have small : e.func_off.val < 2 ^ 32 := e.func_off.hBounds
  have shl := Straight.shlU64 (core.convert.num.FromU64U32.from e.func_off) 1#i32 (by decide)
  refine ⟨⟨(core.convert.num.FromU64U32.from e.func_off).bv <<< 1⟩ ||| core.convert.num.FromU64Bool.from (Boundary e),?_,?_⟩
  · unfold entry_key
    rw [boundary_run]
    simp only [lift,bind_ok,shl]
    first
      | rfl
      | exact Straight.pass (Straight.shl _ 1#i32 (by decide)) _
  · rw [UScalar.val_or]
    have value : (⟨(core.convert.num.FromU64U32.from e.func_off).bv <<< 1⟩ : Std.U64).val = 2 * e.func_off.val := by
      change BitVec.toNat _ = _
      rw [BitVec.toNat_shiftLeft]
      change ((core.convert.num.FromU64U32.from e.func_off).val <<< 1) % 2 ^ 64 = _
      rw [wide,Nat.shiftLeft_eq]
      omega
    have bit : (core.convert.num.FromU64Bool.from (Boundary e)).val = (Boundary e).toNat := by
      cases Boundary e <;> rfl
    rw [value,bit,key]
    have := Nat.two_pow_add_eq_or_of_lt (i := 1) (b := (Boundary e).toNat) (by cases Boundary e <;> decide) e.func_off.val
    simpa using this.symm

theorem keep_run (e : Item) (limit : Std.U32) :
    keep e limit = ok (decide (e.func_off.val < limit.val) || !Boundary e) := by
  unfold keep
  rw [boundary_run]
  by_cases small : e.func_off < limit
  · have : e.func_off.val < limit.val := small
    simp [small,this]
  · have : ¬ e.func_off.val < limit.val := small
    simp [small,this]

/-- The entries sent out, and the added ones left over. -/
def merged : List Item → List Item → List Item × List Item
  | [], added => ([],added)
  | e :: kept, added =>
    let before := added.takeWhile fun a => key a < key e
    let rest := merged kept (added.dropWhile fun a => key a < key e)
    (before ++ e :: rest.1,rest.2)

variable {T0 T1 T2 J : Type}

/-- Send entries to the sink in order. -/
def send (sink : core.ops.function.FnMut T2 Item Unit) : T2 → List Item → Result T2
  | s, [] => ok s
  | s, x :: xs => sink.call_mut s x >>= fun p => send sink p.2 xs

theorem send_append (sink : core.ops.function.FnMut T2 Item Unit) (s : T2) (xs ys : List Item) :
    send sink s (xs ++ ys) = send sink s xs >>= fun s => send sink s ys := by
  induction xs generalizing s with
  | nil => simp [send]
  | cons x xs ih => simp only [List.cons_append,send,ih,bind_assoc_eq]

/-- `next_if` takes the first item exactly when it passes the test. -/
theorem taken {P : Type} {it : Iterator T1 Item} {pred : core.ops.function.FnOnce P Item Bool} {p : P}
    {test : Item → Bool} (run : ∀ x, pred.call_once p x = ok (test x)) {s : Peekable T1 Item} {xs : List Item}
    (h : (IteratorPeekable it).Yields s xs) :
    match xs with
    | [] => ∃ t, Peekable.next_if it pred s p = ok (none,t) ∧ (IteratorPeekable it).Yields t []
    | x :: rest => if test x then ∃ t, Peekable.next_if it pred s p = ok (some x,t) ∧ (IteratorPeekable it).Yields t rest
      else ∃ t, Peekable.next_if it pred s p = ok (none,t) ∧ (IteratorPeekable it).Yields t (x :: rest) := by
  have fresh {o : Option Item} {t : Peekable T1 Item} (step : Peekable.next it s = ok (o,t)) : t = ⟨t.iter,none⟩ := by
    obtain ⟨i,_ | x⟩ := s
    · simp only [Peekable.next] at step
      cases h : it.next i with
      | ret r =>
        rw [h] at step
        simp [uncurry] at step
        rw [← step.2]
      | _ => simp [h] at step
    · simp [Peekable.next] at step
      rw [← step.2]
  cases h with
  | @nil _ t stop =>
    have stop' : Peekable.next it s = ok (none,t) := stop
    exact ⟨{t with peeked := some none},by simp [Peekable.next_if,stop'],.nil (t := ⟨t.iter,none⟩) rfl⟩
  | @cons _ t x rest step more =>
    have step' : Peekable.next it s = ok (some x,t) := step
    by_cases pass : test x
    · simp only [pass,ite_true]
      exact ⟨t,by simp [Peekable.next_if,step',run,pass],more⟩
    · simp only [pass,Bool.false_eq_true,ite_false]
      refine ⟨{t with peeked := some (some x)},by simp [Peekable.next_if,step',run,pass],
        .cons (t := ⟨t.iter,none⟩) rfl ?_⟩
      rw [← fresh step']; exact more

section
variable (into : core.iter.traits.collect.IntoIterator T0 Item J) (it : Iterator T1 Item)
  (sink : core.ops.function.FnMut T2 Item Unit)

theorem inner (e : Item) (s : Peekable T1 Item) (added : List Item) (h : (IteratorPeekable it).Yields s added) :
    ∃ t, (IteratorPeekable it).Yields t (added.dropWhile fun a => key a < key e) ∧
      ∀ out, merge_prefix_loop0_loop0 into it sink s out e =
        send sink out (added.takeWhile fun a => key a < key e) >>= fun out => ok (t,out) := by
  have test (x : Item) : (merge_prefix.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UnwindEntryBool
      into it sink).call_once e x = ok (decide (key x < key e)) := by
    obtain ⟨a,runa,isa⟩ := key_run x
    obtain ⟨b,runb,isb⟩ := key_run e
    change (do let i ← entry_key x; let i1 ← entry_key e; ok (decide (i < i1))) = _
    simp only [runa,runb,bind_tc_ok]
    rw [← isa,← isb]; rfl
  induction added generalizing s with
  | nil =>
    obtain ⟨t,run,more⟩ := taken test h
    refine ⟨t,more,fun out => ?_⟩
    unfold merge_prefix_loop0_loop0
    rw [loop.eq_def]
    simp [merge_prefix_loop0_loop0.body,run,send]
  | cons x xs ih =>
    have step := taken test h
    by_cases less : key x < key e
    · simp only [less,decide_true,ite_true] at step
      obtain ⟨t,run,more⟩ := step
      obtain ⟨u,left,after⟩ := ih t more
      refine ⟨u,by simpa [less] using left,fun out => ?_⟩
      have body : merge_prefix_loop0_loop0.body into it sink e s out =
          sink.call_mut out x >>= fun p => ok (cont (t,p.2)) := Straight.pass run _
      unfold merge_prefix_loop0_loop0
      rw [loop.eq_def]
      change (merge_prefix_loop0_loop0.body into it sink e s out >>= _) = _
      rw [body,bind_assoc_eq,List.takeWhile_cons_of_pos (by simpa using less),send,bind_assoc_eq]
      simp only [bind_tc_ok]
      exact congrArg _ (funext fun p => after p.2)
    · simp only [less,decide_false,Bool.false_eq_true,ite_false] at step
      obtain ⟨t,run,more⟩ := step
      refine ⟨t,by simpa [less] using more,fun out => ?_⟩
      unfold merge_prefix_loop0_loop0
      rw [loop.eq_def]
      simp [merge_prefix_loop0_loop0.body,run,send,less]

theorem outer (kept : List Item) (i : J) (s : Peekable T1 Item) (added : List Item)
    (hk : into.iteratorInst.Yields i kept) (h : (IteratorPeekable it).Yields s added) :
    ∃ t, (IteratorPeekable it).Yields t (merged kept added).2 ∧
      ∀ out, merge_prefix_loop0 into it sink i s out =
        send sink out (merged kept added).1 >>= fun out => ok (t,out) := by
  induction kept generalizing i s added with
  | nil =>
    cases hk with
    | nil stop =>
      refine ⟨s,h,fun out => ?_⟩
      unfold merge_prefix_loop0
      rw [loop.eq_def]
      simp [merge_prefix_loop0.body,stop,send,merged]
  | cons e kept ih =>
    cases hk with
    | @cons _ j _ _ step rest =>
      obtain ⟨t,left,first⟩ := inner into it sink e s added h
      obtain ⟨u,done,more⟩ := ih _ t _ rest left
      refine ⟨u,done,fun out => ?_⟩
      have body : merge_prefix_loop0.body into it sink i s out =
          send sink out (added.takeWhile fun a => key a < key e) >>= fun a =>
            sink.call_mut a e >>= fun p => ok (cont (j,t,p.2)) := by
        refine (Straight.pass step _).trans ?_
        change (merge_prefix_loop0_loop0 into it sink s out e >>= fun q =>
          sink.call_mut q.2 e >>= fun p => ok (cont (j,q.1,p.2))) = _
        rw [first,bind_assoc_eq]
        simp only [bind_tc_ok]
      unfold merge_prefix_loop0
      rw [loop.eq_def]
      change (merge_prefix_loop0.body into it sink i s out >>= _) = _
      rw [body]
      simp only [bind_assoc_eq,bind_tc_ok,merged,send_append,send]
      refine congrArg _ (funext fun a => congrArg _ (funext fun p => ?_))
      exact more p.2

/-- Every entry is sent once in merged order, and the added entries past
the last kept one stay in the iterator, whatever the sink does with them. The sink is returned as they leave it. -/
theorem prefix_run (kept : T0) (i : J) (start : into.into_iter kept = ok i) (s : Peekable T1 Item)
    (ks added : List Item) (hk : into.iteratorInst.Yields i ks) (h : (IteratorPeekable it).Yields s added) :
    ∃ t, (IteratorPeekable it).Yields t (merged ks added).2 ∧
      ∀ out, merge_prefix into it sink kept s out =
        send sink out (merged ks added).1 >>= fun out => ok (t,out) := by
  obtain ⟨t,left,run⟩ := outer into it sink ks i s added hk h
  refine ⟨t,left,fun out => ?_⟩
  unfold merge_prefix
  exact (Straight.pass start _).trans (run out)
end

/-- The merged entries, with those left over at the end. -/
def whole (kept added : List Item) : List Item := (merged kept added).1 ++ (merged kept added).2

theorem whole_cons (e : Item) (kept added : List Item) : whole (e :: kept) added =
    added.takeWhile (fun a => key a < key e) ++ e :: whole kept (added.dropWhile fun a => key a < key e) := by
  simp [whole,merged]

/-- Nothing is lost or repeated. -/
theorem complete (kept added : List Item) : (whole kept added).Perm (kept ++ added) := by
  induction kept generalizing added with
  | nil => simp [whole,merged]
  | cons e kept ih =>
    rw [whole_cons]
    refine List.perm_middle.trans (List.Perm.cons e ?_)
    refine ((ih _).append_left _).trans ?_
    refine List.perm_append_comm_assoc _ _ _ |>.trans ?_
    rw [List.takeWhile_append_dropWhile]
    exact List.Perm.refl _

theorem early (e : Item) (added : List Item) : ∀ a ∈ added.takeWhile (fun a => key a < key e), key a < key e := by
  induction added with
  | nil => simp
  | cons x xs ih =>
    by_cases less : key x < key e
    · simpa [less] using ih
    · simp [less]

/-- Address order, functions first. -/
def Ordered (l : List Item) : Prop := l.Pairwise fun a b => key a ≤ key b

theorem dropped (e : Item) (added : List Item) (h : Ordered added) :
    ∀ a ∈ added.dropWhile (fun a => key a < key e), key e ≤ key a := by
  induction added with
  | nil => simp
  | cons x xs ih =>
    have parts := List.pairwise_cons.mp h
    by_cases less : key x < key e
    · simpa [less] using ih parts.2
    · intro a mem
      simp only [List.dropWhile_cons,less,decide_false,Bool.false_eq_true,ite_false] at mem
      rcases List.mem_cons.mp mem with rfl | mem
      · omega
      · have := parts.1 a mem; omega

theorem ordered (kept added : List Item) (hk : Ordered kept) (ha : Ordered added) : Ordered (whole kept added) := by
  induction kept generalizing added with
  | nil => simpa [whole,merged] using ha
  | cons e kept ih =>
    have parts := List.pairwise_cons.mp hk
    have rest := ih _ parts.2 (ha.sublist (List.dropWhile_sublist fun a => decide (key a < key e)))
    have above : ∀ b ∈ whole kept (added.dropWhile fun a => key a < key e), key e ≤ key b := by
      intro b mem
      rcases List.mem_append.mp ((complete _ _).mem_iff.mp mem) with mem | mem
      · exact parts.1 b mem
      · exact dropped e added ha b mem
    rw [whole_cons]
    refine List.pairwise_append.mpr ⟨ha.sublist (List.takeWhile_sublist _),List.pairwise_cons.mpr ⟨above,rest⟩,?_⟩
    intro a before b after
    have less : key a < key e := early e added a before
    rcases List.mem_cons.mp after with rfl | after
    · omega
    · have := above b after; omega

/-- Among equal keys, kept entries come first and neither list is reordered. -/
theorem stable (kept added : List Item) (hk : Ordered kept) (ha : Ordered added) (k : Nat) :
    (whole kept added).filter (fun e => key e = k) = (kept ++ added).filter fun e => key e = k := by
  induction kept generalizing added with
  | nil => simp [whole,merged]
  | cons e kept ih =>
    have parts := List.pairwise_cons.mp hk
    have rest := ih _ parts.2 (ha.sublist (List.dropWhile_sublist fun a => decide (key a < key e)))
    rw [whole_cons,List.filter_append,List.filter_cons,rest]
    have split : added.filter (fun e => key e = k) =
        (added.takeWhile fun a => key a < key e).filter (fun e => key e = k) ++
          (added.dropWhile fun a => key a < key e).filter fun e => key e = k := by
      rw [← List.filter_append,List.takeWhile_append_dropWhile]
    rw [List.cons_append,List.filter_cons,List.filter_append,List.filter_append,split]
    by_cases low : k < key e
    · have none : kept.filter (fun e => key e = k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro b mem
        have := parts.1 b mem
        simp; omega
      simp [none,show key e ≠ k by omega]
    · have none : (added.takeWhile fun a => key a < key e).filter (fun e => key e = k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro a mem
        have : key a < key e := early e added a mem
        simp; omega
      simp [none]

/-- In address order, a function precedes the boundary at its address. -/
theorem earliest (l : List Item) (h : Ordered l) (x : Nat) :
    l.find? (fun e => e.func_off.val = x) =
      ((l.filter fun e => key e = 2 * x).head?).or (l.filter fun e => key e = 2 * x + 1).head? := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have parts := List.pairwise_cons.mp h
    have bit : (Boundary a).toNat ≤ 1 := by cases Boundary a <;> decide
    by_cases here : a.func_off.val = x
    · by_cases boundary : Boundary a
      · have keyed : key a = 2 * x + 1 := by simp [key,here,boundary]
        have none : l.filter (fun e => key e = 2 * x) = [] := by
          rw [List.filter_eq_nil_iff]
          intro b mem
          have := parts.1 b mem
          simp; omega
        simp [here,keyed,none]
      · have keyed : key a = 2 * x := by simp [key,here,boundary]
        simp [here,keyed]
    · have one : key a ≠ 2 * x := by unfold key; omega
      have two : key a ≠ 2 * x + 1 := by unfold key; omega
      simp [here,one,two,ih parts.2]

/-- What `keep` retains (`keep_run`). -/
def Kept (limit : Std.U32) (e : Item) : Bool := decide (e.func_off.val < limit.val) || !Boundary e

/-- One entry is written for each address: the first function there, kept
entries before added ones, or a boundary that lies below the limit. -/
theorem winner (kept added : List Item) (hk : Ordered kept) (ha : Ordered added) (x : Nat) (limit : Std.U32) :
    ((whole kept added).find? fun e => e.func_off.val = x).filter (Kept limit) =
      (((kept ++ added).find? fun e => e.func_off.val = x ∧ ¬ Boundary e).or
        (if x < limit.val then (kept ++ added).find? fun e => e.func_off.val = x else none)) := by
  have function (e : Item) : key e = 2 * x ↔ e.func_off.val = x ∧ ¬ Boundary e := by
    cases h : Boundary e <;> simp [key,h]
    omega
  have ending (e : Item) : key e = 2 * x + 1 ↔ e.func_off.val = x ∧ Boundary e := by
    cases h : Boundary e <;> simp [key,h]
    omega
  rw [earliest _ (ordered _ _ hk ha),stable _ _ hk ha,stable _ _ hk ha,List.head?_filter,List.head?_filter]
  simp only [function,ending]
  cases first : (kept ++ added).find? fun e => decide (e.func_off.val = x ∧ ¬ Boundary e) with
  | some e =>
    have real := List.find?_some first
    simp at real
    simp [Kept,real.2]
  | none =>
    have plain : ((kept ++ added).find? fun e => decide (e.func_off.val = x ∧ Boundary e)) =
        (kept ++ added).find? fun e => decide (e.func_off.val = x) := by
      refine List.find?_congr fun e mem => ?_
      have := List.find?_eq_none.mp first e mem
      cases h : Boundary e <;> simp_all
    rw [plain]
    cases last : (kept ++ added).find? fun e => decide (e.func_off.val = x) with
    | none => simp
    | some e =>
      have here := List.find?_some last
      have boundary : Boundary e := by
        have := List.find?_eq_none.mp first e (List.mem_of_find?_eq_some last)
        cases h : Boundary e <;> simp_all
      simp at here
      by_cases low : x < limit.val <;> simp [Option.filter,Kept,here,boundary,low]

#print axioms keep_run
#print axioms prefix_run
#print axioms complete
#print axioms ordered
#print axioms winner

end UnwindMerge
