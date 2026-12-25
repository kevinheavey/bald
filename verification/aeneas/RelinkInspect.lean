import FastRelinkCache
import ParseRun
import PartialLoop

/-! What the inspection of changed inputs returns. Every candidate of the sweep either has the size and
hash of the cached link's input, or a patch was built from its new bytes. No candidate is left out. -/
open Aeneas Aeneas.Std Result ParseRun
-- The overflow mode decides which form of a step applies.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace bald_fast_relink_cache
open bald_fast_relink_inspect (Reads Build Inspected Inspection Probed Ahead)
open bald_fast_relink_plan.input (Candidate FileCheck)
namespace RelinkInspect
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Bytes := bald_input_patch_bytes.InputBytes
abbrev Time := Option bald_input_name.NoteTime

/-- `data` was read of the file of `check`. -/
def Got (check : FileCheck) (data : Bytes) : Prop :=
  ∃ seen limit time, bald_fast_relink_inspect.read_candidate check seen limit = ok (some (data,time))

/-- `hash` is the one that Bald computes of these bytes. -/
def Hashes (check : FileCheck) (data : Bytes) (hash : Std.U64) : Prop :=
  ∃ par limit, bald_fast_relink_inspect.candidate_hash par limit check data = ok hash

/-- What came of one candidate. Where any change means a full link, `closed`, there is no patch. -/
inductive Settled {P : Type} (closed : Bool) (build : Build P) (c : Candidate) : Inspected P → Prop where
  /-- It was compared with the recorded hash piece by piece. -/
  | streamed {repair seen time} (kind : c.kind = .SameSize)
      (same : bald_fast_relink_rehash.unchanged c.check seen = ok (some time)) : Settled closed build c (.Repair repair)
  /-- It was read whole. -/
  | hashed {repair data bytes} (kind : c.kind = .SameSize) (got : Got c.check data)
      (view : bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref data = ok bytes)
      (size : bytes.val.length = c.check.size.val) (hash : Hashes c.check data c.check.chash) :
      Settled closed build c (.Repair repair)
  | patched {patch par data hash time} (free : closed = false) (got : Got c.check data) (hash_ : Hashes c.check data hash)
      (built : build.patch par c.check data hash time = ok (.Ok patch)) : Settled closed build c (.Patch patch)

/-- What was read of a candidate earlier is still its bytes and their hash. -/
def Fresh (check : FileCheck) (read : Bytes × Time × Option Std.U64) : Prop :=
  Got check read.1 ∧ ∀ hash, read.2.2 = some hash → Hashes check read.1 hash

omit [Calls σ] in
theorem recorded {kind check len hash}
    (run : bald_fast_relink_inspect.contents kind check len hash = ok .Recorded) :
    kind = .SameSize ∧ len = check.size ∧ hash = check.chash := by
  unfold bald_fast_relink_inspect.contents at run
  cases kind <;> simp only at run
  · split at run
    · simp at run
    split at run
    · exact ⟨rfl,UScalar.eq_of_val_eq (by simp_all),‹_›⟩
    · simp at run
  · simp at run

theorem candidate_settled {P : Type} {par loaded c can_patch count seen limit read} {build : Build P} {item}
    (known : ∀ r, read = some r → Fresh c.check r)
    (run : bald_fast_relink_inspect.inspect_candidate par loaded c can_patch count seen limit build read = ok (.Ok item)) :
    Settled limit.null_only build c item := by
  unfold bald_fast_relink_inspect.inspect_candidate at run
  peel run with past over
  cases past with
  | some most => exact absurd (ParseRun.same run) nofun
  | none => ?_
  peel run with early refused
  cases early with
  | some _ => simp at run
  | none => ?_
  peel run with found reading
  peel run with whole taken
  pass run with fresh is
  subst is
  replace taken := ParseRun.supplied taken
  subst taken
  have fresh_known : Fresh c.check fresh := by
    cases read with
    | some r =>
      cases ParseRun.same reading
      exact known _ rfl
    | none =>
      simp only [core.option.Option.or_else,
        bald_fast_relink_inspect.inspect_candidate.closure_1.Insts.CoreOpsFunctionFnOnceTupleOptionTupleInputBytesOptionNoteTimeOptionU64.call_once,
        bald_fast_relink_inspect.inspect_candidate.closure_1.Insts.CoreOpsFunctionFnMutTupleOptionTupleInputBytesOptionNoteTimeOptionU64.call_mut,
        bald_fast_relink_inspect.inspect_candidate.closure_1.Insts.CoreOpsFunctionFnTupleOptionTupleInputBytesOptionNoteTimeOptionU64.call] at reading
      peel reading with inner outer
      obtain ⟨one,two,back⟩ := ParseRun.bind_ok.mp outer
      cases ParseRun.same back
      cases ParseRun.same reading
      peel two with raw look
      cases raw with
      | none => simp_all [core.option.Option.map]
      | some pair =>
        obtain ⟨data,time⟩ := pair
        peel two with mapped same
        cases ParseRun.same same
        cases ParseRun.same two
        exact ⟨⟨seen,limit,time,look⟩,by simp⟩
  obtain ⟨data,time,hash⟩ := fresh
  peel run with bytes view
  peel run with bad checked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · simp at run
  peel run with digest hashing
  have right : Hashes c.check data digest := by
    cases hash with
    | some h =>
      cases ParseRun.same hashing
      exact fresh_known.2 _ rfl
    | none =>
      obtain ⟨made,computed,rest⟩ := ParseRun.bind_ok.mp hashing
      obtain rfl : made = digest := by
        split at rest
        · exact ParseRun.same rest
        · peel rest with _bytes _view
          peel rest with _u _added
          exact ParseRun.same rest
      exact ⟨par,limit,computed⟩
  peel run with _u noted
  peel run with len width
  peel run with verdict judged
  cases verdict with
  | Moving => simp at run
  | Recorded =>
    peel run with repair made
    simp only [ok.injEq,core.result.Result.Ok.injEq] at run
    subst run
    obtain ⟨kind,size,same⟩ := recorded judged
    refine .hashed kind fresh_known.1 view ?_ (same ▸ right)
    have := ParseRun.widened64 bytes.len
    rw [← size,← ParseRun.same width,this]
    simp
  | Changed =>
    dsimp only at run
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    obtain ⟨_,run⟩ | ⟨free,run⟩ := tested run
    · simp at run
    peel run with made built
    pass run with patch is
    subst is
    simp only [ok.injEq,core.result.Result.Ok.injEq] at run
    subst run
    exact .patched (by simpa using free) fresh_known.1 right built

theorem repaired_known {loaded c stable repair}
    (run : bald_fast_relink_inspect.repaired loaded c stable = ok (some repair)) :
    c.kind = .SameSize ∧ ∃ seen time, bald_fast_relink_rehash.unchanged c.check seen = ok (some time) := by
  unfold bald_fast_relink_inspect.repaired at run
  peel run with key named
  peel run with entry found
  peel run with archive kind
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · simp at run
  cases size : c.kind with
  | SizeChanged => simp [size] at run
  | SameSize =>
    simp only [size] at run
    peel run with big plain
    cases ParseRun.same plain
    simp only [Bool.false_eq_true,ite_false] at run
    peel run with b1 chosen
    peel run with seen kept
    peel run with flat joined
    peel run with time same
    pick run with found is
    subst is
    exact ⟨rfl,_,_,same⟩

/-- The patches and the repairs of these items, in order. -/
def patches {P : Type} (items : List (Inspected P)) : List P :=
  items.filterMap fun | .Patch p => some p | .Repair _ => none

def repairs {P : Type} (items : List (Inspected P)) : List bald_fast_relink_plan.CacheMtimeRepair :=
  items.filterMap fun | .Repair r => some r | .Patch _ => none

structure Collected {P : Type} (items : List (Inspected P)) (result : Inspection P) : Prop where
  repairs : result.repairs.val = repairs items
  patches : result.patch_files.val = patches items

omit [Calls σ] in
theorem collected_none {P : Type} {result : Inspection P} (run : Inspection.empty P = ok result) : Collected [] result := by
  cases ParseRun.same run
  exact ⟨rfl,rfl⟩

omit [Calls σ] in
theorem collected_push {P : Type} {items : List (Inspected P)} {result next : Inspection P} {item}
    (before : Collected items result) (run : result.push item = ok next) : Collected (items ++ [item]) next := by
  cases item with
  | Repair r =>
    peel run with v pushed
    cases ParseRun.same run
    have := PartialLoop.pushed _ pushed
    exact ⟨by simp [this,before.repairs,repairs],by simp [before.patches,patches]⟩
  | Patch p =>
    peel run with v pushed
    cases ParseRun.same run
    have := PartialLoop.pushed _ pushed
    exact ⟨by simp [before.repairs,repairs],by simp [this,before.patches,patches]⟩

omit [Foreign σ] [Calls σ] in
theorem next_taken {T : Type} {iter rest : alloc.vec.into_iter.IntoIter T} {o}
    (run : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (o,rest)) :
    (o = none ∧ iter.val = []) ∨ ∃ x, o = some x ∧ iter.val = x :: rest.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run <;> simp at run
  · exact .inl ⟨run.1.symm,‹_›⟩
  · obtain ⟨rfl,rfl⟩ := run
    exact .inr ⟨_,rfl,by simpa using ‹_›⟩

omit [Foreign σ] [Calls σ] in
theorem next_ended {T : Type} {iter rest : alloc.vec.into_iter.IntoIter T}
    (run : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none,rest)) : rest.val = iter.val := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run <;> cases ParseRun.same run
  rfl

omit [Foreign σ] [Calls σ] in
theorem slice_got {T : Type} {s : Slice T} {i : Std.Usize} {x} (run : Slice.index_usize s i = ok x) :
    s.val[i.val]? = some x := by
  unfold Slice.index_usize at run
  split at run
  · simp at run
  · rename_i y eq
    have : y = x := by simpa using run
    simpa [this] using eq

section turn
variable {T A P F G : Type} {early : core.ops.function.Fn F (Slice T) (alloc.vec.Vec A)}
  {one : core.ops.function.Fn G (T × A × Std.Usize) (core.result.Result (Inspected P × Std.U64) bald_fast_relink_plan.FastRelinkMiss)}

/-- `one` made this of the item, with something that `early` may have said of it. -/
def Made (one : core.ops.function.Fn G (T × A × Std.Usize)
    (core.result.Result (Inspected P × Std.U64) bald_fast_relink_plan.FastRelinkMiss)) (g : G) (Q : T → A → Prop)
    (t : T) (o : Inspected P) : Prop :=
  ∃ a n size, Q t a ∧ one.call g (t,a,n) = ok (.Ok (o,size))

/-- The first `next` items have been inspected. -/
def Done (one : core.ops.function.Fn G (T × A × Std.Usize)
    (core.result.Result (Inspected P × Std.U64) bald_fast_relink_plan.FastRelinkMiss)) (g : G) (Q : T → A → Prop)
    (items : Slice T) (next : Std.Usize) (result : Inspection P) : Prop :=
  next.val ≤ items.val.length ∧ ∃ outs, List.Forall₂ (Made one g Q) (items.val.take next.val) outs ∧ Collected outs result

omit [Calls σ] in
theorem some_turns {g : G} {Q : T → A → Prop} {items : Slice T} {iter most result rebuilt next b most' result' rebuilt' next' b' o b2}
    (first : Done one g Q items next result)
    (ahead : ∀ (i : Nat) a, iter.val[i]? = some a → ∃ t, items.val[next.val + i]? = some t ∧ Q t a)
    (run : bald_fast_relink_inspect.in_turn_loop0_loop0 one iter items most g result rebuilt next b =
      ok (most',result',rebuilt',next',b',o,b2)) :
    (o = none ∧ Done one g Q items next' result') ∨ ∃ r, o = some r ∧ ∀ x, r ≠ .Ok x := by
  unfold bald_fast_relink_inspect.in_turn_loop0_loop0 at run
  refine PartialLoop.returns
    (fun (iter,_,result,_,next,_) => Done one g Q items next result ∧
      ∀ (i : Nat) a, iter.val[i]? = some a → ∃ t, items.val[next.val + i]? = some t ∧ Q t a)
    (fun (_,result',_,next',_,o,_) => (o = none ∧ Done one g Q items next' result') ∨ ∃ r, o = some r ∧ ∀ x, r ≠ .Ok x)
    ?_ ⟨first,ahead⟩ run
  rintro ⟨iter,most,result,rebuilt,next,b⟩ r ⟨⟨fits,outs,made,all⟩,ahead⟩ step
  dsimp only at step ahead fits made all
  unfold bald_fast_relink_inspect.in_turn_loop0_loop0.body at step
  obtain ⟨⟨found,rest⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,_⟩ | ⟨a,rfl,front⟩ := next_taken taken
  · cases ParseRun.same step
    exact .inl ⟨rfl,fits,outs,made,all⟩
  dsimp only at step
  obtain ⟨t,here,good⟩ := ahead 0 a (by simp [front])
  peel step with t' indexed
  obtain rfl : t' = t := by exact Option.some.inj ((slice_got indexed).symm.trans here)
  peel step with answer asked
  peel step with flow going
  obtain ⟨⟨item,size⟩,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := ParseRun.branched.mp going
  case' inr =>
    dsimp only at step
    peel step with bad left
    cases ParseRun.same step
    refine .inr ⟨_,rfl,fun x eq => ?_⟩
    exact ParseRun.residual (eq ▸ left)
  dsimp only at step
  peel step with next1 more
  peel step with rebuilt1 total
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have moved : next1.val = next.val + 1 := by
    first
    | simpa using ParseRun.plus more
    | simpa using ParseRun.wrapped (m := items.len) more (by simp at inside ⊢; omega)
  have grown {result1} (pushed : result.push item = ok result1) : Done one g Q items next1 result1 ∧
      ∀ (i : Nat) a, rest.val[i]? = some a → ∃ t, items.val[next1.val + i]? = some t ∧ Q t a := by
    refine ⟨⟨by simp at inside; omega,outs ++ [item],?_,collected_push all pushed⟩,fun i x at_ => ?_⟩
    · rw [moved,List.take_add_one]
      simp only [Nat.add_zero] at here
      rw [here]
      exact List.rel_append made (.cons ⟨a,_,size,good,asked⟩ .nil)
    · obtain ⟨t,found,q⟩ := ahead (i+1) x (by simpa [front] using at_)
      exact ⟨t,by rw [moved,← found]; congr 1; omega,q⟩
  cases most with
  | none =>
    dsimp only at step
    peel step with result1 pushed
    cases ParseRun.same step
    exact grown pushed
  | some limit =>
    dsimp only at step
    obtain ⟨_,step⟩ | ⟨_,step⟩ := tested step
    · cases ParseRun.same step
      exact .inr ⟨_,rfl,by simp⟩
    · peel step with result1 pushed
      cases ParseRun.same step
      exact grown pushed

/-- Every item is inspected once and in order, whatever `early` knows of it. -/
theorem turns_known {f : F} {g : G} {Q : T → A → Prop} {items : Slice T} {most} {result : Inspection P}
    (known : ∀ (s : Slice T) (v : alloc.vec.Vec A), early.call f s = ok v → ∀ (i : Nat) a, v.val[i]? = some a → ∃ t, s.val[i]? = some t ∧ Q t a)
    (run : bald_fast_relink_inspect.in_turn early one items most f g = ok (.Ok result)) :
    ∃ outs, List.Forall₂ (Made one g Q) items.val outs ∧ Collected outs result := by
  unfold bald_fast_relink_inspect.in_turn at run
  peel run with start empty
  unfold bald_fast_relink_inspect.in_turn_loop0 at run
  refine PartialLoop.returns (fun (_,result,_,next,_) => Done one g Q items next result)
    (fun r => ∀ result, r = .Ok result → ∃ outs, List.Forall₂ (Made one g Q) items.val outs ∧ Collected outs result)
    ?_ ⟨by simp,[],by simp,collected_none empty⟩ run result rfl
  rintro ⟨most,result,rebuilt,next,b⟩ r done step
  dsimp only at step done
  unfold bald_fast_relink_inspect.in_turn_loop0.body at step
  dsimp only at step
  obtain ⟨more,step⟩ | ⟨over,step⟩ := tested step
  case' inr =>
    cases ParseRun.same step
    rintro _ ⟨⟩
    obtain ⟨fits,outs,made,all⟩ := done
    rw [List.take_of_length_le (by simpa [Slice.len] using over)] at made
    exact ⟨outs,made,all⟩
  peel step with far reach
  peel step with stop least
  peel step with s cut
  peel step with v asked
  peel step with iter same
  cases ParseRun.same same
  obtain ⟨⟨most1,result1,rebuilt1,next1,b1,o,b2⟩,inner,step⟩ := ParseRun.bind_ok.mp step
  have part : ∀ (i : Nat) t, s.val[i]? = some t → items.val[next.val + i]? = some t := by
    intro i t at_
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeUsizeSlice.index] at cut
    split at cut
    · have := ParseRun.same cut
      rw [← this] at at_
      simp only [Slice.from_val,List.slice] at at_
      have inside := (List.getElem?_eq_some_iff.mp at_).1
      simp only [List.length_take,List.length_drop] at inside
      rwa [List.getElem?_take_of_lt (by omega),List.getElem?_drop] at at_
    · simp at cut
  have ready : ∀ (i : Nat) a, v.val[i]? = some a → ∃ t, items.val[next.val + i]? = some t ∧ Q t a := fun i a at_ => by
    obtain ⟨t,here,q⟩ := known s v asked i a at_
    exact ⟨t,part i t here,q⟩
  obtain ⟨rfl,done⟩ | ⟨bad,rfl,no⟩ := some_turns done ready inner
  · cases ParseRun.same step
    exact done
  · cases b2 <;> (cases ParseRun.same step; exact fun x eq => absurd eq (no x))

end turn
/-! The other routes, and what is known before an item's turn. -/

abbrev Read := Bytes × Time × Option Std.U64

/-- The candidates that are still to be read. -/
def unread {R : Type} (some_ : List Candidate) (same : List (Option R)) : List Candidate :=
  ((some_.zip same).filter fun pair => pair.2.isNone).map (·.1)

/-- What the parallel loops return if they return: one answer for each item, in order. Aeneas does not
translate these, because `map_par` gives each task a `Par` of its own. -/
structure InOrder (σ : Type) [Foreign σ] [Calls σ] : Prop where
  every : ∀ {T R F : Type} {one : core.ops.function.Fn F (bald_par.Par × T) (core.result.Result R bald_fast_relink_plan.FastRelinkMiss)}
      {par} {items : Slice T} {parallel f} {v : alloc.vec.Vec R},
    bald_fast_relink_inspect.every one par items parallel f = ok (.Ok v) →
    List.Forall₂ (fun x y => ∃ par, one.call f (par,x) = ok (.Ok y)) items.val v.val
  repairs : ∀ {par loaded some_ parallel v}, bald_fast_relink_inspect.repairs par loaded some_ parallel = ok v →
    List.Forall₂ (fun c o => bald_fast_relink_inspect.repaired loaded c false = ok o) some_.val v.val
  /-- Nothing is read where that is not worth a task each. -/
  read : ∀ {par some_ same limit parallel v}, bald_fast_relink_inspect.read_rest par some_ same limit parallel = ok v →
    v.val = [] ∨ List.Forall₂ (fun c o => ∃ par, bald_fast_relink_inspect.read_hashed par c limit = ok o)
      (unread some_.val same.val) v.val
  probed : ∀ {par loaded candidates limit parallel v},
    bald_fast_relink_inspect.probe_renamed par loaded candidates limit parallel = ok (some v) →
    List.Forall₂ (fun c o => ∃ par, bald_fast_relink_inspect.probe par loaded c limit = ok (some o)) candidates.val v.val
  patched : ∀ {P : Type} {par candidates changed} {build : Build P} {parallel v},
    bald_fast_relink_inspect.patch_renamed par candidates changed build parallel = ok (.Ok v) →
    List.Forall₂ (fun item patch => ∃ par c, candidates.val[item.1.val]? = some c ∧
      build.patch par c.check item.2.1 item.2.2.1 item.2.2.2 = ok (.Ok patch)) changed.val v.val

theorem read_known {par c limit read} (run : bald_fast_relink_inspect.read_hashed par c limit = ok (some read)) :
    Fresh c.check read := by
  unfold bald_fast_relink_inspect.read_hashed at run
  peel run with past over
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · simp at run
  peel run with found look
  pick run with pair is
  subst is
  obtain ⟨data,time⟩ := pair
  peel run with hash hashing
  replace run : ok (some (data,time,some hash)) = ok (some read) := by
    split at run
    · exact run
    · peel run with _bytes _view
      peel run with _u _added
      exact run
  cases ParseRun.same run
  exact ⟨⟨_,_,_,look⟩,fun h eq => by cases eq; exact ⟨_,_,hashing⟩⟩

/-- What is known of a candidate before its turn is true. -/
def Early (c : Candidate) : Ahead bald_fast_relink_plan.CacheMtimeRepair Read → Prop
  | .Same _ => c.kind = .SameSize ∧ ∃ seen time, bald_fast_relink_rehash.unchanged c.check seen = ok (some time)
  | .Read read => Fresh c.check read
  | .Unread => True

theorem matched_known {some_ : List Candidate} {same : alloc.vec.Vec (Option bald_fast_relink_plan.CacheMtimeRepair)}
    {read : alloc.vec.Vec (Option Read)} {v}
    (repairs : List.Forall₂ (fun c o => ∀ r, o = some r → Early c (.Same r)) some_ same.val)
    (reads : read.val = [] ∨ List.Forall₂ (fun c o => ∀ r, o = some r → Fresh c.check r) (unread some_ same.val) read.val)
    (run : bald_fast_relink_inspect.matched same read = ok v) : List.Forall₂ Early some_ v.val := by
  unfold bald_fast_relink_inspect.matched at run
  peel run with rest one
  cases ParseRun.same one
  peel run with iter two
  cases ParseRun.same two
  unfold bald_fast_relink_inspect.matched_loop at run
  refine PartialLoop.returns (fun (iter,read,ahead) => ∃ past left, some_ = past ++ left ∧ List.Forall₂ Early past ahead.val ∧
      List.Forall₂ (fun c o => ∀ r, o = some r → Early c (.Same r)) left iter.val ∧
      (read.val = [] ∨ List.Forall₂ (fun c o => ∀ r, o = some r → Fresh c.check r) (unread left iter.val) read.val))
    (fun v => List.Forall₂ Early some_ v.val) ?_ ⟨[],some_,rfl,by simp [alloc.vec.Vec.with_capacity],repairs,reads⟩ run
  rintro ⟨iter,read,ahead⟩ r ⟨past,left,rfl,seen,repairs,reads⟩ step
  unfold bald_fast_relink_inspect.matched_loop.body at step
  obtain ⟨⟨found,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,front⟩ | ⟨o,rfl,front⟩ := next_taken taken
  · cases ParseRun.same step
    rw [front] at repairs
    cases repairs
    simpa using seen
  rw [front] at repairs reads
  obtain ⟨c,left,first,tail,rfl⟩ := List.forall₂_cons_right_iff.mp repairs
  obtain ⟨⟨read1,a⟩,chosen,step⟩ := ParseRun.bind_ok.mp step
  peel step with ahead1 pushed
  cases ParseRun.same step
  have grown := PartialLoop.pushed _ pushed
  suffices good : Early c a ∧ (read1.val = [] ∨
      List.Forall₂ (fun c o => ∀ r, o = some r → Fresh c.check r) (unread left iter1.val) read1.val) from
    ⟨past ++ [c],left,by simp,by rw [grown]; exact List.rel_append seen (.cons good.1 .nil),tail,good.2⟩
  cases o with
  | some repair =>
    cases ParseRun.same chosen
    exact ⟨first _ rfl,by simpa [unread] using reads⟩
  | none =>
    obtain ⟨⟨o1,read2⟩,took,chosen⟩ := ParseRun.bind_ok.mp chosen
    peel chosen with o2 flat
    peel chosen with a1 made
    cases ParseRun.same chosen
    cases ParseRun.same flat
    obtain ⟨rfl,gone⟩ | ⟨d,rfl,head⟩ := next_taken took
    · cases ParseRun.same made
      exact ⟨trivial,.inl ((next_ended took).trans gone)⟩
    · obtain empty | reads := reads
      · simp [empty] at head
      rw [head] at reads
      simp only [unread,List.zip_cons_cons,List.filter_cons,Option.isNone_none,ite_true,List.map_cons] at reads
      cases reads with
      | cons one rest =>
        refine ⟨?_,.inr rest⟩
        cases d with
        | none =>
          cases ParseRun.same made
          trivial
        | some read =>
          cases ParseRun.same made
          exact one _ rfl

variable (order : InOrder σ)
include order

theorem ahead_known {par loaded some_ limit parallel v}
    (run : bald_fast_relink_inspect.ahead par loaded some_ limit parallel = ok v) : List.Forall₂ Early some_.val v.val := by
  unfold bald_fast_relink_inspect.ahead at run
  peel run with same repairing
  peel run with read reading
  refine matched_known ((order.repairs repairing).imp fun c o h r eq => ?_) ?_ run
  · subst eq
    exact repaired_known h
  · refine (order.read reading).imp_right fun all => ?_
    have deref : (alloc.vec.Vec.deref same).val = same.val := by simp [alloc.vec.Vec.deref]
    rw [deref] at all
    refine all.imp fun c o one r eq => ?_
    obtain ⟨_,h⟩ := one
    subst eq
    exact read_known h

/-- What an inspection returned holds for every candidate. -/
def Known {P : Type} (closed : Bool) (build : Build P) (candidates : Slice Candidate) (result : Inspection P) : Prop :=
  ∃ outs, List.Forall₂ (Settled closed build) candidates.val outs ∧ Collected outs result

omit order in
theorem next_known {P : Type} {par loaded c turn limit found} {build : Build P} {item} (early : Early c found)
    (run : bald_fast_relink_inspect.inspect_next par loaded c turn limit build found = ok (.Ok item)) :
    Settled limit.null_only build c item := by
  unfold bald_fast_relink_inspect.inspect_next at run
  cases found with
  | Same repair =>
    cases ParseRun.same run
    obtain ⟨kind,_,_,same⟩ := early
    exact .streamed kind same
  | Read read =>
    dsimp only at run
    peel run with policy made
    peel run with may decided
    exact candidate_settled (fun r eq => by cases eq; exact early) run
  | Unread =>
    dsimp only at run
    peel run with policy made
    peel run with may decided
    exact candidate_settled (fun r eq => by cases eq) run

omit order in
theorem one_known {P : Type} {par loaded c count stable reads} {build : Build P} {item}
    (run : bald_fast_relink_inspect.inspect_one par loaded c count stable reads build = ok (.Ok item)) :
    Settled reads.null_only build c item := by
  unfold bald_fast_relink_inspect.inspect_one at run
  peel run with same repairing
  cases same with
  | some repair =>
    cases ParseRun.same run
    obtain ⟨kind,_,_,same⟩ := repaired_known repairing
    exact .streamed kind same
  | none =>
    peel run with seen chosen
    exact candidate_settled (fun r eq => by cases eq) run

theorem serial_known {P : Type} {par loaded candidates limit parallel} {build : Build P} {result}
    (run : bald_fast_relink_inspect.inspect_serial par loaded candidates limit build parallel = ok (.Ok result)) :
    Known limit.null_only build candidates result := by
  unfold bald_fast_relink_inspect.inspect_serial at run
  peel run with weighed large
  obtain ⟨outs,made,all⟩ := turns_known (Q := Early) (fun s v asked i a at_ => by
    have known := ahead_known order asked
    obtain ⟨inside,eq⟩ := List.getElem?_eq_some_iff.mp at_
    have fits : i < s.val.length := by rw [known.length_eq]; exact inside
    exact ⟨_,List.getElem?_eq_getElem fits,eq ▸ known.get fits inside⟩) run
  refine ⟨outs,made.imp fun c item one => ?_,all⟩
  obtain ⟨found,n,size,early,run⟩ := one
  obtain ⟨answer,asked,run⟩ := ParseRun.bind_ok.mp run
  pass run with val is
  subst is
  peel run with bytes sized
  have known := next_known early asked
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · cases ParseRun.same run
    exact known
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · peel run with one single
    peel run with cost weighing
    cases ParseRun.same run
    exact known
  · cases ParseRun.same run
    exact known

omit order in
theorem chained {P : Type} {first rest : alloc.vec.Vec (Inspected P)} {iter} {start result : Inspection P}
    (made : core.iter.traits.iterator.Iterator.chain.default (core.iter.traits.iterator.IteratorVecIntoIter (Inspected P))
      (core.iter.traits.collect.IntoIteratorVec (Inspected P)) first rest = ok iter)
    (empty : Collected [] start) (run : bald_fast_relink_inspect.inspect_batch_loop iter start = ok result) :
    Collected (first.val ++ rest.val) result := by
  obtain ⟨b,into,made⟩ := ParseRun.bind_ok.mp made
  cases ParseRun.same into
  cases ParseRun.same made
  unfold bald_fast_relink_inspect.inspect_batch_loop at run
  refine PartialLoop.returns (fun (iter,result) => ∃ past, Collected past result ∧
      first.val ++ rest.val = past ++ ((iter.first.map (·.val)).getD [] ++ iter.second.val))
    (fun result => Collected (first.val ++ rest.val) result) ?_ ⟨[],empty,by simp; rfl⟩ run
  rintro ⟨⟨one,two⟩,result⟩ r ⟨past,all,whole⟩ step
  unfold bald_fast_relink_inspect.inspect_batch_loop.body at step
  obtain ⟨⟨o,iter1⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  have front : (o = none ∧ first.val ++ rest.val = past) ∨
      ∃ x, o = some x ∧ first.val ++ rest.val = past ++ (x :: ((iter1.first.map (·.val)).getD [] ++ iter1.second.val)) := by
    have second {iter1 o} (got : (do
        let (y,b) ← alloc.vec.into_iter.IteratorIntoIter.next two
        ok (y,(⟨none,b⟩ : core.iter.adapters.chain.Chain (alloc.vec.into_iter.IntoIter (Inspected P)) (alloc.vec.into_iter.IntoIter (Inspected P))))) = ok (o,iter1))
        (gone : first.val ++ rest.val = past ++ two.val) : (o = none ∧ first.val ++ rest.val = past) ∨
        ∃ x, o = some x ∧ first.val ++ rest.val = past ++ (x :: ((iter1.first.map (·.val)).getD [] ++ iter1.second.val)) := by
      obtain ⟨⟨y,b⟩,took,got⟩ := ParseRun.bind_ok.mp got
      cases ParseRun.same got
      obtain ⟨rfl,none_⟩ | ⟨x,rfl,head⟩ := next_taken took
      · exact .inl ⟨rfl,by simpa [none_] using gone⟩
      · exact .inr ⟨x,rfl,by simpa [head] using gone⟩
    cases one with
    | none => exact second taken (by simpa using whole)
    | some a =>
      obtain ⟨⟨x,a1⟩,took,taken⟩ := ParseRun.bind_ok.mp taken
      obtain ⟨rfl,none_⟩ | ⟨x,rfl,head⟩ := next_taken took
      · exact second taken (by simpa [none_] using whole)
      · cases ParseRun.same taken
        exact .inr ⟨x,rfl,by simpa [head] using whole⟩
  obtain ⟨rfl,done⟩ | ⟨x,rfl,more⟩ := front
  · cases ParseRun.same step
    exact done ▸ all
  · peel step with next pushed
    cases ParseRun.same step
    exact ⟨past ++ [x],collected_push all pushed,by simpa using more⟩

theorem batch_known {P : Type} {par loaded candidates limit parallel} {build : Build P} {result}
    (run : bald_fast_relink_inspect.inspect_batch par loaded candidates limit build parallel = ok (.Ok result)) :
    Known limit.null_only build candidates result := by
  unfold bald_fast_relink_inspect.inspect_batch at run
  peel run with policy made
  peel run with stable decided
  peel run with front sampled
  peel run with s cut
  peel run with r asked
  pass run with first is
  subst is
  peel run with enable all_
  peel run with mapping stored
  peel run with s1 cut1
  peel run with r1 asked1
  pass run with rest is
  subst is
  peel run with start empty
  peel run with ii same
  cases ParseRun.same same
  peel run with iter joined
  peel run with whole looped
  cases ParseRun.same run
  have one := order.every asked
  have two := order.every asked1
  refine ⟨first.val ++ rest.val,?_,chained joined (collected_none empty) looped⟩
  have split_ : candidates.val = s.val ++ s1.val := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index] at cut1
    split at cut
    · split at cut1
      · rw [← ParseRun.same cut,← (show candidates.drop front = s1 by simpa using cut1)]
        simp [Slice.drop,List.slice]
      · exact absurd ‹front.val ≤ candidates.length› ‹¬front.val ≤ candidates.length›
    · simp at cut
  rw [split_]
  refine List.rel_append (one.imp fun c item run => ?_) (two.imp fun c item run => ?_)
  · obtain ⟨par,run⟩ := run
    exact one_known run
  · obtain ⟨par,run⟩ := run
    obtain ⟨b,loads,run⟩ := ParseRun.bind_ok.mp run
    peel run with r took
    pass run with val is
    subst is
    have known := one_known took
    suffices val = item from this ▸ known
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    · peel run with repair which
      obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
      · peel run with _u stored
        simpa using run
      · simpa using run
    · simpa using run

/-- The candidates that changed, with their places from `n` on. -/
def placed {R C : Type} : Nat → List (Probed R C) → List (Nat × C)
  | _, [] => []
  | n, .Same _ :: rest => placed (n+1) rest
  | n, .Changed c :: rest => (n,c) :: placed (n+1) rest

def sames {R C : Type} (probed : List (Probed R C)) : List R :=
  probed.filterMap fun | .Same r => some r | .Changed _ => none

omit [Foreign σ] [Calls σ] order in
theorem placed_append {R C : Type} : ∀ (xs ys : List (Probed R C)) (n : Nat),
    placed n (xs ++ ys) = placed n xs ++ placed (n + xs.length) ys
  | [], _, _ => rfl
  | .Same _ :: xs, ys, n => by
    simp only [List.cons_append,placed,placed_append xs ys (n+1),List.length_cons]
    congr 2; omega
  | .Changed _ :: xs, ys, n => by
    simp only [List.cons_append,placed,placed_append xs ys (n+1),List.length_cons]
    congr 3; omega

omit order [Calls σ] in
/-- `sorted` keeps every candidate, in one list or in the other with its place. -/
theorem sorted_known {R C : Type} {probed : alloc.vec.Vec (Probed R C)} {same changed}
    (run : bald_fast_relink_inspect.sorted probed = ok (same,changed)) :
    same.val = sames probed.val ∧ changed.val.map (fun item => (item.1.val,item.2)) = placed 0 probed.val := by
  unfold bald_fast_relink_inspect.sorted at run
  peel run with iter one
  cases ParseRun.same one
  unfold bald_fast_relink_inspect.sorted_loop at run
  refine PartialLoop.returns (fun (iter,same,changed) => ∃ past, probed.val = past ++ iter.val ∧
      past.length = same.val.length + changed.val.length ∧ same.val = sames past ∧
      changed.val.map (fun item => (item.1.val,item.2)) = placed 0 past)
    (fun (same,changed) => same.val = sames probed.val ∧
      changed.val.map (fun item => (item.1.val,item.2)) = placed 0 probed.val)
    ?_ ⟨[],rfl,by simp,by simp [sames],by simp [placed]⟩ run
  rintro ⟨iter,same,changed⟩ r ⟨past,whole,count,kept,given⟩ step
  unfold bald_fast_relink_inspect.sorted_loop.body at step
  obtain ⟨⟨o,rest⟩,taken,step⟩ := ParseRun.bind_ok.mp step
  obtain ⟨rfl,front⟩ | ⟨x,rfl,front⟩ := next_taken taken
  · cases ParseRun.same step
    rw [front,List.append_nil] at whole
    rw [whole]
    exact ⟨kept,given⟩
  cases x with
  | Same repair =>
    peel step with same1 pushed
    cases ParseRun.same step
    have grown := PartialLoop.pushed _ pushed
    exact ⟨past ++ [.Same repair],by simp [whole,front],by simp [grown,count]; omega,by simp [grown,kept,sames],
      by simp [given,placed_append,placed]⟩
  | Changed read =>
    peel step with place total
    peel step with changed1 pushed
    cases ParseRun.same step
    have grown := PartialLoop.pushed _ pushed
    have at_ : place.val = past.length := by
      have fits := congrArg List.length whole
      simp only [front,List.length_append,List.length_cons] at fits
      rw [count]
      first
      | simpa using ParseRun.plus total
      | simpa using ParseRun.wrapped (m := probed.len) total (by simp; omega)
    exact ⟨past ++ [.Changed read],by simp [whole,front],by simp [grown,count]; omega,by simp [kept,sames],
      by simp [grown,given,placed_append,placed,at_]⟩

/-- What probing a renamed candidate found. -/
def Tested {P : Type} (closed : Bool) (build : Build P) (c : Candidate) :
    Probed bald_fast_relink_plan.CacheMtimeRepair (Bytes × Std.U64 × Time) → Prop
  | .Same repair => Settled closed build c (.Repair repair)
  | .Changed (data,hash,_) => Got c.check data ∧ Hashes c.check data hash

omit order in
theorem probe_known {P : Type} {closed} {build : Build P} {par loaded c limit found}
    (run : bald_fast_relink_inspect.probe par loaded c limit = ok (some found)) : Tested closed build c found := by
  unfold bald_fast_relink_inspect.probe at run
  peel run with same repairing
  cases same with
  | some repair =>
    cases ParseRun.same run
    obtain ⟨kind,_,_,same⟩ := repaired_known repairing
    exact .streamed kind same
  | none =>
    dsimp only at run
    peel run with look reading
    pick run with pair is
    subst is
    obtain ⟨data,time⟩ := pair
    peel run with bytes view
    peel run with fits checked
    obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    peel run with hash hashing
    peel run with _u noted
    peel run with len width
    peel run with verdict judged
    peel run with repair made
    peel run with p told
    cases ParseRun.same run
    have got : Got c.check data := ⟨_,_,_,reading⟩
    cases repair with
    | none =>
      cases ParseRun.same told
      exact ⟨got,_,_,hashing⟩
    | some repair =>
      cases ParseRun.same told
      cases verdict with
      | Changed => simp [bald_fast_relink_inspect.repaired_if] at made
      | Moving => simp [bald_fast_relink_inspect.repaired_if] at made
      | Recorded =>
        obtain ⟨kind,size,same⟩ := recorded judged
        refine .hashed kind got view ?_ ⟨_,_,same ▸ hashing⟩
        have := ParseRun.widened64 bytes.len
        rw [← size,← ParseRun.same width,this]
        simp

omit order in
private theorem merged {P : Type} {closed} {build : Build P} {all : List Candidate} :
    ∀ {cs ps n} {made : List P}, List.Forall₂ (Tested closed build) cs ps → (∀ k, all[n+k]? = cs[k]?) →
      (closed = true → placed n ps = []) →
      List.Forall₂ (fun item patch => ∃ par c, all[item.1]? = some c ∧
        build.patch par c.check item.2.1 item.2.2.1 item.2.2.2 = ok (.Ok patch)) (placed n ps) made →
      ∃ outs, List.Forall₂ (Settled closed build) cs outs ∧ repairs outs = sames ps ∧ patches outs = made
  | [], [], n, made, _, _, _, built => by
    cases built
    exact ⟨[],.nil,rfl,rfl⟩
  | c :: cs, .Same repair :: ps, n, made, .cons one rest, places, free, built => by
    obtain ⟨outs,known,kept,given⟩ := merged (n := n+1) rest
      (fun k => by have := places (k+1); rw [List.getElem?_cons_succ] at this; rw [← this]; congr 1; omega) free built
    exact ⟨.Repair repair :: outs,.cons one known,by simpa [repairs,sames] using kept,by simpa [patches] using given⟩
  | c :: cs, .Changed (data,hash,time) :: ps, n, _, .cons one rest, places, free, .cons (l₂ := made) built more => by
    have open_ : closed = false := by
      cases closed
      · rfl
      · simp [placed] at free
    obtain ⟨outs,known,kept,given⟩ := merged (n := n+1) rest
      (fun k => by have := places (k+1); rw [List.getElem?_cons_succ] at this; rw [← this]; congr 1; omega)
      (by simp [open_]) more
    obtain ⟨par,c',here,built⟩ := built
    have := places 0
    simp only [Nat.add_zero,List.getElem?_cons_zero] at this here
    cases this.symm.trans here
    exact ⟨.Patch _ :: outs,.cons (.patched open_ one.1 one.2 built) known,by simpa [repairs,sames] using kept,by simpa [patches] using given⟩

theorem renamed_known {P : Type} {par loaded candidates limit parallel} {build : Build P} {result}
    (run : bald_fast_relink_inspect.inspect_bulk_rename par loaded candidates limit build parallel = ok (.Ok result)) :
    Known limit.null_only build candidates result := by
  unfold bald_fast_relink_inspect.inspect_bulk_rename at run
  peel run with found probing
  peel run with r supplied
  pass run with probed is
  subst is
  cases ParseRun.supplied supplied
  obtain ⟨⟨same,changed⟩,sorting,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨kept,given⟩ := sorted_known sorting
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · simp at run
  have finish {result r1} (free : limit.null_only = true → changed.val = [])
      (building : bald_fast_relink_inspect.patch_renamed par candidates changed build parallel = ok (.Ok r1))
      (is : result = ⟨same,r1⟩) : Known limit.null_only build candidates result := by
    subst is
    have built := order.patched building
    obtain ⟨outs,known,one,two⟩ := merged (closed := limit.null_only) (build := build) (all := candidates.val) (n := 0) (made := r1.val)
      ((order.probed probing).imp fun c o ⟨_,h⟩ => probe_known h) (by simp)
      (fun yes => by rw [← given,free yes]; rfl) (by rw [← given,List.forall₂_map_left_iff]; exact built)
    exact ⟨outs,known,⟨by rw [one,kept],two.symm⟩⟩
  obtain ⟨_,run⟩ | ⟨open_,run⟩ := tested run
  · peel run with none_ looked
    obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
    case' inr => simp at run
    peel run with r1 building
    pass run with made is
    subst is
    cases ParseRun.same run
    refine finish (fun _ => ?_) building rfl
    subst yes
    simpa [alloc.vec.Vec.is_empty] using looked
  · peel run with r1 building
    pass run with made is
    subst is
    cases ParseRun.same run
    exact finish (fun yes => absurd yes open_) building rfl

/-- Whatever route it takes, an inspection that returns a result has settled every candidate. -/
theorem inspected {P : Type} {par loaded candidates count renamed limit} {build : Build P} {result}
    (run : bald_fast_relink_inspect.inspect par loaded candidates count renamed limit build = ok (.Ok result)) :
    Known limit.null_only build candidates result := by
  unfold bald_fast_relink_inspect.inspect at run
  peel run with empty looked
  obtain ⟨yes,run⟩ | ⟨_,run⟩ := tested run
  · subst yes
    peel run with start made
    cases ParseRun.same run
    have : candidates.val = [] := by simpa [core.slice.Slice.is_empty] using looked
    exact ⟨[],by rw [this]; exact .nil,collected_none made⟩
  peel run with parallel pool
  peel run with r allowed
  pass run with _v is
  subst is
  peel run with backend chosen
  peel run with policy made
  peel run with route routed
  cases route with
  | Serial => exact serial_known order run
  | Parallel => exact batch_known order run
  | BulkRename => exact renamed_known order run

#print axioms sorted_known
#print axioms inspected
end RelinkInspect
end bald_fast_relink_cache
