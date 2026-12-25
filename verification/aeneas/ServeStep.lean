import AppendRows

/-! One step of the drain, on the Rust that ships. `serial_step` takes one entry of the queue. If
the entry wants no member, nothing changes. If `admits` refuses the member, only the claims change.
Otherwise the member's flag is set, its names are claimed and raised, and `append_rows` queues what
it needs. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace ServeStep
open DrainRun AppendRows
open SeedNeeds (Table Entry)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Claimed := bald_resolve_extract_chosen.Chosen (σ := σ)
abbrev Member := Slice Symbol × Slice bald_input_facts.member.GsymMeta × Slice (Option Name)

/-- The walk over the rows of a member. -/
abbrev range : core.iter.traits.iterator.Iterator (core.ops.range.Range Std.Usize) Std.Usize :=
  core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)

/-- What the step does with member `i` once it takes it. The queue grows only by what `append_rows`
adds, and `append_rows` sees the flag of the member set. In Rust it also sees the table `later`, with the names of the member
raised. The translation does not show that, because `raise_definitions` writes through atomics. -/
structure Takes (t later : Table) (m : M) (rename : R) (why : Bool) (q : Entry) (i : Std.Usize) (queue : alloc.vec.Vec Entry) (causes : Causes)
    (position : Std.Usize) (flags : Slice Bool) (admitted : Claimed (σ := σ)) (res : core.result.Result (Option Std.Usize) anyhow.Error) (after : Claimed (σ := σ)) (causes' : Causes)
    (queue' : alloc.vec.Vec Entry) (flags' : Slice Bool) : Prop where
  inside : i.val < flags.val.length
  flag : flags'.val = flags.val.set i.val true
  what : (members.call m i = ok none ∧ res = .Ok (some i) ∧ queue' = queue ∧ ∃ marks noted cause,
      bald_resolve_extract_chosen.Chosen.note_lld_pick { admitted with triggers := marks } t q i = ok noted ∧
      bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members noted t i m (queue.deref,causes.deref) position = ok (cause,after)) ∨
    ∃ s : Member, members.call m i = ok (some s) ∧ ∃ marks noted cause before claimed raised,
      bald_resolve_extract_chosen.Chosen.note_lld_pick { admitted with triggers := marks } t q i = ok noted ∧
      bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members noted t i m (queue.deref,causes.deref) position = ok (cause,before) ∧
      bald_resolve_extract_chosen.Chosen.claim_multi_names before t q i s = ok claimed ∧
      bald_resolve_extract_symbols.raise_definitions t s = ok raised ∧ match raised with
        | .Err _ => ∃ e, res = .Err e
        | .Ok _ => ∃ commons n r, n = core.cmp.impls.OrdUsize.min s.1.len s.2.2.len ∧ after = { claimed with shared_commons := commons } ∧
          bald_resolve_extract_symbols.append_rows false names range later after s { start := 0#usize, «end» := n } rename why i flags' queue causes =
            ok (r,causes',queue') ∧ match r with | .Ok _ => res = .Ok (some i) | .Err _ => ∃ e, res = .Err e

theorem set_flag {flags : Slice Bool} {i : Std.Usize} {old back} (h : Slice.index_mut_usize flags i = ok (old,back)) :
    i.val < flags.val.length ∧ (back true).val = flags.val.set i.val true := by
  unfold Slice.index_mut_usize at h
  obtain ⟨x,hx,h⟩ := bound h
  cases ok_inj h
  refine ⟨?_,by simp [Slice.set_val_eq]⟩
  unfold Slice.index_usize at hx
  split at hx
  · simp at hx
  · rename_i found
    exact (List.getElem?_eq_some_iff.1 found).1

private theorem filter_none {T P : Type} (inst : core.ops.function.FnOnce P T Bool) (p : P) :
    core.option.Option.filter inst none p = ok none := rfl
private theorem then_none {T U F : Type} (inst : core.ops.function.FnOnce F T (Option U)) (f : F) :
    core.option.Option.and_then inst none f = ok none := rfl

private theorem append_first (t : Table) (c : Claimed (σ := σ)) (s : Member) (rename : R) (why : Bool) (i : Std.Usize) (flags : Slice Bool)
    (queue : alloc.vec.Vec Entry) (causes : Causes) :
    bald_resolve_extract_walks.append false names none none t c s (rename,why) i flags (queue,causes) =
      bald_resolve_extract_symbols.append_references false names t c s rename why i flags queue causes := by
  delta bald_resolve_extract_walks.append
  obtain ⟨a,b,d⟩ := s
  simp only [filter_none,then_none,bind_ok]
  -- The kernel would unfold this function before it compares the arguments.
  generalize bald_resolve_extract_symbols.append_references (σ := σ) false names t c = g
  rfl

/-- Without the lists of LLD's order, `append` goes through all rows of the member. -/
theorem append_all {t : Table} {c : Claimed (σ := σ)} {s : Member} {rename : R} {why : Bool} {i : Std.Usize} {flags : Slice Bool}
    {queue : alloc.vec.Vec Entry} {causes : Causes} {y} (run : bald_resolve_extract_walks.append false names none none t c s (rename,why) i flags (queue,causes) = ok y) :
    ∃ n, n = core.cmp.impls.OrdUsize.min s.1.len s.2.2.len ∧
      bald_resolve_extract_symbols.append_rows false names range t c s { start := 0#usize, «end» := n } rename why i flags queue causes = ok y := by
  rw [append_first] at run
  obtain ⟨a,b,d⟩ := s
  unfold bald_resolve_extract_symbols.append_references at run
  replace run := bound run
  obtain ⟨n,hn,run⟩ := run
  exact ⟨n,(ok_inj hn).symm,run⟩

set_option maxHeartbeats 4000000 in
theorem step_exact {t : Table} {chosen : Claimed (σ := σ)} {m : M} {rename : R} {why : Bool} {queue : alloc.vec.Vec Entry} {causes : Causes} {flags : Slice Bool}
    {position : Std.Usize} {e : E} {q : Entry} {y} (at_ : queue.val[position.val]? = some q) (plain : q.upgrade_common = false)
    (run : bald_resolve_extract_drain.serial_step false members names extract t chosen m rename why queue causes flags position e none (none,none) = ok y) :
    ∃ w, q.wanted t flags = ok w ∧ match w with
      | none => y = (.Ok none,chosen,causes,queue,flags,e,none)
      | some i => ∃ b admitted, bald_resolve_extract_chosen.Chosen.admits chosen t q i = ok (b,admitted) ∧
          if b then ∃ res after causes' queue' flags' e', y = (res,after,causes',queue',flags',e',none) ∧
            Takes members names t t m rename why q i queue causes position flags admitted res after causes' queue' flags'
          else y = (.Ok none,admitted,causes,queue,flags,e,none) := by
  unfold bald_resolve_extract_drain.serial_step at run
  simp only [Bool.false_eq_true,ite_false,not_false_eq_true,ite_true] at run
  replace run := bound run
  obtain ⟨_,_,run⟩ := run
  replace run := bound run
  obtain ⟨q',hq,run⟩ := run
  have same : q' = q := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,Slice.index_usize] at hq
    split at hq
    · simp at hq
    · rename_i found
      have found : queue.val[position.val]? = _ := found
      rw [at_] at found
      exact ((Option.some.inj found).trans (ok_inj hq)).symm
  subst same
  clear hq
  obtain ⟨entry,member,fallback,upgrade,later,group,here,early,blocked,expression,late⟩ := q'
  cases plain
  simp only [Bool.false_eq_true,ite_false] at run
  replace run := bound run
  obtain ⟨w,wants,run⟩ := run
  refine ⟨w,wants,?_⟩
  cases w with
  | none => exact (ok_inj run).symm
  | some i =>
    replace run := bound run
    obtain ⟨⟨b,admitted⟩,admits,run⟩ := run
    refine ⟨b,admitted,admits,?_⟩
    cases b with
    | false => simpa using (ok_inj run).symm
    | true =>
      simp only [ite_true] at run ⊢
      replace run := bound run
      obtain ⟨⟨old,back⟩,hf,run⟩ := run
      obtain ⟨inside,flag⟩ := set_flag hf
      replace run := bound run
      obtain ⟨marks,_,run⟩ := run
      replace run := bound run
      obtain ⟨_,hp,run⟩ := run
      replace hp := bound hp
      obtain ⟨noted,note,hp⟩ := hp
      cases ok_inj hp
      replace run := bound run
      obtain ⟨⟨cause,before⟩,why_,run⟩ := run
      replace run := bound run
      obtain ⟨⟨_,e'⟩,_,run⟩ := run
      replace run := bound run
      obtain ⟨o,symbols,run⟩ := run
      cases o with
      | none => exact ⟨_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inl ⟨symbols,rfl,rfl,_,_,_,note,why_⟩⟩
      | some s =>
        replace run := bound run
        obtain ⟨listed,hl,run⟩ := run
        cases ok_inj hl
        replace run := bound run
        obtain ⟨references,hr,run⟩ := run
        cases ok_inj hr
        replace run := bound run
        obtain ⟨claimed,claims,run⟩ := run
        replace claims := bound claims
        obtain ⟨_,_,claims⟩ := claims
        replace claims := bound claims
        obtain ⟨_,inner,claims⟩ := claims
        replace inner := bound (show _ = ok _ from inner)
        obtain ⟨claimed',claim,inner⟩ := inner
        cases ok_inj inner
        have same : claimed = claimed' := (ok_inj claims).symm
        subst same
        clear claims inner
        replace run := bound run
        obtain ⟨raised,raise,run⟩ := run
        cases raised with
        | Err x =>
          replace run := bound run
          obtain ⟨cf,hc,run⟩ := run
          cases ok_inj hc
          replace run := bound run
          obtain ⟨r1,hr1,run⟩ := run
          replace hr1 := bound hr1
          obtain ⟨x',_,hr1⟩ := hr1
          cases ok_inj hr1
          exact ⟨_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,note,why_,claim,raise,_,rfl⟩⟩
        | Ok _ =>
          replace run := bound run
          obtain ⟨cf,hc,run⟩ := run
          cases ok_inj hc
          replace run := bound run
          obtain ⟨commons,_,run⟩ := run
          replace run := bound run
          obtain ⟨⟨r,causes',queue'⟩,app,run⟩ := run
          obtain ⟨n,hn,rows⟩ := append_all names app
          replace run := bound run
          obtain ⟨cf1,hc1,run⟩ := run
          cases r with
          | Ok u =>
            cases ok_inj hc1
            exact ⟨_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,note,why_,claim,raise,commons,n,_,hn,rfl,rows,rfl⟩⟩
          | Err x =>
            cases ok_inj hc1
            replace run := bound run
            obtain ⟨r2,hr2,run⟩ := run
            replace hr2 := bound hr2
            obtain ⟨x',_,hr2⟩ := hr2
            cases ok_inj hr2
            exact ⟨_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,note,why_,claim,raise,commons,n,_,hn,rfl,rows,_,rfl⟩⟩
end
#print axioms step_exact
end ServeStep
