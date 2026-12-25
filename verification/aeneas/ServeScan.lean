import ServeStep
import ScanRecord

/-! One step of the scan, on the Rust that ships. `serial_step` does what it does in the first drain, except that it
writes down each name of the member while it raises it, and claims the names of several archives there. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
namespace ServeScan
open DrainRun AppendRows ServeStep
open SeedNeeds (Table Entry)
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Names := bald_resolve_lazy_buffers.seen.DefinitionSet
abbrev writer : bald_resolve_extract_symbols.Record bald_resolve_extract_drain.OrderedRecord (Claimed (σ := σ)) Names :=
  bald_resolve_extract_drain.OrderedRecord.Insts.Bald_resolve_extract_symbolsRecord0ChosenDefinitionSet

section
variable {M R E : Type} (members : core.ops.function.Fn M Std.Usize (Option Member))
  (names : core.ops.function.Fn R (Slice Std.U8) (Option (Slice Std.U8)))
  (extract : core.ops.function.FnMut E (Std.Usize × Option (Slice Std.U8 × bald_resolve_extract_types.WhyReferrer)) Unit)

/-- What the step does with member `i` once it takes it, as `ServeStep.Takes`. `seen` has the names of the visit. -/
structure Takes (t later : Table) (m : M) (rename : R) (why : Bool) (q : Entry) (i : Std.Usize) (queue : alloc.vec.Vec Entry) (causes : Causes)
    (position : Std.Usize) (flags : Slice Bool) (admitted : Claimed (σ := σ)) (seen : Names) (res : core.result.Result (Option Std.Usize) anyhow.Error)
    (after : Claimed (σ := σ)) (causes' : Causes) (queue' : alloc.vec.Vec Entry) (flags' : Slice Bool) (seen' : Names) : Prop where
  inside : i.val < flags.val.length
  flag : flags'.val = flags.val.set i.val true
  what : (members.call m i = ok none ∧ res = .Ok (some i) ∧ queue' = queue) ∨
    ∃ s : Member, members.call m i = ok (some s) ∧ ∃ marks noted cause before archive claim raised recorded,
      bald_resolve_extract_chosen.Chosen.note_lld_pick { admitted with triggers := marks } t q i = ok noted ∧
      bald_resolve_extract_chosen.reasons.Chosen.extraction_cause members noted t i m (queue.deref,causes.deref) position = ok (cause,before) ∧
      t.order.archive_start i = ok archive ∧ bald_resolve_extract_chosen.Chosen.ordered_claim before t q i = ok claim ∧
      bald_resolve_extract_symbols.raise_and_record_definitions writer t s ⟨t.order,i,archive,claim⟩ before seen = ok (raised,recorded,seen') ∧ match raised with
        | .Err _ => ∃ e, res = .Err e
        | .Ok _ => ∃ commons n r, n = core.cmp.impls.OrdUsize.min s.1.len s.2.2.len ∧ after = { recorded with shared_commons := commons } ∧
          bald_resolve_extract_symbols.append_rows false names range later after s { start := 0#usize, «end» := n } rename why i flags' queue causes =
            ok (r,causes',queue') ∧ match r with | .Ok _ => res = .Ok (some i) | .Err _ => ∃ e, res = .Err e

set_option maxHeartbeats 4000000 in
theorem scan_exact {t : Table} {chosen : Claimed (σ := σ)} {m : M} {rename : R} {why : Bool} {queue : alloc.vec.Vec Entry} {causes : Causes} {flags : Slice Bool}
    {position : Std.Usize} {e : E} {q : Entry} {seen : Names} {y} (at_ : queue.val[position.val]? = some q) (plain : q.upgrade_common = false)
    (run : bald_resolve_extract_drain.serial_step false members names extract t chosen m rename why queue causes flags position e (some seen) (none,none) = ok y) :
    ∃ w, q.wanted t flags = ok w ∧ match w with
      | none => y = (.Ok none,chosen,causes,queue,flags,e,some seen)
      | some i => ∃ b admitted, bald_resolve_extract_chosen.Chosen.admits chosen t q i = ok (b,admitted) ∧
          if b then ∃ res after causes' queue' flags' e' seen', y = (res,after,causes',queue',flags',e',some seen') ∧
            Takes members names t t m rename why q i queue causes position flags admitted seen res after causes' queue' flags' seen'
          else y = (.Ok none,admitted,causes,queue,flags,e,some seen) := by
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
      | none => exact ⟨_,_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inl ⟨symbols,rfl,rfl⟩⟩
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
        cases ok_inj (show ok _ = ok _ from inner)
        have same : claimed = before := (ok_inj claims).symm
        subst same
        clear claims
        replace run := bound run
        obtain ⟨order,ho,run⟩ := run
        cases ok_inj (show ok t.order = ok order from ho)
        replace run := bound run
        obtain ⟨archive,starts,run⟩ := run
        replace run := bound run
        obtain ⟨claim,claims,run⟩ := run
        replace run := bound run
        obtain ⟨⟨raised,recorded,seen'⟩,raise,run⟩ := run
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
          exact ⟨_,_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,_,_,note,why_,starts,claims,raise,_,rfl⟩⟩
        | Ok _ =>
          replace run := bound run
          obtain ⟨cf,hc,run⟩ := run
          cases ok_inj hc
          replace run := bound run
          obtain ⟨final,hf,run⟩ := run
          replace hf := bound hf
          obtain ⟨commons,_,hf⟩ := hf
          cases ok_inj hf
          replace run := bound run
          obtain ⟨⟨r,causes',queue'⟩,app,run⟩ := run
          obtain ⟨n,hn,rows⟩ := append_all names app
          replace run := bound run
          obtain ⟨cf1,hc1,run⟩ := run
          cases r with
          | Ok u =>
            cases ok_inj hc1
            exact ⟨_,_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,_,_,note,why_,starts,claims,raise,commons,n,_,hn,rfl,rows,rfl⟩⟩
          | Err x =>
            cases ok_inj hc1
            replace run := bound run
            obtain ⟨r2,hr2,run⟩ := run
            replace hr2 := bound hr2
            obtain ⟨x',_,hr2⟩ := hr2
            cases ok_inj hr2
            exact ⟨_,_,_,_,_,_,_,(ok_inj run).symm,inside,flag,.inr ⟨s,symbols,marks,noted,cause,_,_,_,_,_,note,why_,starts,claims,raise,commons,n,_,hn,rfl,rows,_,rfl⟩⟩
end
#print axioms scan_exact
end ServeScan
