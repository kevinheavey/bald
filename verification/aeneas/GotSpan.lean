import GotStores
import NumberedAll

/-! A GOT where the loader fills each word with the distance of a variable from the thread pointer. `got::write` in `bald-output-content-tables` asks for such a table (`thread_offset_span`)
and then writes nothing. That is right: `stored` has no number for any of these words. -/
open Aeneas Aeneas.Std Result bald_output_content_tables bald_output_content_tables.bald_got_key bald_output_content_tables.bald_got_types
open PartialLoop (bound)
open ParseRun (same)
namespace GotSpan
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {T : Type} {inst : core.ops.function.Fn T GotTarget Bool} {loads : T}

omit [Calls σ] in
theorem tested {first : Std.U64} {table : GotTable (σ := σ)} {n : Std.Usize} {e : GotEntry} {o : Std.U64} {b q}
    (run : (GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool inst).call_mut (loads,first,table) (n,(e,o)) = ok (b,q)) :
    q = (loads,first,table) ∧ (b = true → ∃ t, e = .TpOff t ∧ inst.call loads t = ok true) := by
  unfold GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool
    GotTable.thread_offset_span.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairGotEntryU64Bool.call_mut at run
  cases e
  case TpOff t =>
    obtain ⟨yes,all,run⟩ := bound run
    obtain ⟨asked,ask,all⟩ := bound all
    cases asked with
    | false =>
      cases same all
      cases same run
      exact ⟨rfl,nofun⟩
    | true =>
      cases same all
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      cases same run
      exact ⟨rfl,fun _ => ⟨t,rfl,ask⟩⟩
  all_goals
    obtain ⟨_,no,run⟩ := bound run
    cases same no
    cases same run
    exact ⟨rfl,nofun⟩

omit [Calls σ] in
/-- **If Bald finds such a table, it covers all entries**, and the loader fills each. -/
theorem span_says {table : GotTable (σ := σ)} {first : Std.U64} {count : Std.Usize} (run : table.thread_offset_span inst loads = ok (some (first,count))) :
    count.val = table.entries.val.length ∧ ∀ e ∈ table.entries.val, ∃ t, e.1 = .TpOff t ∧ inst.call loads t = ok true := by
  unfold GotTable.thread_offset_span at run
  obtain ⟨o,_,run⟩ := bound run
  cases o with
  | none =>
    simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | some p =>
  obtain ⟨e0,start⟩ := p
  simp only [core.option.Try.branch,Aeneas.Std.bind_ok] at run
  obtain ⟨i,one,run⟩ := bound run
  cases same one
  obtain ⟨e,two,run⟩ := bound run
  cases same two
  obtain ⟨⟨b,r⟩,all,run⟩ := bound run
  cases b with
  | false => simp [core.bool.Bool.then_some] at run
  | true =>
  simp only [core.bool.Bool.then_some,ite_true] at run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (same run))
  refine ⟨by simp,fun x mem => ?_⟩
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨n,_,ran⟩ := NumberedAll.every (own := fun x b q run => (tested run).1) all j x (by simpa [alloc.vec.Vec.deref] using at_)
  exact (tested ran).2 rfl

/-- **So Bald leaves out no number**, if `loads` says yes only in a shared library and for variables of other files. -/
theorem span_left {s : GotStores.Slots σ} {first : Std.U64} {count : Std.Usize} (run : s.table.thread_offset_span inst loads = ok (some (first,count)))
    (right : ∀ t, inst.call loads t = ok true → s.module.shared = true ∨ GotStores.Is s .Bound t) : ∀ e ∈ s.table.entries.val, GotStores.Gives s e.1 none none := by
  intro e mem
  obtain ⟨t,kind,yes⟩ := (span_says run).2 e mem
  rw [kind]
  cases shared : s.module.shared with
  | true => exact GotStores.left (by simp [GotStores.Left,shared])
  | false =>
    have is := (right t yes).resolve_left (by simp [shared])
    refine GotStores.offset (entry := .TpOff t) (w := .Loaded .Thread 0#u64) trivial (by rfl) is shared ?_
    simp [words.Module.thread_offset]

#print axioms span_says
#print axioms span_left
end GotSpan
