import ContentsHeader
import ReturnsNames

/-! Reading the header of a compressed section returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_decompress (Stream compressed_stream)
-- Only one overflow mode needs some of the tactics and hypotheses.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false

theorem be_returns {n off : Std.Usize} {r : bald_binary_read.FixedRecord n} (h : off.val + 8 ≤ n.val) :
    Returns (bald_binary_read.FixedRecord.u64_be off r) := by
  obtain ⟨_,run⟩ := u64_returns (r := r) h
  unfold bald_binary_read.FixedRecord.u64_le at run
  obtain ⟨a,run,_⟩ := bind_ok.mp run
  unfold bald_binary_read.FixedRecord.u64_be
  exact step ⟨a,run⟩ fun _ _ => value

theorem mark_returns {o : Option (bald_binary_read.FixedRecord 12#usize)} : Returns (core.option.Option.filter
    bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool o ()) := by
  cases o with
  | none => exact value
  | some fr =>
    unfold core.option.Option.filter
    refine step ?_ fun _ _ => value
    unfold bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool.call_once
    refine step ⟨_,rfl⟩ fun a whole => ?_
    refine step ?_ fun _ _ => ?_
    · simp only [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index]
      split
      · exact value
      · rename_i no; exact (no (by simp)).elim
    · unfold core.array.equality.SliceArray.eq
      refine either (fun _ => ?_) fun _ => value
      exact fact_all_returns (fun _ => ⟨_,rfl⟩) _

/-- A record that was found is as long as it should be. -/
theorem long_of {N : Std.Usize} {d : Slice Std.U8} {o fr} (cut : bald_binary_read.FixedRecord.at N d 0#usize = ok o) (is : o = some fr) : N.val ≤ d.val.length := by
  subst is
  have := (record_ok cut).1
  simpa using this

theorem context_some {T C : Type} {i : core.fmt.Display C} {o : Option T} {c r x}
    (h : core.option.Option.Insts.AnyhowContextTNever.context i o c = ok r) (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue x)) : o = some x := by
  obtain ⟨v,rfl,is⟩ | ⟨_,_,no⟩ := branched.mp go
  · cases is
    cases o with
    | none => simp [core.option.Option.Insts.AnyhowContextTNever.context] at h
    | some y => cases same h; rfl
  · cases no

theorem filter_some {o : Option (bald_binary_read.FixedRecord 12#usize)} {x}
    (h : core.option.Option.filter bald_input_decompress.compressed_stream.closure.Insts.CoreOpsFunctionFnOnceTupleShared2FixedRecord112Bool o () = ok (some x)) : o = some x := by
  cases o with
  | none => simp [core.option.Option.filter] at h
  | some y =>
    unfold core.option.Option.filter at h
    peel h with keep test
    have := same h
    split at this
    · exact this
    · cases this

theorem taken_returns {x : Shdr} {legacy : Bool} (form : (x.sh_flags &&& 0x800#u64 != 0#u64) = true ∨ legacy = true) {y : Std.U64}
    (cut : lift (x.sh_flags &&& 0x800#u64) = ok y) : Returns (massert ((y != 0#u64 || legacy) = true)) := by
  cases same cut
  unfold massert
  rw [ite_eq_left (by rw [Bool.or_eq_true]; exact form)]
  exact value

local macro_rules | `(tactic| called) => `(tactic| exact mark_returns)
local macro_rules | `(tactic| called) => `(tactic| exact taken_returns ‹_› ‹_›)
local macro_rules | `(tactic| called) => `(tactic| (refine be_returns ?_; simp))
local macro_rules | `(tactic| called) => `(tactic| exact rest_returns (long_of ‹_› (context_some ‹_› ‹_›)))
local macro_rules | `(tactic| called) => `(tactic| exact rest_returns (long_of ‹_› (filter_some ‹_›)))

theorem stream_returns {raw : Slice Std.U8} {x : Shdr} {legacy elf32 lld}
    (form : (x.sh_flags &&& 0x800#u64 != 0#u64) = true ∨ legacy = true) : Returns (compressed_stream raw x legacy elf32 lld) := by
  unfold compressed_stream
  refine either (fun _ => by through) fun _ => ?_
  refine step ⟨_,compressed_flag⟩ fun i mask => ?_
  cases same (compressed_flag.symm.trans mask)
  through

end bald_input_parse
