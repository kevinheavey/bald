import ReturnsHeader
import ReturnsOutside

/-! `parse_headers` returns. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes ParseReturns
namespace bald_input_parse
open bald_binary_read bald_elf64_view
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ] [Quiet σ]

omit [Foreign σ] [Calls σ] [Quiet σ] in
/-- The table that `section_records` returns lies in the file. -/
theorem records_at {d : Slice Std.U8} {off count t} (h : section_records d off count = ok (.Ok t)) : TableAt d off.val t := by
  have last {n : Std.Usize} {e : bald_elf64_view.Error} (h : (do
      let o ← FixedRecordTable.new 64#usize d off n
      core.option.Option.ok_or o e) = ok (.Ok t)) : TableAt d off.val t := by
    peel h with o made
    have := supplied h
    subst this
    exact (table_ok made).2
  unfold section_records at h
  obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
  · obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · peel h with o _o
      peel h with r _r
      pass h with fr e
      peel h with a _a
      peel h with b _b
      peel h with c _c
      pass h with n e
      exact last h
    · peel h with n _n
      exact last h
  · peel h with n _n
    exact last h

theorem header_size_returns : Returns (ELF64_SECTION_HEADER_SIZE (σ := σ)) := by
  unfold ELF64_SECTION_HEADER_SIZE
  exact Quiet.size_of _

attribute [returns ↓] header_size_returns

omit [Foreign σ] [Calls σ] [Quiet σ] in
theorem names_after {d : Slice Std.U8} {off count r t i} (records : section_records d off count = ok r)
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue t)) : Returns (section_name_table d t i) := by
  obtain ⟨_,rfl,e⟩ | ⟨_,_,e⟩ := branched.mp go
  · cases e
    exact names_returns (records_at records)
  · cases e

local macro_rules | `(tactic| called) => `(tactic| exact names_after (by assumption) (by assumption))

set_option maxHeartbeats 4000000 in
theorem view_returns {d : Slice Std.U8} : Returns (Elf64View.parse (σ := σ) d) := by
  unfold Elf64View.parse
  through

attribute [returns ↓] view_returns

theorem power_returns {d : Slice Std.U8} : Returns (bald_input_elf32.names_ppc64 d) := by
  unfold bald_input_elf32.names_ppc64
  dsimp only
  split
  · rename_i more
    have more : 20 ≤ d.val.length := by simpa using more
    refine step (slot_there (by scalar_tac)) fun _ _ => step (slot_there (by scalar_tac)) fun _ _ => by through
  · exact value

omit [Quiet σ] in
/-- An x86-64 file is not searched for PowerPC's TOC relocations. -/
theorem transcode_returns {d : Slice Std.U8} (plain : Plain (bytes d.val)) :
    Returns (bald_input_elf32.needs_transcoding (σ := σ) d) := by
  have four : (4#usize : Std.Usize).val = 4 := by simp
  unfold bald_input_elf32.needs_transcoding
  dsimp only
  split
  · rename_i big
    have big : 5 < d.val.length := by simpa using big
    refine step (prefix_returns (by scalar_tac)) fun _ _ => ?_
    refine step equal_returns fun _ _ => ?_
    split
    · refine step (slot_there (by scalar_tac)) fun _ _ => ?_
      split
      · exact value
      refine step (slot_there (by scalar_tac)) fun _ _ => ?_
      split
      · exact value
      refine step power_returns fun p power => ?_
      cases not_power plain power
      exact value
    · exact value
  · exact value

theorem aligned_returns {T : Type} {pod : bytemuck.pod.Pod T} {storage} {d : Slice Std.U8} {off count what} :
    Returns (bald_input_types.aligned_slice (σ := σ) pod storage d off count what) := by
  unfold bald_input_types.aligned_slice
  over a fits
  over b kept
  over cf go
  obtain ⟨x,rfl,rfl⟩ | ⟨_,rfl,rfl⟩ := branched.mp go
  case inr => called
  over m size
  over o stop
  cases o with
  | none =>
    dsimp only
    through
  | some z =>
    dsimp only
    obtain ⟨le,top⟩ := array_end_inside stop
    refine step (range le top) fun s cut => ?_
    over r tried
    cases r with
    | Ok _ => exact value
    | Err _ =>
      dsimp only
      over s' same_
      cases same same_
      refine step (Quiet.cast pod s fun n size' => ?_) fun _ _ => value
      cases same (size.symm.trans size')
      have product : z.val = x.val + count.val * m.val := by
        unfold array_end at stop
        peel stop with o total
        pick stop with b e
        subst e
        obtain ⟨sum,_⟩ := bald_input_parse.range_ok stop
        have product := Usize.checked_mul_bv_spec count m
        rw [same total] at product
        rw [sum,product.2.1]
      obtain ⟨_,_,eq⟩ := cut_ok cut
      have len : s.val.length = count.val * m.val := by
        rw [eq]
        simp [Stub.field]
        omega
      rw [len]
      exact Nat.dvd_mul_left _ _

attribute [returns ↓] aligned_returns

theorem machine_returns {m} : Returns (bald_elf_types.Arch.from_machine m) := by
  unfold bald_elf_types.Arch.from_machine bald_elf_types.Arch.from_machine_class
  split <;> first | exact value | (split <;> exact value)

attribute [returns ↓] machine_returns

omit [Quiet σ] in
/-- The ELF header is there if its table is. -/
theorem first_returns (layouts : Layouts σ) {storage} {d : Slice Std.U8} {what r t}
    (h : bald_input_types.aligned_slice (σ := σ) bald_elf_abi.Ehdr.Insts.BytemuckPodPod storage d 0#u64 1#usize what = ok r)
    (go : core.result.Result.Insts.CoreOpsTry.branch r = ok (.Continue t)) : Returns (Slice.index_usize t 0#usize) := by
  obtain ⟨_,rfl,e⟩ | ⟨_,_,e⟩ := branched.mp go
  · cases e
    have := (aligned_ok layouts.ehdr h (by decide)).1
    exact slot_there (by rw [this]; simp)
  · cases e

local macro_rules | `(tactic| called) => `(tactic| exact first_returns ‹Layouts _› (by assumption) (by assumption))

theorem scan_returns {it} : Returns (core.slice.iter.IteratorSliceIter.any
    bald_input_parse_tables.parse_headers.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool it ()) :=
  ParseReturns.any fun p x => by
    simp only [bald_input_parse_tables.parse_headers.closure_1.Insts.CoreOpsFunctionFnMutTupleShared2ShdrBool.call_mut]
    split
    · split <;> exact value
    · exact value

theorem context_returns {e what} :
    Returns (bald_input_parse_tables.parse_headers.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once what e) := by
  unfold bald_input_parse_tables.parse_headers.closure.Insts.CoreOpsFunctionFnOnceTupleErrorError.call_once
  through

attribute [returns ↓] scan_returns context_returns

omit [Quiet σ] in
/-- A little-endian ELF64 file keeps its form, so `transcode` is not called. -/
theorem native_returns {par storage what} {d : Slice Std.U8} (plain : Plain (bytes d.val)) :
    Returns (bald_input_parse_tables.native_image (σ := σ) par storage what d) := by
  unfold bald_input_parse_tables.native_image
  refine step (transcode_returns plain) fun b needs => ?_
  cases native_needs plain needs
  exact value

omit [Quiet σ] in
/-- A file under 4 GiB has nothing to check here. -/
theorem compact_returns {what} {d : Slice Std.U8} (short : d.val.length < 4294967295) :
    Returns (bald_input_scan.validate_compact_object (σ := σ) what d) := by
  unfold bald_input_scan.validate_compact_object
  over i top
  cases same top
  split
  · rename_i big
    have limit : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val = 4294967295 := by simp [core.num.U32.MAX,Std.U32.rMax]
    have : (UScalar.cast .Usize core.num.U32.MAX : Std.Usize).val ≤ d.val.length := by simpa using big
    omega
  · exact value

set_option maxHeartbeats 4000000 in
theorem headers_returns (layouts : Layouts σ) {par storage what} {d : Slice Std.U8} (plain : Plain (bytes d.val))
    (short : d.val.length < 4294967295) : Returns (bald_input_parse_tables.parse_headers (σ := σ) par storage what d) := by
  unfold bald_input_parse_tables.parse_headers
  refine step (native_returns plain) fun r native => ?_
  have own : r = .Ok d := by
    unfold bald_input_parse_tables.native_image at native
    peel native with b needs
    cases native_needs plain needs
    exact (same native).symm
  subst own
  refine step branch fun cf go => ?_
  cases same go
  dsimp only
  refine step (compact_returns short) fun _ _ => ?_
  through

end bald_input_parse
