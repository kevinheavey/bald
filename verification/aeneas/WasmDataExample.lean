import RunForward
import ParLaws
import WasmPatchExample
import WasmSegmentExample
import WasmSegmentCases
import WasmDataFound
import WasmLinkSmallNumbers
import WasmDataLands

/-! The data of the program of WasmLinkSmall.lean: its variable, and its string in a segment of its own or in a pool. A common symbol follows. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_data RunForward
open core.iter.traits.iterator (IteratorSliceIter)
namespace WasmDataExample
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open WasmDataPlaced WasmSegment
open WasmSegmentCases (vec slice object patcher)
open WasmLink.Small (link out image)

abbrev filled : List Std.U8 := [4#u8, 4#u8, 0#u8, 0#u8, 42#u8, 0#u8, 0#u8, 0#u8]

/-- The patcher only has to fill in the variable, as in WasmPatchExample.lean. Segments are in a pool if there is one. -/
instance calls : Calls Unit where
  function0 _ := ok (slice [])
  function1 _ _ := ok true
  function2 _ _ _ _ := ok ()
  function3 _ oi di _ offsets := if oi = 0#usize ∧ di = 0#usize then ok (.Ok (vec filled), offsets) else fail .panic
  function4 _ _ _ := ok (slice [46#u8, 100#u8])
  function5 l := ok (.from (l.take 1) (by have := l.length_take_le 1; scalar_tac))
  function6 l _ := ok (if l.isEmpty then none else some 0#usize)

def first_ : bald_wasm_object.object.Chunk := { WasmSegmentCases.chunk with bytes := WasmPatchExample.variable_, relocs := ⟨2#usize, 3#usize⟩ }
def second_ : bald_wasm_object.object.Chunk := { WasmSegmentCases.chunk with bytes := WasmPatchExample.string, relocs := ⟨3#usize, 3#usize⟩ }
def file : bald_wasm_object.object.Object := { object with
  data := vec [first_, second_]
  data_strings := vec [false, true] }

/-- With a common symbol, or with a pool. -/
def input (pools : List bald_wasm_strings.strings.Pool) : Input where
  patcher := { patcher with
    inputs := ⟨vec [file], slice [vec [0#u32]], vec [true]⟩
    data_addrs := ⟨slice [0#usize, 2#usize], vec [some 1024#u64, some 1032#u64]⟩ }
  strings := pools
  data := slice [(0#usize, 0#usize), (0#usize, 1#usize)]
  names := ()
  code_offsets := .Simple ⟨slice [0#usize], vec []⟩
  commons := if pools.isEmpty then 1#usize else 0#usize
  zero_fill := true

def commons : Slice (Std.U64 × Std.U64) := slice [(1036#u64, 4#u64)]

theorem bss {h} : (toStr ".bss" h).val = [46#u8, 98#u8, 115#u8, 115#u8] := (Slice.from_val _ _).trans (by decide +kernel)
theorem bss_text : String.fromUTF8? ⟨#[46, 98, 115, 115]⟩ = some ".bss" := rfl
theorem data_name : (core.str.pattern.width [[46#u8, 98#u8, 115#u8, 115#u8]] [46#u8, 100#u8]).isSome = false := by decide +kernel

/-- The sort by address leaves what is in order. -/
theorem in_order {s : Slice Entry} (h : s.val.Pairwise fun a b => a.2.1.val ≤ b.2.1.val) : alloc.slice.Slice.sort_by_key
    pending.Pending.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleShared0StrU64Cow1SliceU8VecU8BoolBoolU64 core.cmp.OrdU64 s () = ok s := by
  obtain ⟨t, run, is⟩ := ParLaws.stable_ok (s := s) (ParLaws.order_nat (fun e : Entry => e.chunk.1) (cmp := fun a b => do
    let (x, _) ← pending.Pending.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleShared0StrU64Cow1SliceU8VecU8BoolBoolU64.call_mut () a
    let (y, _) ← pending.Pending.finish.closure.Insts.CoreOpsFunctionFnMutTupleShared2TupleShared0StrU64Cow1SliceU8VecU8BoolBoolU64.call_mut () b
    core.cmp.OrdU64.cmp x y) (xs := s.val) fun a _ b _ => by
      obtain ⟨_, a, _⟩ := a
      obtain ⟨_, b, _⟩ := b
      change Std.bind (ok (a, _)) (fun x => Std.bind (ok (b, _)) fun y => core.cmp.OrdU64.cmp x.1 y.1) = _
      simp only [bind_ok]
      rfl)
  refine Eq.trans run (congrArg ok ((Slice.eq_iff ..).mpr ?_))
  rw [is]
  refine List.mergeSort_of_pairwise (h.imp fun {a_ b_} le => ?_)
  show (!decide (b_.2.1.val < a_.2.1.val)) = true
  rw [decide_eq_false (Nat.not_lt.mpr le)]
  rfl

def pool : bald_wasm_strings.strings.Pool := ⟨"", ⟨WasmPatchExample.string⟩, some 1032#u64⟩

/-- One segment for the variable and the string. The common symbol is not stored. -/
def outputs (common : Bool) : List bald_wasm_image_data.bald_wasm_segments.segments.Output :=
  ⟨".d", ⟨some 0#u32, 1024#u64, 11#u32, false⟩, .Owned (vec (filled ++ [104#u8, 105#u8, 0#u8]))⟩ ::
    if common then [⟨".bss", ⟨none, 1036#u64, 4#u32, false⟩, .Owned (vec [])⟩] else []

theorem dot : String.fromUTF8? ⟨#[46, 100]⟩ = some ".d" := rfl

theorem alone : join (IteratorSliceIter _) (input []) ⟨commons, 0⟩ = ok (.Ok (vec (outputs true) (by simp [outputs]; scalar_tac), vec [])) := by
  set_option maxRecDepth 100000 in
  forward [input, vec, slice, commons, file, first_, second_, WasmSegmentCases.chunk, WasmPatchExample.variable_, WasmPatchExample.string, WasmPatchCases.slice,
    bss, bss_text, data_name, in_order, outputs, dot, List.resize]

theorem pooled : join (IteratorSliceIter _) (input [pool]) ⟨slice [], 0⟩ = ok (.Ok (vec (outputs false) (by simp [outputs]; scalar_tac), vec [])) := by
  set_option maxRecDepth 100000 in
  forward [input, vec, slice, commons, file, first_, second_, WasmSegmentCases.chunk, WasmPatchExample.variable_, WasmPatchExample.string, WasmPatchCases.slice,
    bss, bss_text, data_name, in_order, outputs, dot, List.resize, pool]

theorem objects_ {pools} : (input pools).patcher.inputs.objects.val = [file] := Slice.from_val _ _
theorem segments_ : file.data.val = [first_, second_] := Slice.from_val _ _
theorem flags_ : file.data_strings.val = [false, true] := Slice.from_val _ _
theorem addresses {pools} : bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index (input pools).patcher.data_addrs 0#usize =
    ok (slice [some 1024#u64, some 1032#u64]) := by
  forward [input, vec, slice]

theorem one_row {pools} (k : Std.Usize) (big : k.val ≠ 0) (row) :
    bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index (input pools).patcher.data_addrs k ≠ ok row := by
  intro run
  have starts : (input pools).patcher.data_addrs.starts.val = [0#usize, 2#usize] := Slice.from_val _ _
  unfold bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index bald_ragged_table.RaggedTable.row at run
  unbind run with a, h1
  unbind run with j, h2
  unbind run with b, h3
  have one := (List.getElem?_eq_some_iff.mp (WasmSegment.slice_at h1)).1
  have two := (List.getElem?_eq_some_iff.mp (WasmSegment.slice_at h3)).1
  rw [starts] at one two
  simp only [List.length_cons, List.length_nil] at one two
  have k_ : k = 1#usize := UScalar.eq_of_val_eq (by change k.val = 1; omega)
  subst k_
  have : j = 2#usize := by
    first
      | exact (Result.ok_injective ((show (1#usize + 1#usize : Result Std.Usize) = ok 2#usize by forward []).symm.trans h2)).symm
      | exact (Result.ok_injective ((show lift (core.num.Usize.wrapping_add 1#usize 1#usize) = ok 2#usize by forward []).symm.trans h2)).symm
  subst this
  exact absurd two (by decide)

/-- The variable goes to its address with its field filled in. -/
theorem given_variable {pools e} (h : Given (input pools) (0#usize, 0#usize) e) : e.chunk = (1024, filled) ∧ e.2.1 = 1024#u64 := by
  obtain ⟨row, run, cell⟩ := h.address
  cases Result.ok_injective (addresses.symm.trans run)
  rw [show (slice [some 1024#u64, some 1032#u64]).val = _ from Slice.from_val _ _] at cell
  have at_ : e.2.1 = 1024#u64 := (Option.some.inj (Option.some.inj cell)).symm
  obtain ⟨o, c, ho, hc, -, bytes⟩ := h.bytes
  rw [objects_] at ho
  obtain rfl := Option.some.inj ho
  rw [segments_] at hc
  obtain rfl := Option.some.inj hc
  refine ⟨?_, at_⟩
  rcases bytes with ⟨-, empty⟩ | ⟨-, v, before, after, is, patch⟩
  · have := Result.ok_injective ((show core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨2#usize, 3#usize⟩ = ok false by forward []).symm.trans empty)
    cases this
  · have := Result.ok_injective patch
    obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj this).1
    unfold Entry.chunk
    rw [is, at_]
    exact congrArg (_, ·) (Slice.from_val _ _)

/-- The string goes to its address as it is. -/
theorem given_string {pools e} (h : Given (input pools) (0#usize, 1#usize) e) : e.chunk = (1032, [104#u8, 105#u8, 0#u8]) ∧ e.2.1 = 1032#u64 := by
  obtain ⟨row, run, cell⟩ := h.address
  cases Result.ok_injective (addresses.symm.trans run)
  rw [show (slice [some 1024#u64, some 1032#u64]).val = _ from Slice.from_val _ _] at cell
  have at_ : e.2.1 = 1032#u64 := (Option.some.inj (Option.some.inj cell)).symm
  obtain ⟨o, c, ho, hc, -, bytes⟩ := h.bytes
  rw [objects_] at ho
  obtain rfl := Option.some.inj ho
  rw [segments_] at hc
  obtain rfl := Option.some.inj hc
  refine ⟨?_, at_⟩
  rcases bytes with ⟨is, -⟩ | ⟨-, v, before, after, is, patch⟩
  · unfold Entry.chunk
    rw [is, at_]
    exact congrArg (_, ·) (Slice.from_val _ _)
  · have none_ : bald_wasm_image_data.bald_wasm_patch.Patcher.patch_data (input pools).patcher 0#usize 1#usize (input pools).code_offsets before = fail .panic := by
      forward [bald_wasm_image_data.bald_wasm_patch.Patcher.patch_data, calls]
    have := none_.symm.trans patch
    simp at this

/-- Both segments and the common symbol, in the order of their addresses. -/
theorem joined_alone : ∃ (a b : Entry) (es : List Entry), Given (input []) (0#usize, 0#usize) a ∧ Given (input []) (0#usize, 1#usize) b ∧
    a ∈ es ∧ b ∈ es ∧ es.Pairwise Before ∧ Joined es (outputs true) ∧ ∀ e ∈ es, e.chunk.stop ≤ 1040 := by
  have all : (IteratorSliceIter _).Yields ⟨commons, 0⟩ [(1036#u64, 4#u64)] := by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice commons 0
    rwa [show commons.val = _ from Slice.from_val _ _] at this
  obtain ⟨own, one, two, three, pools, h1, given, common, pool_, sub, every, others, order⟩ := join_ok all rfl alone
  have pools_ : pools.val = [] := by
    have := Result.ok_injective h1
    rw [← this]; exact Slice.from_val _ _
  rw [pools_] at pool_
  cases pool_
  rw [show (input []).data.val = [(0#usize, 0#usize), (0#usize, 1#usize)] from Slice.from_val _ _] at sub every
  -- The strings are flagged, but no pool has them.
  have mine : ∀ k ∈ [(0#usize, 0#usize), (0#usize, 1#usize)], k ∈ own := by
    intro k mem
    obtain ⟨b, ⟨o, flag, ho, hf, is⟩, own_⟩ := every k mem
    refine own_ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> rw [objects_] at ho <;> obtain rfl := Option.some.inj ho <;> rw [flags_] at hf <;> obtain rfl := Option.some.inj hf
    · exact is
    · obtain ⟨q, run, rfl⟩ := is
      cases Result.ok_injective run
      rfl
  have own_ : own = [(0#usize, 0#usize), (0#usize, 1#usize)] := by
    have a := mine _ (.head _)
    have b := mine _ (.tail _ (.head _))
    have := List.mem_sublists.mpr sub
    simp [List.sublists] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp_all
  subst own_
  cases given with | @cons _ a _ _ ga rest =>
  cases rest with | @cons _ b _ _ gb rest =>
  cases rest
  cases common with | @cons _ c _ _ gc rest =>
  cases rest
  have ha := (given_variable ga).1
  have hb := (given_string gb).1
  have hc : c.chunk = (1036, List.replicate 4 0#u8) := gc
  obtain ⟨es, perm, sorted, joined⟩ := order (fun _ h => by cases h) (by
    simp [Before, ha, hb, hc, Chunk.stop])
  rw [show (vec (outputs true) _).val = outputs true from Slice.from_val _ _] at joined
  refine ⟨a, b, es, ga, gb, perm.mem_iff.mpr (by simp), perm.mem_iff.mpr (by simp), sorted, joined, fun e mem => ?_⟩
  have mem := perm.mem_iff.mp mem
  simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl <;> simp [ha, hb, hc, Chunk.stop]

/-- The variable, and the pool with the string. -/
theorem joined_pooled : ∃ (a b : Entry) (es : List Entry), Given (input [pool]) (0#usize, 0#usize) a ∧ IsPool pool b ∧
    a ∈ es ∧ b ∈ es ∧ es.Pairwise Before ∧ Joined es (outputs false) := by
  have all : (IteratorSliceIter (Std.U64 × Std.U64)).Yields ⟨slice [], 0⟩ [] := by
    have := core.iter.traits.iterator.Iterator.Yields.ofSlice (slice ([] : List (Std.U64 × Std.U64))) 0
    rwa [show (slice ([] : List (Std.U64 × Std.U64))).val = [] from Slice.from_val _ _] at this
  obtain ⟨own, one, two, three, pools, h1, given, common, pool_, sub, every, others, order⟩ := join_ok all rfl pooled
  have pools_ : pools.val = [pool] := by
    have := Result.ok_injective h1
    rw [← this]; exact Slice.from_val _ _
  rw [pools_] at pool_
  rw [show (input [pool]).data.val = [(0#usize, 0#usize), (0#usize, 1#usize)] from Slice.from_val _ _] at sub every
  have own_ : own = [(0#usize, 0#usize)] := by
    have a : (0#usize, 0#usize) ∈ own := by
      obtain ⟨b, ⟨o, flag, ho, hf, is⟩, own_⟩ := every _ (.head _)
      refine own_ ?_
      rw [objects_] at ho
      obtain rfl := Option.some.inj ho
      rw [flags_] at hf
      obtain rfl := Option.some.inj hf
      exact is
    have b : (0#usize, 1#usize) ∉ own := by
      intro mem
      obtain ⟨o, flag, ho, hf, is⟩ := others _ mem
      rw [objects_] at ho
      obtain rfl := Option.some.inj ho
      rw [flags_] at hf
      obtain rfl := Option.some.inj hf
      obtain ⟨q, run, e⟩ := is
      cases Result.ok_injective run
      cases e
    have := List.mem_sublists.mpr sub
    simp [List.sublists] at this
    rcases this with rfl | rfl | rfl | rfl <;> simp_all
  subst own_
  cases given with | @cons _ a _ _ ga rest =>
  cases rest
  cases common
  cases pool_ with | @cons _ b _ _ gb rest =>
  cases rest
  have ha := (given_variable ga).1
  have hb : b.chunk = (1032, [104#u8, 105#u8, 0#u8]) := by
    obtain ⟨base, v, view, is⟩ := gb
    unfold Entry.chunk
    rw [is, ← Option.some.inj base]
    have : v = WasmPatchExample.string := (Result.ok_injective view).symm
    rw [this]
    exact congrArg (_, ·) (Slice.from_val _ _)
  obtain ⟨es, perm, sorted, joined⟩ := order (fun h => by rw [pools_] at h; cases h) (by
    simp [Before, ha, hb, Chunk.stop])
  rw [show (vec (outputs false) _).val = outputs false from Slice.from_val _ _] at joined
  exact ⟨a, b, es, ga, gb, perm.mem_iff.mpr (by simp), perm.mem_iff.mpr (by simp), sorted, joined⟩

theorem bytes_ : (slice (filled ++ [104#u8, 105#u8, 0#u8])).val = filled ++ [104#u8, 105#u8, 0#u8] := Slice.from_val _ _

/-- The segment of the section. -/
def pieces : List WasmData.Piece := [(some 1024#u64, slice (filled ++ [104#u8, 105#u8, 0#u8]))]
theorem fits_ : ∀ q ∈ pieces, WasmData.Fits false q := by
  intro q mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨?_, fun _ a e => ?_⟩
  · show (slice (filled ++ [104#u8, 105#u8, 0#u8])).val.length < _
    rw [bytes_]; decide
  · obtain rfl := Option.some.inj e
    decide
theorem section_ : out.data = (pieces.map (data false)).toArray := by
  show out.data = #[data false _]
  unfold data
  rw [bytes_]
  rfl
theorem same_ (common : Bool) : (pieces.filterMap fun p => p.1.map fun a => (a.val, p.2.val)) = ((outputs common).filter (·.runtime.index.isSome)).map WasmSegment.chunk := by
  cases common <;> simp [pieces, outputs, WasmSegment.chunk, WasmSegment.text, slice, vec, vec_val]

/-- **The segment is in memory.** The common symbol comes behind it and ends at 1040. -/
theorem lands : WasmLink.Meaning.Lands out (fun _ => 1040) 11 (.active 0 (WasmLink.Tables.expression [.i32 1024])) := by
  obtain ⟨_, _, es, _, _, _, _, _, joined, inside⟩ := joined_alone
  exact (static_lands joined fits_ section_ (same_ true) inside _ (Array.mem_singleton.mpr rfl)).resolve_left nofun

/-- Memory holds what the output segments say. -/
theorem holds (common : Bool) (a : Nat) : WasmLink.Meaning.byteAt out a = memory (outputs common) a := by
  refine static_memory rfl ?_ ?_ fits_ section_ (same_ common) a
  · intro e run z mem
    cases WasmLink.Small.start.symm.trans run
    cases mem
  · cases common <;> simp [outputs, WasmSegment.chunk, Chunk.stop, WasmSegment.text, vec, vec_val]

/-- What the example's patcher returns is what the translation of `Patcher::patch_data` returns. -/
theorem linked : Linked fun _ => WasmPatchExample.p := by
  intro q oi di places before v after run
  change (if oi = 0#usize ∧ di = 0#usize then ok (core.result.Result.Ok (vec filled), before) else fail .panic : Result _) = _ at run
  split at run
  · next is =>
    obtain ⟨rfl, rfl⟩ := is
    obtain rfl := core.result.Result.Ok.inj (Prod.mk.inj (Result.ok_injective run)).1
    exact ⟨_, _, _, WasmPatchExample.data_run⟩
  · simp at run

/-- The object holds what the file does. -/
theorem copies {pools} : Copies (input pools) id link := by
  intro f s info body fixups o c h ho hc
  obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := WasmLink.Small.segment_cases h <;> cases e <;>
    (rw [objects_] at ho; cases ho; rw [segments_] at hc; cases hc)
  · refine ⟨WasmPatchExample.variable_same, fun empty => ?_, nofun⟩
    have := Result.ok_injective ((show core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨2#usize, 3#usize⟩ = ok false by forward []).symm.trans empty)
    cases this
  · exact ⟨WasmPatchExample.string_same, fun _ => rfl,
      fun _ => show core.ops.range.Range.is_empty core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize ⟨3#usize, 3#usize⟩ = ok true by forward []⟩

theorem data_ {pools} {k : Key} (mem : k ∈ (input pools).data.val) : k = (0#usize, 0#usize) ∨ k = (0#usize, 1#usize) := by
  rw [show (input pools).data.val = [(0#usize, 0#usize), (0#usize, 1#usize)] from Slice.from_val _ _] at mem
  simpa using mem

/-- Only the string can be in a pool. -/
theorem pooled_if {pools} {k : Key} {b : Bool} (mem : k ∈ (input pools).data.val) (h : Pooled (input pools) k b) :
    b = if k = (0#usize, 1#usize) then !pools.isEmpty else false := by
  obtain ⟨o, flag, ho, hf, is⟩ := h
  rcases data_ mem with rfl | rfl <;> rw [objects_] at ho <;> obtain rfl := Option.some.inj ho <;> rw [flags_] at hf <;> obtain rfl := Option.some.inj hf
  · exact is
  · obtain ⟨q, run, rfl⟩ := is
    cases pools <;> cases Result.ok_injective run <;> rfl

theorem pooled_is {pools} {k : Key} (two : k = (0#usize, 0#usize) ∨ k = (0#usize, 1#usize)) :
    Pooled (input pools) k (if k = (0#usize, 1#usize) then !pools.isEmpty else false) := by
  rcases two with rfl | rfl
  · exact ⟨file, false, by rw [objects_]; rfl, by rw [flags_]; rfl, rfl⟩
  · refine ⟨file, true, by rw [objects_]; rfl, by rw [flags_]; rfl, ?_⟩
    cases pools <;> exact ⟨_, rfl, rfl⟩

theorem string_held : WasmDataPlaced.Holds pool 0 WasmLink.Small.string 0 (WasmLink.Meaning.pieceSize true WasmLink.Small.string 0) := by
  refine holds_row (pool := pool) (body := WasmLink.Small.string) (ts := [[104#u8, 105#u8]]) (j := 0) (q := 0) (t := [104#u8, 105#u8]) ?_ ?_ rfl ?_
  · decide +kernel
  · decide +kernel
  · rw [show pool.bytes.val = [104#u8, 105#u8, 0#u8] from Slice.from_val _ _]; rfl

/-- The numbers of `WasmLinkSmallNumbers` are what `join` gets, whether there is a pool or not. -/
theorem holding {pools} (some_ : pools = [] ∨ pools = [pool]) : Holding (input pools) WasmLink.Small.assigned WasmLink.Small.selected link pools where
  address := by
    rintro ⟨oi, di⟩ row v run cell
    have zero : oi = 0#usize := by
      by_contra no
      have big : oi.val ≠ 0 := fun h => no (UScalar.eq_of_val_eq h)
      -- The table has one row, so another has no end.
      exact absurd run (one_row oi big row)
    subst zero
    cases Result.ok_injective (addresses.symm.trans run)
    rw [show (slice [some 1024#u64, some 1032#u64]).val = _ from Slice.from_val _ _] at cell
    simp only [WasmLink.Small.assigned]
    generalize di.val = i at cell ⊢
    match i, cell with
    | 0, cell => cases cell; rfl
    | 1, cell => cases cell; rfl
    | i+2, cell => cases cell
  listed := by
    intro r n h
    have all : (input pools).data.val = [(0#usize, 0#usize), (0#usize, 1#usize)] := Slice.from_val _ _
    rw [all]
    simp only [WasmLink.Small.assigned] at h
    split at h
    next e => exact ⟨_, .head _, e.symm⟩
    split at h
    next e => exact ⟨_, .tail _ (.head _), e.symm⟩
    cases h
  strings := by
    intro f s info body fixups h
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := WasmLink.Small.segment_cases h <;> cases e
    · intro k mem same pooled
      have := pooled_if mem pooled
      rcases data_ mem with rfl | rfl
      · cases this
      · cases same
    · rfl
  string := by
    intro f s p n info body fixups h strings at_
    obtain ⟨rfl, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := WasmLink.Small.segment_cases h <;> cases e
    · cases strings
    simp only [WasmLink.Small.assigned, WasmLink.Small.selected, id] at at_
    split at at_
    next e =>
      obtain ⟨-, -, rfl⟩ := e
      cases at_
      have mem : (0#usize, 1#usize) ∈ (input pools).data.val := by
        rw [show (input pools).data.val = [(0#usize, 0#usize), (0#usize, 1#usize)] from Slice.from_val _ _]; exact .tail _ (.head _)
      refine ⟨_, mem, rfl, Nat.zero_le _, fun _ => ⟨1032, rfl, rfl⟩, fun yes => ?_⟩
      have := pooled_if mem yes
      rcases some_ with rfl | rfl
      · cases this
      · exact ⟨pool, .head _, 1032#u64, 0, rfl, rfl, string_held⟩
    · cases at_

theorem started : ∀ f s p, (image.at (.data f s p)).isSome = true → (image.at (.data f s 0)).isSome = true := by
  intro f s p h
  obtain ⟨n, h⟩ := Option.isSome_iff_exists.mp h
  rcases WasmLink.Small.at_cases h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ <;> cases e <;> rw [h] <;> rfl

theorem found_alone : Found (input []) id link image [(0#usize, 0#usize), (0#usize, 1#usize)] [] := by
  refine found_ok (holding (.inl rfl)) WasmLink.Small.assigns started (fun k mem => ?_) fun k mem => ?_
  · exact ⟨false, by simpa using pooled_is (pools := []) (data_ mem), fun _ => by rcases data_ mem with rfl | rfl <;> simp⟩
  · simpa using pooled_is (pools := []) (by simpa using mem)

theorem found_pooled : Found (input [pool]) id link image [(0#usize, 0#usize)] [pool] := by
  refine found_ok (holding (.inr rfl)) WasmLink.Small.assigns started (fun k mem => ?_) fun k mem => ?_
  · exact ⟨_, pooled_is (data_ mem), fun no => by rcases data_ mem with rfl | rfl; exact .head _; cases no⟩
  · obtain rfl := List.mem_singleton.mp mem
    exact pooled_is (pools := [pool]) (.inl rfl)

/-- **Stage `Data` holds,** whether the string has a segment of its own or is in a pool. -/
theorem placed : WasmLink.Meaning.Data link image out ∧ WasmLink.Meaning.Data link image out := by
  obtain ⟨a, b, es, ga, gb, ma, mb, sorted, joined, _⟩ := joined_alone
  obtain ⟨c, d, fs, gc, gd, mc, md, sorted', joined'⟩ := joined_pooled
  constructor
  · refine data_stage linked (WasmLink.Small.filling WasmPatchExample.tables) WasmPatchExample.laid WasmLink.Small.roomy WasmPatchExample.files copies found_alone (holds true)
      joined sorted (fun k mem => ?_) nofun fun _ _ _ _ => WasmLink.Small.numbered
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact ⟨a, ma, ga⟩
    · exact ⟨b, mb, gb⟩
  · refine data_stage linked (WasmLink.Small.filling WasmPatchExample.tables) WasmPatchExample.laid WasmLink.Small.roomy WasmPatchExample.files copies found_pooled (holds false)
      joined' sorted' (fun k mem => ?_) (fun q mem => ?_) fun _ _ _ _ => WasmLink.Small.numbered
    · cases List.mem_singleton.mp mem; exact ⟨c, mc, gc⟩
    · cases List.mem_singleton.mp mem; exact ⟨d, md, gd⟩

/-! ### A library -/

/-- One segment for all data, four zeros that are left out, one that `memory.init` puts somewhere, and the template of the thread-locals. -/
def library : WasmLink.Module where
  imports := #[⟨"env", "memory", .memory ⟨1, none, false, false, none⟩⟩, ⟨"env", "__memory_base", .global ⟨.i32, false⟩⟩]
  data := ([[9#u8]].map passive ++ (some [1#u8, 2#u8]).toList.map (based 0) ++ [[7#u8]].map passive).toArray

def parts : List bald_wasm_image_data.bald_wasm_segments.segments.Output :=
  [⟨".data", ⟨some 0#u32, 0#u64, 2#u32, false⟩, .Borrowed (slice [1#u8, 2#u8])⟩, ⟨".bss", ⟨none, 4#u64, 4#u32, false⟩, .Owned (vec [])⟩]

theorem parts_ : parts.map WasmSegment.chunk = [(0, [1#u8, 2#u8]), (4, List.replicate 4 0#u8)] := by
  simp [parts, WasmSegment.chunk, WasmSegment.text, slice]

theorem library_memory (a : Nat) : WasmLink.Meaning.byteAt library a = memory parts a := by
  have base : WasmLink.Meaning.importedGlobal? library 0 = some ⟨.memory, 0⟩ := by decide +kernel
  refine movable_memory (by decide +kernel) ?_ (by decide) base (before := [[9#u8]]) (after := [[7#u8]]) (all := some [1#u8, 2#u8]) rfl nofun ?_ a
  · intro e run z mem
    cases (show WasmLink.Meaning.startEffects? library = some {} by with_unfolding_all rfl).symm.trans run
    cases mem
  · intro b is
    obtain rfl := Option.some.inj is
    refine ⟨fun o mem => ?_, fun a lt => ?_⟩
    · obtain rfl := List.mem_singleton.mp (show o ∈ [_] from mem)
      simp [WasmSegment.chunk, Chunk.stop, WasmSegment.text, slice]
    · rw [parts_]
      match a, lt with
      | 0, _ => rfl
      | 1, _ => rfl

/-- The section that `emit_movable` writes for it. -/
theorem library_read : WasmLink.Tables.dataSection.get (WasmData.moved 3 0 [slice [9#u8]] (some [1#u8, 2#u8])
    [⟨"", ⟨some 0#u32, 12#u64, 1#u32, true⟩, .Borrowed (slice [7#u8])⟩]) = .ok library.data := by
  refine (moved_read (count := 3) (base := 0) (all := some [1#u8, 2#u8]) rfl ?_ (by decide)).trans ?_
  · have one : (CoreLink.Codec.u32.put 3).size = 1 := WasmSegmentExample.short (by decide)
    have two : (CoreLink.Codec.u32.put 0).size = 1 := WasmSegmentExample.short (by decide)
    have three : (CoreLink.Codec.u32.put 1).size = 1 := WasmSegmentExample.short (by decide)
    simp [WasmData.moved, WasmData.template, WasmData.piece, WasmData.head, WasmData.whole, CoreLink.putAll, CoreLink.Codec.blob, WasmData.text, slice,
      WasmSegmentExample.short, one, two, three]
  · simp [library, WasmData.text, slice]

/-- The library's data has two bytes, for which `dylink.0` asks. -/
theorem library_lands : WasmLink.Meaning.Lands library (fun _ => 2) 2 (.active 0 (WasmLink.Tables.expression [.global 0])) :=
  (movable_lands (by decide) (by decide +kernel : WasmLink.Meaning.importedGlobal? library 0 = some ⟨.memory, 0⟩) (before := [[9#u8]]) (after := [[7#u8]])
    (all := some [1#u8, 2#u8]) rfl (fun b is => by obtain rfl := Option.some.inj is; decide) (based 0 [1#u8, 2#u8]) (by simp [library])).resolve_left nofun

#print axioms placed
#print axioms library_memory
#print axioms library_read
#print axioms lands
#print axioms library_lands

end WasmDataExample
