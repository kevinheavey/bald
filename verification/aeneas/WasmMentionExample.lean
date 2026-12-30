import WasmStoresExample
import WasmPatchMention

/-! A custom section that mentions a variable, for which the assumptions about Bald's patcher hold together. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_patch WasmPatchCases WasmPatch RunForward WasmStoresExample
open WasmLink.Meaning (Positions)
namespace WasmMentionExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The byte 1, the address 5 bytes behind the variable and the byte 2. -/
def row : bald_wasm_object.object.Reloc := ⟨5#u8,1#usize,0#u32,5#i64⟩
def bytes : List Std.U8 := [1#u8,0#u8,0#u8,0#u8,0#u8,2#u8]
def part : bald_wasm_object.object.Chunk := { chunk with bytes := slice bytes (by unfold bytes; simp; scalar_tac), relocs := ⟨0#usize,1#usize⟩ }
def file : bald_wasm_object.object.Object := { object with symbols := vec [variable_], relocations := .Wide (vec [row]), data := vec [chunk] }
def patcher : Patcher := { WasmStoresExample.patcher with inputs := ⟨vec [file],slice [vec [9#u32]],vec [true]⟩ }
def source : CustomSource := ⟨0#usize,⟨"notes",0#usize,part⟩,()⟩
def sections : CustomSections := ⟨patcher,()⟩

theorem facts : patcher.inputs.objects = vec [file] ∧ file.relocations = .Wide (vec [row]) ∧ file.symbols = vec [variable_] ∧ file.data = vec [chunk] ∧
    patcher.values = ⟨⟨slice [0#usize, 1#usize], vec [0#u64]⟩, none⟩ ∧ patcher.address_limit = 4294967295#u64 ∧ patcher.tls_debug = false ∧
    patcher.resolution_cache = .Narrow ⟨slice [0#usize, 1#usize], vec [core.num.U64.MAX]⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem again : (⟨patcher.opts,patcher.inputs,patcher.custom_offsets,patcher.call_imports,patcher.values,patcher.dynamic_got,patcher.got,patcher.table_ids,patcher.custom_strings,patcher.strings,patcher.address_limit,patcher.tls_base,patcher.tls_debug,patcher.data_addrs,patcher.function_ids,patcher.defs,patcher.resolution_cache,patcher.weak_start,patcher.weak_end,patcher.signature_stub_ids,patcher.synthetic_global_indices⟩ : Patcher) = patcher := rfl
theorem row_ : (⟨row.kind,row.offset,row.index,row.addend⟩ : bald_wasm_object.object.Reloc) = row := rfl

theorem resolve_ : Patcher.resolve patcher (0#usize,0#usize) = ok (0#usize,0#usize) := by
  obtain ⟨f1,f2,f3,f0,f4,f5,f6,f7⟩ := facts
  forward [Patcher.resolve,f7,slice,vec,bald_wasm_values.values.FrozenResolution.resolve,bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index,
    bald_ragged_table.RaggedTable.row,U64.Insts.Bald_wasm_valuesValuesResolutionValue.decode,core.option.Option.unwrap_or_else]
  rw [ite_eq_right (by decide +kernel)]
  simp [Patcher.resolve.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsize.call_once,bald_wasm_object.numbering.FinalInputs.impl.objects]
  rfl

theorem storage_ : Patcher.storage patcher (0#usize,0#usize) = ok (false,true,false) := by
  obtain ⟨f1,f2,f3,f0,f4,f5,f6,f7⟩ := facts
  forward [Patcher.storage,f1,f3,f0,vec,slice,variable_,symbol,chunk]

theorem base_ : Patcher.base patcher 0#usize row none false = ok (.Ok 0#i128) := by
  unfold Patcher.base
  exact take (x := false) rfl (take (x := 0#i128) rfl (take (x := false) rfl rfl))

theorem sum_ : (core.convert.num.FromI128U64.from 0#u64 + core.convert.num.FromI128I64.from 5#i64 : Result Std.I128) = ok 5#i128 := by
  obtain ⟨n,run,is⟩ := Straight.result (I128.add_spec (x := core.convert.num.FromI128U64.from 0#u64) (y := core.convert.num.FromI128I64.from 5#i64) (by first | scalar_tac | (simp; scalar_tac)) (by first | scalar_tac | (simp; scalar_tac)))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (is.trans (by decide +kernel)))
theorem less_ : (5#i128 - 0#i128 : Result Std.I128) = ok 5#i128 := by
  obtain ⟨n,run,is⟩ := Straight.result (I128.sub_spec (x := 5#i128) (y := 0#i128) (by first | scalar_tac | (simp; scalar_tac)) (by first | scalar_tac | (simp; scalar_tac)))
  rw [run]
  exact congrArg ok (IScalar.eq_of_val_eq (is.trans (by decide +kernel)))

theorem field_ : bald_wasm_patch.bald_wasm_reloc_field.address 5#u8 5#i128 patcher.address_limit = ok (some 5#u64) := by
  obtain ⟨v,number,run⟩ := WasmField.address_ok (kind := 5#u8) 5#i128 rfl (by decide) (show WasmField.Limit false patcher.address_limit from rfl)
  rw [ite_eq_left (by decide)] at run
  rw [show v = 5#u64 from UScalar.eq_of_val_eq (by exact_mod_cast number.trans (by decide +kernel : (5#i128 : Std.I128).val % 2^64 = 5))] at run
  exact run

theorem address_ : Patcher.address patcher 0#usize row (0#usize,0#usize) 0#u64 none true = ok (.Ok 5#u64) := by
  unfold Patcher.address
  refine take storage_ (take (x := false) rfl (take (x := false) rfl (take (x := false) rfl (take rfl (take rfl (take (x := 5#i128) ?_ (take (x := false) rfl
    (take base_ (take rfl (take (x := 5#i128) ?_ (take field_ ?_)))))))))))
  · first | exact sum_ | decide +kernel
  · first | exact less_ | decide +kernel
  · simp [core.option.Option.Insts.AnyhowContextTNever.context]

theorem adjusted_ : Patcher.adjusted patcher 0#usize row (0#usize,0#usize) 0#u64 none true = ok (.Ok 5#u64) := by
  unfold Patcher.adjusted
  show (if 3#u8 ≤ 5#u8 then _ else _) = _
  rw [ite_eq_left (by decide),ite_eq_left (by decide)]
  exact address_

theorem value_ : bald_wasm_values.values.SymbolValues.get patcher.values (0#usize,0#usize) = ok (some 0#u64) := WasmStoresExample.value_

theorem mentioned_ : Patcher.mentioned patcher 0#usize row (0#usize,0#usize) = ok (.Ok (some 5#u64)) := by
  obtain ⟨f1,f2,f3,f0,f4,f5,f6,f7⟩ := facts
  unfold Patcher.mentioned
  refine take (x := patcher.inputs.objects) rfl (take (x := file) ?_ (take (x := variable_) ?_ (take (x := false) rfl
    (take value_ (take adjusted_ (take rfl (take (x := false) rfl rfl)))))))
  · forward [f1,vec]
  · forward [f3,vec]

theorem mention_ : Patcher.mention patcher 0#usize row .Addend places = ok (.Ok 5#u64) := by
  unfold Patcher.mention
  refine take (x := .Symbol 0#u32) ?_ ?_
  · forward [row]
  · refine take (x := 0#usize) (congrArg ok (UScalar.eq_of_val_eq (by simp))) (take resolve_ (take mentioned_ (take rfl (take (x := 5#u64) rfl rfl))))

theorem store_ {s : Slice Std.U8} (h : s.val.length = 4) : ∃ out, bald_wasm_object.object.Reloc.store row s 5#u64 = ok (.Ok (),out) ∧ out.val.length = 4 := by
  obtain ⟨r,known,wide⟩ : ∃ r, WasmLink.rule (5#u8 : Std.U8).val = some r ∧ r.field.width = 4 := ⟨_,rfl,rfl⟩
  obtain ⟨out,run,len,_⟩ := WasmField.store_reads (kind := 5#u8) (v := 5#u64) 5 known (by rw [h,wide]) (by decide +kernel) (by decide +kernel)
  refine ⟨out,?_,len.trans h⟩
  unfold bald_wasm_object.object.Reloc.store
  rw [show row.kind = 5#u8 from rfl,WasmPatch.store_same known,run]
  simp [core.result.Result.map_err]

theorem cut_ {s : Slice Std.U8} (h : s.val.length = 6) : ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s ⟨1#usize,5#usize⟩ = ok (sub,back) := by
  show ∃ sub back, core.slice.index.SliceIndexRangeUsizeSlice.index_mut ⟨1#usize,5#usize⟩ s = ok (sub,back)
  unfold core.slice.index.SliceIndexRangeUsizeSlice.index_mut
  split
  · exact ⟨_,_,rfl⟩
  · next x => exact absurd ⟨by decide +kernel,by simp [h]⟩ x

theorem next_ : bald_wasm_object.object.relocations.Iter.Insts.CoreIterTraitsIteratorIteratorReloc.next (.Wide (slice [row])) = ok (some row,.Wide (.from [] (by simp))) := by
  forward [split_,slice,row_]
theorem width_ : bald_wasm_object.object.Reloc.width row = ok 4#usize := take (x := .Fixed32) rfl rfl

/-- The section after its field is filled in. -/
theorem round_ {s : Slice Std.U8} (h : s.val.length = 6) : ∃ out it, Patcher.mentions_loop.body patcher patcher.address_limit patcher.tls_base patcher.tls_debug
    patcher.weak_start patcher.weak_end 0#usize .Addend places s (.Wide (slice [row])) = ok (cont (out,it)) ∧ it = .Wide (.from [] (by simp)) ∧ out.val.length = 6 := by
  obtain ⟨sub,back,cut⟩ := cut_ h
  obtain ⟨_,_,len,over_⟩ := WasmPatch.over cut
  obtain ⟨out,run,out_⟩ := store_ (s := sub) len
  refine ⟨back out,_,?_,rfl,?_⟩
  · unfold Patcher.mentions_loop.body
    refine take next_ (take mention_ (take rfl (take width_ (take (x := 5#usize) ?_ (take cut (take run (take rfl rfl)))))))
    first
      | exact congrArg ok (UScalar.eq_of_val_eq (by simp [row,Std.Usize.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)))
      | forward [row]
  · have := congrArg List.length (over_ out out_)
    rw [WasmLink.Meaning.put_length _ _ (by simp [WasmField.bytes,h,out_])] at this
    simpa [WasmField.bytes,h] using this

theorem objects_ : patcher.inputs.objects.val = [file] := Slice.from_val _ _
theorem relocs_ : bald_wasm_object.object.Object.relocs file part = ok (.Wide (slice [row])) := by
  obtain ⟨f1,f2,f3,f0,f4,f5,f6,f7⟩ := facts
  forward [bald_wasm_object.object.Object.relocs,f2,slice,vec,part]

theorem mentions_ {s : Slice Std.U8} (h : s.val.length = 6) : ∃ out, Patcher.mentions patcher 0#usize part .Addend places s = ok (.Ok (),out) ∧ out.val.length = 6 := by
  obtain ⟨out,it,round,rfl,len⟩ := round_ h
  refine ⟨out,?_,len⟩
  unfold Patcher.mentions
  refine take (x := patcher.inputs.objects) rfl (take (x := file) ?_ (take relocs_ (take (x := .Wide (slice [row])) rfl ?_)))
  · obtain ⟨f1,f2,f3,f0,f4,f5,f6,f7⟩ := facts
    forward [f1,vec]
  · unfold Patcher.mentions_loop
    rw [WasmPatch.unroll]
    refine take round ?_
    show loop _ _ = _
    rw [WasmPatch.unroll]
    refine take (x := .done (.Ok (),out)) ?_ rfl
    unfold Patcher.mentions_loop.body
    forward [split_nil]

theorem notes_ : "notes".toByteArray.size ≤ U32.max := Nat.le_trans (m := 20) (by decide +kernel) (by scalar_tac)
theorem name_ : CustomSource.name source = ok (toStr "notes" notes_) := by
  have small : "notes".utf8ByteSize ≤ Usize.max := Nat.le_trans notes_ (by scalar_tac)
  show alloc.string.String.Insts.CoreOpsDerefDerefStr.deref "notes" = _
  simp [alloc.string.String.Insts.CoreOpsDerefDerefStr.deref,alloc.string.String.Insts.CoreBorrowBorrowStr.borrow,small]
  refine congrArg ok (Slice.ext _ _ ?_)
  unfold toStr
  rw [Slice.from_val,Slice.from_val,WasmLink.Meaning.toList_data]
  rfl
theorem named_ : WasmCustomNames.Named "notes" (toStr "notes" notes_) := by
  unfold WasmCustomNames.Named
  rw [WasmCustomNames.literal_utf8]; decide +kernel

theorem patch_ : ∃ v, CustomSections.patch sections source places = ok (.Ok v) ∧ v.val.length = 6 := by
  obtain ⟨b,copy,same⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 source.custom.chunk.bytes (fun _ _ => rfl))
  have six : b.val.length = 6 := by
    have e : b.val = bytes := (congrArg Slice.val same).symm.trans (Slice.from_val _ _)
    rw [e]; rfl
  obtain ⟨out,run,len⟩ := mentions_ (s := b.slice) six
  have plain : describes_own_code (toStr "notes" notes_) = ok false := by
    unfold describes_own_code
    rw [named_.starts (by decide +kernel)]; exact congrArg ok (by decide +kernel)
  have stone : tombstone (toStr "notes" notes_) = ok .Addend := by
    have eq : ∀ (k : String) (hk), CoreLink.spell k.toByteArray = k → core.str.traits.PartialEqStr.eq (toStr "notes" notes_) (toStr k hk) = ok ("notes" == k) := by
      intro k hk is
      simp only [core.str.traits.PartialEqStr.eq]
      rw [Bool.beq_eq_decide_eq]
      exact congrArg ok (decide_eq_decide.mpr (named_.is is))
    unfold tombstone
    rw [eq ".debug_ranges" _ (by decide +kernel),eq ".debug_loc" _ (by decide +kernel),named_.starts (by decide +kernel),named_.starts (by decide +kernel)]
    simp [show ("notes" == ".debug_ranges") = false by decide +kernel,show ("notes" == ".debug_loc") = false by decide +kernel,
      show "notes".startsWith ".debug_" = false by decide +kernel,show "notes".startsWith "llvm.func_attr." = false by decide +kernel]
  have fields : Patcher.custom_fields patcher 0#usize part (toStr "notes" notes_) places b.slice = ok (.Ok (),out) := by
    unfold Patcher.custom_fields
    rw [plain]
    exact take rfl (take stone run)
  refine ⟨⟨out⟩,?_,len⟩
  unfold CustomSections.patch
  exact take name_ (take copy (take rfl (take fields (take rfl rfl))))

/-! ## The link -/

open WasmLink.Meaning (Link Image)
open WasmLink.Meaning.LibraryExample (image out)

def field : WasmLink.Fixup := ⟨1,5,.symbol 0,5⟩
def object_ : WasmLink.ObjectFile := { WasmLink.Meaning.LibraryExample.file with
  module := { WasmLink.Meaning.LibraryExample.file.module with customs := #[⟨"notes",⟨#[1,0,0,0,0,2]⟩⟩] }
  custom := #[#[field]] }
def link : Link := { WasmLink.Meaning.LibraryExample.link with files := #[object_] }
def positions : Positions := ⟨0,#[],{}⟩
def used (f : Nat) (fx : WasmLink.Fixup) : Prop := f = 0 ∧ fx = field

abbrev tables : WasmLink.Meaning.Records := records patcher id
abbrev found := lookups patcher places

theorem names {f fx i} (h : used f fx) (e : fx.target = .symbol i) : f = 0 ∧ i = 0 ∧ fx = field := by
  obtain ⟨rfl,rfl⟩ := h; cases e; exact ⟨rfl,rfl,rfl⟩
theorem symbol_is {s} (h : link.symbol? (0,0) = some s) : s = ⟨"variable",.data,.data 0 0 4,none,2⟩ := by cases h; rfl
theorem referent_ {x} (h : link.referent 0 0 = .ok x) : x = .thing (.data 0 0 0) 0 := by
  rw [show link.referent 0 0 = .ok (.thing (.data 0 0 0) 0) from rfl] at h; cases h; rfl
theorem there : image.at (.data 0 0 0) = some 0 := by simp [WasmLink.Meaning.LibraryExample.at_]
theorem home : tables.at_ 0 0 = (0,0) := by
  show ((look (Patcher.resolve patcher (key (0,0)))).map WasmPatch.row).getD (0,0) = (0,0)
  rw [zero_key,resolve_]; rfl
theorem seen_ : tables.seen found (0,0) = some 0 := by
  show ((find (bald_wasm_values.values.SymbolValues.get patcher.values (key (0,0)))).map (·.val)).or _ = some 0
  rw [zero_key,value_]; rfl
theorem here_ : symbol? patcher (0,0) = some (file,variable_) := by
  unfold symbol?
  rw [objects_]
  simp [show file.symbols.val = [variable_] from Slice.from_val _ _]

theorem tells : tables.Tells found positions link out image used where
  tlsBase := rfl
  kinds := by rintro f fx ⟨_,rfl⟩; decide +kernel
  globals := by rintro f fx i s ⟨_,rfl⟩ k; cases k
  parts := by intro f fx i s c h e x k; obtain ⟨rfl,rfl,rfl⟩ := names h e; rw [symbol_is x] at k; cases k
  bodies := by intro f fx i s h e x k; obtain ⟨rfl,rfl,rfl⟩ := names h e; rw [symbol_is x] at k; cases k
  numbers := by intro f fx i s t offset n h e x _ k; obtain ⟨rfl,rfl,rfl⟩ := names h e; exact absurd (by rw [symbol_is x]) k
  data := by
    intro f fx i s t offset n h e x _ r a
    obtain ⟨rfl,rfl,rfl⟩ := names h e
    cases referent_ r
    cases there.symm.trans a
    rw [ite_eq_right (by decide +kernel),home,symbol_is x,seen_]
    have local_ : found.threadLocal (0,0) = false := by
      show ((symbol? patcher (0,0)).any fun x => x.2.kind.val = 1 && x.2.flags.val &&& 0x100 ≠ 0 && !decide (x.2.flags.val &&& 0x10 ≠ 0)) = false
      rw [here_]; decide +kernel
    refine ⟨rfl,?_,local_.trans (by decide +kernel),fun y => by rw [local_] at y; cases y⟩
    show (((symbol? patcher (0,0)).map fun x => resolved x.1 x.2).getD default).missing = false
    rw [here_]
    decide +kernel
  absolute := by intro f fx i s a h e x r; obtain ⟨rfl,rfl,rfl⟩ := names h e; cases referent_ r
  gone := by
    intro f fx i s h e _ _ _ none_
    obtain ⟨rfl,rfl,rfl⟩ := names h e
    cases there.symm.trans (none_ _ _ rfl)

/-- **The section has the variable's address in its field.** -/
theorem patched : ∃ v, CustomSections.patch sections source places = ok (.Ok v) ∧
    WasmLink.Meaning.Joined positions link image out "notes" ⟨(WasmField.bytes v.val).toArray⟩ ⟨0,0,0⟩ := by
  obtain ⟨v,run,len⟩ := patch_
  refine ⟨v,run,?_⟩
  refine patch_ok (object := id) tells (wide := false) rfl rfl name_ named_ (by decide +kernel) (x := ⟨0,0,0⟩) (c := ⟨"notes",⟨#[1,0,0,0,0,2]⟩⟩) (fixups := [field]) rfl rfl ?_ rfl
    ⟨file,[row],by rw [objects_]; rfl,?_,by decide +kernel⟩ ?_ ?_ ?_ run ?_
  · show WasmField.bytes (slice bytes _).val = _
    rw [show (slice bytes _).val = bytes from Slice.from_val _ _]; decide +kernel
  · show (look (bald_wasm_object.object.Object.relocs file part)).map left = _
    rw [relocs_]; exact congrArg some (Slice.from_val _ _)
  · exact ⟨_,rfl,by decide +kernel,by decide +kernel,trivial⟩
  · intro fx m; exact ⟨rfl,List.mem_singleton.mp m⟩
  · intro fx m
    obtain rfl := List.mem_singleton.mp m
    have asks : positions.request link image 0 "notes" field = .ok {kind := 5,target := some .data,addend := 5,custom := some "notes",shared := true,movable := true,meaning := {address := 0,threadBase := 8}} := by
      unfold Positions.request
      simp only [field,show link.symbol? (0,0) = some ⟨"variable",.data,.data 0 0 4,none,2⟩ from rfl,show link.referent 0 0 = .ok (.thing (.data 0 0 0) 0) from rfl,there]
      rfl
    refine ⟨_,((WasmLink.rule 5).get rfl,5),asks,?_⟩
    rfl
  · show ((⟨(WasmField.bytes v.val).toArray⟩ : ByteArray).extract 0 6).data.toList = _
    have : (WasmField.bytes v.val).length = 6 := by simpa [WasmField.bytes] using len
    simp [ByteArray.data_extract,List.take_of_length_le (Nat.le_of_eq this)]

#print axioms patched
end WasmMentionExample
