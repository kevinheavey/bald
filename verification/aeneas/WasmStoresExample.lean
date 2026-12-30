import RunForward
import WasmPatchCases
import WasmPatchStores
import WasmLinkLibraryExample

/-! The patcher of the shared library in `WasmLinkLibraryExample`, for which the assumptions of the proofs about addresses in data hold together. A
variable's address is stored in data and in a thread-local. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_patch WasmPatchCases WasmPatch RunForward
open WasmLink.Meaning (Records Loader)
open WasmLink.Meaning.LibraryExample (link image out stored)
namespace WasmStoresExample
set_option linter.unusedSimpArgs false
-- Each overflow mode has its own spelling of a sum.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

def variable_ : bald_wasm_object.object.Symbol := { symbol with kind := 1#u8, flags := 2#u32 }

/-- The relocation for the variable's address. -/
def pointer : bald_wasm_object.object.Reloc := ⟨5#u8, 4#usize, 0#u32, 0#i64⟩

def file : bald_wasm_object.object.Object := { object with
  symbols := vec [variable_]
  relocations := .Wide (vec [pointer, pointer])
  data := vec [{ chunk with relocs := ⟨0#usize, 1#usize⟩ }, { chunk with relocs := ⟨1#usize, 2#usize⟩, tls := true }] }

/-- Memory starts where global 0 says, and the table entries where global 1 does. The block of thread-locals is 8 bytes behind. -/
def patcher : Patcher := { WasmPatchCases.patcher with
  opts := { options with module := { options.module with kind := .Shared }, threading := .SharedMemory }
  inputs := ⟨vec [file], slice [vec [9#u32]], vec [true]⟩
  values := ⟨⟨slice [0#usize, 1#usize], vec [0#u64]⟩, none⟩
  address_limit := 4294967295#u64
  tls_base := 8#u64
  data_addrs := ⟨slice [0#usize, 2#usize], vec [some 0#u64, some 8#u64]⟩
  resolution_cache := .Narrow ⟨slice [0#usize, 1#usize], vec [core.num.U64.MAX]⟩ }
def bases : stores.Bases := ⟨0#u32, 1#u32, 1#usize, false⟩
def data : Slice Key := slice [(0#usize, 0#usize), (0#usize, 1#usize)]

theorem split_ {α : Type} (x : α) (xs : List α) (h) : core.slice.Slice.split_first (Slice.from (x::xs) h) =
    ok (some (x,Slice.from xs (by simp at h; omega))) := by
  unfold core.slice.Slice.split_first
  split
  · next e => rw [Slice.from_val] at e; cases e
  · next e => rw [Slice.from_val] at e; cases e; rfl
theorem split_nil {α : Type} (h) : core.slice.Slice.split_first (Slice.from ([] : List α) h) = ok none := by
  unfold core.slice.Slice.split_first
  split
  · rfl
  · next e => rw [Slice.from_val] at e; cases e

theorem facts : patcher.inputs.objects = vec [file] ∧ file.data = vec [{ chunk with relocs := ⟨0#usize, 1#usize⟩ }, { chunk with relocs := ⟨1#usize, 2#usize⟩, tls := true }] ∧
    file.relocations = .Wide (vec [pointer, pointer]) ∧ file.symbols = vec [variable_] ∧
    bald_wasm_options.Options.multithreaded patcher.opts = ok true ∧ patcher.values = ⟨⟨slice [0#usize, 1#usize], vec [0#u64]⟩, none⟩ ∧
    patcher.address_limit = 4294967295#u64 ∧ patcher.tls_base = 8#u64 ∧ patcher.data_addrs = ⟨slice [0#usize, 2#usize], vec [some 0#u64, some 8#u64]⟩ ∧
    patcher.resolution_cache = .Narrow ⟨slice [0#usize, 1#usize], vec [core.num.U64.MAX]⟩ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The loops have the patcher field by field. -/
theorem again : (⟨patcher.opts,patcher.inputs,patcher.custom_offsets,patcher.call_imports,patcher.values,patcher.dynamic_got,patcher.got,patcher.table_ids,patcher.custom_strings,patcher.strings,patcher.address_limit,patcher.tls_base,patcher.tls_debug,patcher.data_addrs,patcher.function_ids,patcher.defs,patcher.resolution_cache,patcher.weak_start,patcher.weak_end,patcher.signature_stub_ids,patcher.synthetic_global_indices⟩ : Patcher) = patcher := rfl

/-- One step of a program. -/
theorem pointer_ : (⟨pointer.kind,pointer.offset,pointer.index,pointer.addend⟩ : bald_wasm_object.object.Reloc) = pointer := rfl

theorem take {α β : Type} {m : Result α} {k : α → Result β} {x : α} {r : Result β} (h : m = ok x) (rest : k x = r) : (m >>= k) = r := by
  rw [h, bind_tc_ok]; exact rest

theorem resolve_ : Patcher.resolve patcher (0#usize,0#usize) = ok (0#usize,0#usize) := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  forward [Patcher.resolve,f10,slice,vec,bald_wasm_values.values.FrozenResolution.resolve,bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index,
    bald_ragged_table.RaggedTable.row,U64.Insts.Bald_wasm_valuesValuesResolutionValue.decode,core.option.Option.unwrap_or_else]
  rw [ite_eq_right (by decide +kernel)]
  simp [Patcher.resolve.closure.Insts.CoreOpsFunctionFnOnceTuplePairUsizeUsize.call_once,bald_wasm_object.numbering.FinalInputs.impl.objects]
  rfl


theorem limits : (0#u64 &&& 4294967295#u64 : Std.U64) = 0#u64 ∧ (IScalar.hcast .U64 0#i64 : Std.U64) = 0#u64 ∧ core.num.U64.wrapping_add 0#u64 0#u64 = 0#u64 ∧
    (0#u64 != core.num.U64.MAX) = true := by decide +kernel

theorem target_ : stores.Patcher.target_address patcher bases (0#usize,0#usize) pointer.addend = ok (.Ok (.BasePlus 0#u32 0#u64)) := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  obtain ⟨l1,l2,l3,l4⟩ := limits
  forward [stores.Patcher.target_address,show patcher.dynamic_got = ⟨[],false⟩ from rfl,f1,f4,f6,f7,bases,pointer,vec,slice,l1,l2,l3,l4,variable_,symbol]

theorem stored_ : stores.Patcher.stored patcher bases 0#usize pointer = ok (.Ok (some (.BasePlus 0#u32 0#u64))) := by
  unfold stores.Patcher.stored
  refine take (x := true) rfl ?_
  rw [ite_eq_left rfl]
  refine take (x := 0#usize) ?_ (take resolve_ (take (x := true) ?_ ?_))
  · forward [pointer,bald_wasm_object.object.Reloc.impl.index]
  · show bald_wasm_output_kind.OutputKind.pic .Shared = ok true
    simp [bald_wasm_output_kind.OutputKind.pic,bald_wasm_output_kind.OutputKind.shared]
  rw [ite_eq_left rfl]
  refine take (x := false) rfl (take (x := false) ?_ ?_)
  · simp [anyhow.__private.not,Bool.Insts.Anyhow__privateNotBool.not,bases]
  rw [ite_eq_right (by decide)]
  refine take target_ ?_
  simp [core.result.Result.map,core.option.Option.Some.constructor,core.option.Option.Some.constructor.call_once]

theorem place_ : Patcher.place patcher 0#usize (some 0#usize) pointer.offset = ok (.Ok 4#u64) ∧ Patcher.place patcher 0#usize (some 1#usize) pointer.offset = ok (.Ok 12#u64) := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  constructor
  · forward [Patcher.place,show pointer.offset = 4#usize from rfl,f9,slice,vec,bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index,bald_ragged_table.RaggedTable.row]
  · forward [Patcher.place,show pointer.offset = 4#usize from rfl,f9,slice,vec,bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index,bald_ragged_table.RaggedTable.row]

theorem others : ∃ o, stores.Patcher.stores patcher bases data false = ok (.Ok o) ∧ o.val = [(4#u64, .BasePlus 0#u32 0#u64)] := by
  refine ⟨vec [(4#u64, .BasePlus 0#u32 0#u64)],?_,Slice.from_val _ _⟩
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  set_option maxRecDepth 100000 in
  forward [stores.Patcher.stores,stores.Patcher.stores_loop0,stores.Patcher.stores_loop0.body,data,slice,vec,f1,f2,f3,f4,f5,stores.Patcher.stores_of,
    chunk,split_,split_nil,stores.Patcher.stores_of_loop,stores.Patcher.stores_of_loop.body,again,pointer_,stored_,place_]

theorem locals : ∃ o, stores.Patcher.stores patcher bases data true = ok (.Ok o) ∧ o.val = [(4#u64, .BasePlus 0#u32 0#u64)] := by
  refine ⟨vec [(4#u64, .BasePlus 0#u32 0#u64)],?_,Slice.from_val _ _⟩
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  set_option maxRecDepth 100000 in
  forward [stores.Patcher.stores,stores.Patcher.stores_loop0,stores.Patcher.stores_loop0.body,data,slice,vec,f1,f2,f3,f4,f5,stores.Patcher.stores_of,
    chunk,split_,split_nil,stores.Patcher.stores_of_loop,stores.Patcher.stores_of_loop.body,again,pointer_,stored_,place_]
  -- A sum that may overflow stops the first round.
  all_goals rw [f8]
  set_option maxRecDepth 100000 in
  all_goals forward [stores.Patcher.stores_loop0.body,stores.Patcher.stores_loop0_loop0.body,f1,f2,f3,f4,f5]

/-! ## The tables -/

/-- The fields of the data. -/
def used (f : Nat) (fx : WasmLink.Fixup) : Prop := f = 0 ∧ fx = ⟨4,5,.symbol 0,0⟩

theorem relocs_ : (∃ t, bald_wasm_object.object.Object.relocs file { chunk with relocs := ⟨0#usize, 1#usize⟩ } = ok (.Wide t) ∧ t.val = [pointer]) ∧
    ∃ t, bald_wasm_object.object.Object.relocs file { chunk with relocs := ⟨1#usize, 2#usize⟩, tls := true } = ok (.Wide t) ∧ t.val = [pointer] := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  constructor <;> refine ⟨slice [pointer],?_,Slice.from_val _ _⟩
  · forward [bald_wasm_object.object.Object.relocs,f3,slice,vec]
  · forward [bald_wasm_object.object.Object.relocs,f3,slice,vec]

theorem data_ : data.val = [(0#usize,0#usize),(0#usize,1#usize)] := Slice.from_val _ _
theorem objects_ : patcher.inputs.objects.val = [file] := Slice.from_val _ _
theorem segments_ : file.data.val = [{ chunk with relocs := ⟨0#usize, 1#usize⟩ }, { chunk with relocs := ⟨1#usize, 2#usize⟩, tls := true }] := Slice.from_val _ _
theorem symbols_ : file.symbols.val = [variable_] := Slice.from_val _ _

theorem chunk_ : chunk? patcher (0#usize,0#usize) = some ({ chunk with relocs := ⟨0#usize, 1#usize⟩ },[pointer]) ∧
    chunk? patcher (0#usize,1#usize) = some ({ chunk with relocs := ⟨1#usize, 2#usize⟩, tls := true },[pointer]) := by
  obtain ⟨⟨t,r1,e1⟩,u,r2,e2⟩ := relocs_
  unfold chunk? fields
  rw [objects_]
  constructor
  · show (file.data.val[0]?).bind (fun c => ((look (bald_wasm_object.object.Object.relocs file c)).map left).bind fun l => some (c,l)) = _
    rw [segments_]
    simp only [List.getElem?_cons_zero,Option.bind_some,r1,look_ok,Option.map_some]
    simp [left,e1]
  · show (file.data.val[1]?).bind (fun c => ((look (bald_wasm_object.object.Object.relocs file c)).map left).bind fun l => some (c,l)) = _
    rw [segments_]
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,r2,look_ok,Option.map_some]
    simp [left,e2]

abbrev tables : Records := records patcher id

theorem zero_key : key (0,0) = (0#usize,0#usize) := key_row (0#usize,0#usize)

theorem value_ : bald_wasm_values.values.SymbolValues.get patcher.values (0#usize,0#usize) = ok (some 0#u64) := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  obtain ⟨l1,l2,l3,l4⟩ := limits
  forward [bald_wasm_values.values.SymbolValues.get,f6,vec,slice,l4]

theorem address_ : (do
      let s ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index patcher.data_addrs 0#usize
      let x ← Slice.index_usize s 0#usize
      ok x) = ok (some 0#u64) ∧ (do
      let s ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index patcher.data_addrs 0#usize
      let x ← Slice.index_usize s 1#usize
      ok x) = ok (some 8#u64) := by
  obtain ⟨f1,f2,f3,f4,f5,f6,f7,f8,f9,f10⟩ := facts
  constructor <;> forward [f9,slice,vec,bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index,bald_ragged_table.RaggedTable.row]

theorem reads : tables.pic = true ∧ tables.shared = true ∧ tables.threads = true ∧ tables.resolve (0,0) = (0,0) ∧ tables.value (0,0) = some 0 ∧
    tables.address 0 0 = some 0 ∧ tables.address 0 1 = some 8 := by
  have i0 : index 0 = 0#usize := index_val 0#usize
  have i1 : index 1 = 1#usize := index_val 1#usize
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · show (look (bald_wasm_output_kind.OutputKind.pic .Shared)).getD false = true
    simp [bald_wasm_output_kind.OutputKind.pic,bald_wasm_output_kind.OutputKind.shared]
  · show (look (bald_wasm_output_kind.Threading.Insts.CoreCmpPartialEqThreading.eq .SharedMemory .SharedMemory)).getD false = true
    simp [bald_wasm_output_kind.Threading.Insts.CoreCmpPartialEqThreading.eq]
  · show (look (ok true)).getD false = true
    rfl
  · show ((look (Patcher.resolve patcher (key (0,0)))).map WasmPatch.row).getD (0,0) = (0,0)
    rw [zero_key,resolve_]; rfl
  · show (find (bald_wasm_values.values.SymbolValues.get patcher.values (key (0,0)))).map (·.val) = some 0
    rw [zero_key,value_]; rfl
  · show (find (do
      let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index patcher.data_addrs (index 0)
      let x ← Slice.index_usize s' (index 0)
      ok x)).map (·.val) = _
    rw [i0,address_.1]; rfl
  · show (find (do
      let s' ← bald_ragged_table.RaggedTable.Insts.CoreOpsIndexIndexUsizeSlice.index patcher.data_addrs (index 0)
      let x ← Slice.index_usize s' (index 1)
      ok x)).map (·.val) = _
    rw [i0,i1,address_.2]; rfl

theorem segment_ {f s n info bytes fixups} (h : image.at (.data f s 0) = some n) (seg : link.segment? f s = some (info,bytes,fixups)) :
    f = 0 ∧ (s = 0 ∧ n = 0 ∨ s = 1 ∧ n = 8) ∧ fixups = [⟨4,5,.symbol 0,0⟩] ∧ WasmLink.Meaning.Segment.strings info = false ∧ bytes.size = 8 := by
  rw [WasmLink.Meaning.LibraryExample.at_] at h
  simp only [reduceCtorEq,ite_false,WasmLink.Meaning.Thing.data.injEq,and_true] at h
  split at h
  · next e => obtain ⟨rfl,rfl⟩ := e; cases h; cases seg; exact ⟨rfl,.inr ⟨rfl,rfl⟩,rfl,by decide +kernel,by decide +kernel⟩
  split at h
  · next e => obtain ⟨rfl,rfl⟩ := e; cases h; cases seg; exact ⟨rfl,.inl ⟨rfl,rfl⟩,rfl,by decide +kernel,by decide +kernel⟩
  · cases h

theorem stands : Stands patcher id link image (0#usize,0#usize) 0 0 0 [⟨4,5,.symbol 0,0⟩] ∧ Stands patcher id link image (0#usize,1#usize) 0 1 8 [⟨4,5,.symbol 0,0⟩] := by
  obtain ⟨c0,c1⟩ := chunk_
  obtain ⟨_,_,threads,_,_,a0,a1⟩ := reads
  have own_ (k : Key) (b) (h : ((file.data.val[k.2.val]?).any (·.tls)) = b) (z : k.1 = 0#usize) : own patcher id k = b := by
    unfold own
    rw [objects_,threads,z,Bool.and_true]
    exact h
  constructor
  · refine ⟨rfl,rfl,by simp [WasmLink.Meaning.LibraryExample.at_],a0,?_,?_⟩
    · intro c rs h; rw [c0] at h; cases h; rfl
    · rw [own_ _ false (by rw [segments_]; rfl) rfl]; decide +kernel
  · refine ⟨rfl,rfl,by simp [WasmLink.Meaning.LibraryExample.at_],a1,?_,?_⟩
    · intro c rs h; rw [c1] at h; cases h; rfl
    · rw [own_ _ true (by rw [segments_]; rfl) rfl]; decide +kernel

theorem segments : Segments (bases := bases) patcher id link image data.val where
  all := by
    intro f s n info bytes fixups h seg
    obtain ⟨rfl,which,rfl,_⟩ := segment_ h seg
    rw [data_]
    rcases which with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨_,.head _,stands.1⟩
    · exact ⟨_,.tail _ (.head _),stands.2⟩
  only_ := by
    intro k m _
    rw [data_] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨0,0,0,_,_,_,rfl,stands.1⟩
    · exact ⟨0,1,8,_,_,_,rfl,stands.2⟩

theorem limit : WasmField.Limit false patcher.address_limit := rfl

/-- What a loader gives: nothing but its bases. -/
theorem given_ (t) : (loader patcher bases).given t = none := by
  show (find (global patcher.dynamic_got (key t))).map (·.val) = none
  have : global patcher.dynamic_got (key t) = ok none := by
    simp [global,show patcher.dynamic_got = ⟨[],false⟩ from rfl,alloc.collections.btree.map.BTreeMap.get,alloc.collections.btree.map.BTreeMap.get_key_value,
      alloc.collections.btree.map.split]
  rw [find_ok this]; rfl

theorem inside : ∀ k ∈ data.val, own patcher id k = true → ∀ x ∈ rowsOf patcher id bases k, patcher.tls_base.val ≤ x.1 := by
  intro k m own_ x mx
  rw [data_] at m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · rw [stands.1.threads] at own_; exact absurd own_ (by decide +kernel)
  · unfold rowsOf rowOf at mx
    rw [chunk_.2] at mx
    simp only [Option.map_some,Option.getD_some,List.filterMap_cons,List.filterMap_nil] at mx
    obtain ⟨_,_,_,_,_,a0,a1⟩ := reads
    rw [show (records patcher id).address (0#usize : Std.Usize).val (1#usize : Std.Usize).val = some 8 from a1] at mx
    split at mx
    · cases mx
    · next e =>
      obtain rfl := List.mem_singleton.mp mx
      split at e
      · obtain ⟨v,_,rfl⟩ := Option.map_eq_some_iff.mp e
        show 8 ≤ 8+4
        decide
      · cases e

theorem spans {t a x} (h : image.at t = some a) (span : link.span? t a = some x) :
    t = .data 0 0 0 ∧ x = ⟨some (.data 0 0 0),0,8,false⟩ ∨ t = .data 0 1 0 ∧ x = ⟨some (.data 0 1 0),8,8,false⟩ := by
  rw [WasmLink.Meaning.LibraryExample.at_] at h
  split at h
  · next e => subst e; revert span; unfold WasmLink.Meaning.Link.span?; simp only [show WasmLink.Meaning.threadName ≠ WasmLink.Meaning.flagName by decide +kernel,ite_false]; nofun
  split at h
  · next e => subst e; cases h; cases span
  split at h
  · next e => subst e; cases h; cases span; exact .inr ⟨rfl,rfl⟩
  split at h
  · next e => subst e; cases h; cases span; exact .inl ⟨rfl,rfl⟩
  · cases h

theorem whole : WasmLink.Meaning.Whole (.replicate 8 0) 0 [⟨4,5,.symbol 0,0⟩] :=
  ⟨_,_,_,0,rfl,rfl,by decide,by decide +kernel,by decide +kernel,trivial⟩

theorem claimed (n : Nat) : link.claim image 0 (some n) ⟨4,5,.symbol 0,0⟩ = .ok (.stored (n+4) (.data 0 0 0) 0) := by rfl

theorem names {f i} (h : Records.Names used f i) : f = 0 ∧ i = 0 := by
  obtain ⟨fx,⟨rfl,rfl⟩,e⟩ := h; cases e; exact ⟨rfl,rfl⟩
theorem uses {f i role} (h : Records.Uses used f i role) : f = 0 ∧ i = 0 ∧ role = .address := by
  obtain ⟨fx,format,⟨rfl,rfl⟩,e,k⟩ := h; cases e; cases k; exact ⟨rfl,rfl,rfl⟩
theorem slotless {f i near} (h : Records.Addressed used f i near) : False := by
  obtain ⟨fx,format,⟨rfl,rfl⟩,e,k⟩ := h; cases near <;> cases k
theorem symbol_ {s} (h : link.symbol? (0,0) = some s) : s = ⟨"variable",.data,.data 0 0 4,none,2⟩ := by cases h; rfl
theorem means (near) : link.address 0 0 near = .ok (.thing (.data 0 0 0) 0) := by cases near <;> rfl
theorem home : tables.at_ 0 0 = (0,0) := reads.2.2.2.1

theorem same_ {x} {near} (h : link.address 0 0 near = .ok x) : x = .thing (.data 0 0 0) 0 := by rw [means] at h; cases h; rfl

theorem name_ : symbol? patcher (0,0) = some (file,variable_) := by
  unfold symbol?
  rw [objects_]
  simp [symbols_]

theorem loads : (loader patcher bases).Fits tables link out image (fun i => WasmLink.Meaning.importedGlobal? out i) used where
  wide := by decide +kernel
  limit := by decide +kernel
  movable := by decide +kernel
  given := by
    intro f i t offset h x
    obtain ⟨rfl,rfl⟩ := names h
    cases same_ x
    rw [ite_eq_right (by decide +kernel)]
    exact ⟨given_ _,by decide +kernel⟩
  own _ _ _ _ _ _ := given_ _
  memory _ := by decide +kernel
  table _ := by decide +kernel
  moves := by
    intro f i s h _ _
    obtain ⟨rfl,rfl⟩ := names h
    refine ⟨fun _ _ _ _ => ?_,⟨fun _ x => ?_,fun x => ?_⟩⟩
    rotate_left
    · cases same_ x
    · cases same_ x
    rw [home]
    show (decide (0 = bases.own.val) || (symbol? patcher (0,0)).any fun x => decide (x.2.flags.val &&& 0x200 = 0 ∧ x.2.flags.val &&& 0x10 = 0)) = true
    rw [name_]
    decide +kernel
  func := by
    intro f i s h x _
    obtain ⟨rfl,rfl⟩ := names h
    rw [home,symbol_ x]
    show (((symbol? patcher (0,0)).map fun x => resolved x.1 x.2).getD default).func = true ↔ _
    rw [name_]
    decide +kernel
  value := by
    intro f i s h x k
    obtain ⟨rfl,rfl⟩ := names h
    rw [symbol_ x] at k; cases k
  data := by
    intro f i s h _ _ t offset x _ _
    obtain ⟨rfl,rfl⟩ := names h
    cases same_ x
    simp [WasmLink.Meaning.LibraryExample.at_]

theorem fits : tables.Fits link out image used where
  movable := reads.1
  shared := reads.2.1
  threads _ := reads.2.2.1
  tlsBase := rfl
  tableBase := by decide +kernel
  types := by rintro f fx n t o ⟨_,rfl⟩ h; cases h
  calls := by intro f i c n h; cases (uses h).2.2
  globals := by intro f i c n h; cases (uses h).2.2
  tables := by intro f i t o s n h; cases (uses h).2.2
  tags := by intro f i t n h; cases (uses h).2.2
  slots := by intro f i near t offset n h; exact (slotless h).elim
  numbered := by intro f i near x s h; exact (slotless h).elim
  noSlot := by intro f i near n s h; exact (slotless h).elim
  trapSlots := by intro f i near t n h; exact (slotless h).elim
  addresses := by
    intro f i near t offset n s h _ _ x _ v
    obtain ⟨rfl,rfl⟩ := names h
    cases same_ x
    rw [home] at v ⊢
    rw [reads.2.2.2.2.1] at v
    cases v
    refine ⟨fun m hm => ?_,?_⟩
    · simp [WasmLink.Meaning.LibraryExample.at_] at hm; subst hm; rfl
    · show (((symbol? patcher (0,0)).map fun x => resolved x.1 x.2).getD default).threadLocal = _ ∧
        (((symbol? patcher (0,0)).map fun x => resolved x.1 x.2).getD default).missing = false
      rw [name_]
      decide +kernel
  numbers := by intro f i near a n h x; obtain ⟨rfl,rfl⟩ := names h; cases same_ x
  absent := by rintro f i near n s fx _ _ ⟨rfl,rfl⟩ e _ _ _ x; cases e; cases same_ x
  outside := by intro f i t offset n s h _ _ x loader; obtain ⟨rfl,rfl⟩ := names h; cases same_ x; cases loader
  own := by
    intro f i near x h _ m
    exact absurd m (by decide +kernel)
  places := by
    intro f s n h
    rw [WasmLink.Meaning.LibraryExample.at_] at h
    simp only [reduceCtorEq,ite_false,WasmLink.Meaning.Thing.data.injEq,and_true] at h
    split at h
    · next e => obtain ⟨rfl,rfl⟩ := e; cases h; exact reads.2.2.2.2.2.2
    split at h
    · next e => obtain ⟨rfl,rfl⟩ := e; cases h; exact reads.2.2.2.2.2.1
    · cases h
  stores := by
    intro f s n info bytes fixups fx c h seg m claim _ bits v size
    obtain ⟨rfl,which,rfl,_⟩ := segment_ h seg
    obtain rfl := List.mem_singleton.mp m
    rw [claimed] at claim
    cases claim
    cases size
    refine ⟨0,by simp [WasmLink.Meaning.LibraryExample.at_],?_⟩
    rw [show WasmLink.Meaning.addressOf out (.data 0 0 0) 0 0 = ⟨.memory,0⟩ by decide +kernel]
    rcases which with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact WasmLink.Meaning.LibraryExample.holds.1
    · exact WasmLink.Meaning.LibraryExample.holds.2

/-- **The addresses of the data and of the thread-local are listed**, each once, and the data's is one that the claim leaves to start-up code. -/
theorem listed : ∃ o1 o2, stores.Patcher.stores patcher bases data false = ok (.Ok o1) ∧ stores.Patcher.stores patcher bases data true = ok (.Ok o2) ∧
    WasmLink.Meaning.Listed tables (loader patcher bases) link image (o1.val.map view) (o2.val.map view) ∧ (o1.val.map view).Pairwise (·.1 ≠ ·.1) ∧
    ∀ x ∈ o1.val.map view, link.StoredIn image x.1 := by
  obtain ⟨o1,r1,e1⟩ := others
  obtain ⟨o2,r2,e2⟩ := locals
  refine ⟨o1,o2,r1,r2,?_,?_,?_⟩
  · exact listed_ok limit segments r1 (fun _ => r2) rfl inside
  · refine apart_ok limit segments (by rw [data_]; decide +kernel) r1 nofun ?_ ?_
    · intro t u a b x y ht hu ne sx sy
      rcases spans ht sx with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases spans hu sy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact absurd rfl ne
      · exact .inl (by decide)
      · exact .inr (.inl (by decide))
      · exact absurd rfl ne
    · intro f s info bytes fixups seg
      match f, s with
      | 0, 0 => cases seg; exact ⟨fun _ => by decide +kernel,.replicate 8 0,rfl,whole⟩
      | 0, 1 => cases seg; exact ⟨fun _ => by decide +kernel,.replicate 8 0,rfl,whole⟩
      | 0, _+2 => cases seg
      | _+1, _ => cases seg
  · refine others_ok (out := out) (used := used) (look := fun i => WasmLink.Meaning.importedGlobal? out i) limit segments r1 ?_ ?_ ?_
    · exact loads
    · exact fits
    · intro f s n info bytes fixups fx h seg m
      obtain ⟨rfl,_,rfl,_⟩ := segment_ h seg
      obtain rfl := List.mem_singleton.mp m
      exact ⟨⟨rfl,rfl⟩,_,claimed n⟩

#print axioms listed
end WasmStoresExample
