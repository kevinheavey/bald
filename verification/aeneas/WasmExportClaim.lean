import WasmExportAll
import WasmTail
import WasmLinkConstants
import WasmLinkExportRows

/-! The exports of symbols that Bald writes are those of the claim. The module comes with what its own sections say about it. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_sections LinkBytes ParseRun WasmExportRow WasmExportList WasmExportOwn
open WasmExportAll WasmTail WasmFramed
open WasmLink.Meaning (StartsAt Refers Assigned Selected Meant)
namespace WasmExportClaim
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the other sections of a module say about its globals. -/
structure Around (m : WasmLink.Module) (a : exports.Addresses) (gs : List Global) : Prop where
  globals : m.globals = moduleGlobals gs
  imported : (WasmLink.Meaning.importsOf m WasmLink.Meaning.isGlobal).size = a.imported.val
  wide : WasmLink.Meaning.wideMemory m = a.memory64
  pointer : a.pointer_type.val = if a.memory64 then 0x7e else 0x7f
  few : a.imported.val+gs.length < 2^32

theorem points_start {m a gs index address} (around : Around m a gs) (small : address < 2^64) (h : Points a gs index address) :
    StartsAt m index address false := by
  obtain ⟨k,g,e,at_,holds⟩ := h
  have lt : k < gs.length := (List.getElem?_eq_some_iff.mp at_).1
  have few := around.few
  rw [Nat.mod_eq_of_lt (by omega)] at e
  subst e
  refine ⟨⟨WasmValues.global g.1,bytes g.2.val⟩,?_,?_,?_⟩
  · unfold WasmLink.Meaning.defined?
    simp only
    rw [around.imported,ite_eq_right (by omega),around.globals]
    simp [moduleGlobals,at_]
  · have type := holds.type
    rw [around.pointer] at type
    simp only [WasmLink.Meaning.pointerType,around.wide]
    cases wide : a.memory64 <;> rw [wide] at type <;> simp [WasmValues.global] at type ⊢
    all_goals exact ⟨by simp [WasmValues.value,type],by omega⟩
  · rw [holds.init]
    unfold number
    split
    · rw [WasmLink.Meaning.constant_i64,Nat.mod_eq_of_lt small]
    · rename_i narrow
      rw [WasmLink.Meaning.constant_i32,Nat.mod_eq_of_lt (holds.small (by simpa using narrow))]

/-- The kind of a symbol, by its number in an object file. -/
def kindOf (k : Std.U8) : WasmLink.SymbolKind :=
  match k.val with
  | 0 => .func | 1 => .data | 2 => .global | 4 => .tag | 5 => .table | _ => .section_

/-- A row for a symbol says what the claim has to know about it. -/
theorem exports_refer {m s gs e x} (around : Around m s.addresses gs) (h : Exports s gs e x) :
    ∃ o y v, s.objects.val[e.2.1.val]? = some o ∧ o.symbols.val[e.2.2.val]? = some y ∧
      bald_wasm_values.values.SymbolValues.get s.values e.2 = ok (some v) ∧ x.2.2.val < 2^32 ∧
      Refers m s.addresses.tls_base.val (y.flags &&& 256#u32 != 0#u32) v.val ((found s.wrapper_ids e.2).map (·.val)) (kindOf y.kind)
        (WasmSections.space x.2.1) x.2.2.val := by
  obtain ⟨_,o,y,v,ho,hy,hv,target⟩ := h
  refine ⟨o,y,v,ho,hy,hv,by scalar_tac,?_⟩
  obtain ⟨label,k,i⟩ := x
  simp only at target ⊢
  generalize ek : k.val = k' at target
  generalize ei : i.val = i' at target ⊢
  cases target with
  | func kind _ => simp only at kind; simpa [kindOf,kind,WasmSections.space,ek] using Refers.func
  | global kind _ => simp only at kind; simpa [kindOf,kind,WasmSections.space,ek] using Refers.global
  | tag kind _ => simp only at kind; simpa [kindOf,kind,WasmSections.space,ek] using Refers.tag
  | table kind _ => simp only at kind; simpa [kindOf,kind,WasmSections.space,ek] using Refers.table
  | data kind p =>
    simp only at kind p
    have small : (if (y.flags &&& 256#u32 != 0#u32) = true then (v.val+(2^64-s.addresses.tls_base.val))%2^64 else v.val) < 2^64 := by
      split
      · exact Nat.mod_lt _ (by decide)
      · scalar_tac
    simpa [kindOf,kind,WasmSections.space,ek] using Refers.data (points_start around small p)

/-! ## The linker's own -/

theorem named_str {s t : String} {h} (named : Named s (toStr t h)) : s = t := by
  apply String.toByteArray_inj.mp
  rw [named]
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simp only [Str.utf8,toStr,Slice.from_val,List.map_map]
  rw [← WasmLink.Meaning.toList_data]
  refine (List.map_congr_left fun b _ => ?_).trans (List.map_id _)
  change UInt8.ofNat b.toNat = b
  simp

/-- The claim has names letter by letter, one for each byte. For ASCII that changes nothing. -/
theorem named_plain : ∀ n ∈ ["__indirect_function_table","__wasm_init_memory","__wasm_call_ctors","__wasm_init_memory_flag","__wasm_apply_data_relocs",
    "__wasm_apply_global_relocs","__wasm_start"], CoreLink.named n = n := by decide +kernel

theorem runtime_name {e : bald_wasm_options.RuntimeExport} {n : Str} {s : String} (h : bald_wasm_options.RuntimeExport.name e = ok n)
    (named : Named s n) : s = match e with
      | .InitTls => "__wasm_init_tls"
      | .IndirectTable => "__indirect_function_table"
      | .Global g => match g with
        | .StackPointer => "__stack_pointer"
        | .InitStackPointer => "__init_stack_pointer"
        | .TlsBase => "__tls_base"
        | .InitTlsBase => "__init_tls_base"
        | .TlsSize => "__tls_size"
        | .TlsAlign => "__tls_align"
        | .MemoryBase => "__memory_base"
        | .TableBase => "__table_base" := by
  unfold bald_wasm_options.RuntimeExport.name at h
  cases e with
  | Global g => cases g <;> cases same h <;> exact named_str named
  | InitTls => cases same h; exact named_str named
  | IndirectTable => cases same h; exact named_str named

/-- What the numbers and the options have to say about exports, for Bald's tables to mean what the claim does. Selection and
layout owe this. `made` is about names that only the linker defines. -/
structure Stands (input : Input) (es : List (String × Ref)) (rs : List (bald_wasm_options.RuntimeExport × Unit)) (memory : Option Str)
    (table : Option Std.U32) (runtime : exports.Runtime) (symbols : exports.Symbols) (gs : List Global)
    (l : WasmLink.Meaning.Link) (m : WasmLink.Module) (im : WasmLink.Meaning.Image) (a : Assigned) (x : Selected) : Prop where
  fits : a.Fits x l im
  base : symbols.addresses.tls_base.val = im.threadBase
  /-- Each export is of a symbol that some reference by this name goes to, or that the linker makes. No file has to mention such a
  name: `--export=__heap_base` is enough. -/
  symbols : ∀ e ∈ es, ∀ o y v, symbols.objects.val[e.2.1.val]? = some o → o.symbols.val[e.2.2.val]? = some y →
    bald_wasm_values.values.SymbolValues.get symbols.values e.2 = ok (some v) →
    (.thing (.made (CoreLink.named e.1)) 0 ∈ l.exported (CoreLink.named e.1) ∧ im.at (.made (CoreLink.named e.1)) = some v.val ∧ WasmLink.Meaning.isMade l.options (kindOf y.kind) (CoreLink.named e.1) = true ∧
      found symbols.wrapper_ids e.2 = none ∧ (y.flags &&& 256#u32 != 0#u32) = false) ∨
    ∃ f i s r, l.symbol? (f,i) = some s ∧ l.referent f i = .ok r ∧ r ∈ l.exported (CoreLink.named e.1) ∧ s.kind = kindOf y.kind ∧
      a.value (x.to f i) = some v.val ∧
      (∀ g j, r = .thing (.func g j) 0 → (found symbols.wrapper_ids e.2).map (·.val) =
        if l.wrapsCommands im.live im.has then im.at (.command (.func g j)) else none) ∧
      (∀ g j, r = .thing (.func g j) 0 → l.wrapsCommands im.live im.has = true → (im.at (.command (.func g j))).isSome = true) ∧
      (∀ n, r = .thing (.made n) 0 → found symbols.wrapper_ids e.2 = none ∧ (l.vacated im (.made n)).isLoaderAddress = false) ∧
      (∀ t offset, r = .thing t offset → s.kind = .data → (y.flags &&& 256#u32 != 0#u32) = l.threadLocal t) ∧
      (∀ n, r = .number n → (y.flags &&& 256#u32 != 0#u32) = false) ∧
      ((y.flags &&& 256#u32 != 0#u32) = true → im.threadBase ≤ v.val) ∧
      -- Data that an export asks for stays.
      (∀ g i p offset, r = .thing (.data g i p) offset → (im.at (.data g i p)).isSome = true)
  fixed : ∀ n v, StartsAt m n v false → WasmLink.Meaning.HoldsAddress m n ⟨.fixed,v⟩
  memory : ∀ n s, memory = some n → Named s n → CoreLink.named s ∈ l.options.memoryNames
  all : input.patcher.opts.export_all = l.options.exportAll
  /-- What the linker makes and exports is under a name that no file defines. -/
  made : ∀ n k i, (n,k,i) ∈
      (table.toList.map fun t => ("__indirect_function_table",WasmLink.Space.table,t.val)) ++
      (input.function_layout.initializer.toList.map fun f => ("__wasm_init_memory",WasmLink.Space.func,f.id.val)) ++
      (input.function_layout.ctors_id.toList.map fun i => ("__wasm_call_ctors",WasmLink.Space.func,i.val)) →
    .thing (.made n) 0 ∈ l.exported n ∧ im.at (.made n) = some i
  flag : ∀ address, initialization_flag input.function_layout = ok (some address) → l.options.exportAll = true →
    .thing (.made WasmLink.Meaning.flagName) 0 ∈ l.exported WasmLink.Meaning.flagName ∧
      im.at (.made WasmLink.Meaning.flagName) = some address.val ∧
      WasmLink.Meaning.isMade l.options .data WasmLink.Meaning.flagName = true
  /-- Parts of the start function have no meaning in the claim. A file that defines such a name is refused. -/
  internal : l.options.exportAll = true → l.exported "__wasm_apply_global_relocs" = [] ∧ l.exported "__wasm_start" = []
  relocates : input.function_layout.data_relocs_id.isSome = true → (WasmLink.Meaning.startup m).loaded.isSome = true
  runtime : ∀ e k i n s, e ∈ rs → Serves runtime e.1 k i → bald_wasm_options.RuntimeExport.name e.1 = ok n → Named s n →
    .thing (.made (CoreLink.named s)) 0 ∈ l.exported (CoreLink.named s) ∧ im.at (.made (CoreLink.named s)) = some i.val ∧
      ∃ kind, WasmLink.Meaning.isMade l.options kind (CoreLink.named s) = true ∧ (kind,WasmSections.space k) ∈
        [(WasmLink.SymbolKind.func,WasmLink.Space.func),(.global,.global),(.table,.table)]

/-- An export as `Exports` wants it. -/
def Right (l : WasmLink.Meaning.Link) (m : WasmLink.Module) (im : WasmLink.Meaning.Image) (e : WasmLink.Export) : Prop :=
  (e.space = .memory ∧ e.index = 0 ∧ e.name ∈ l.options.memoryNames) ∨
    (e.space = .func ∧ e.name = WasmLink.Meaning.relocator ∧ (WasmLink.Meaning.startup m).loaded.isSome = true) ∨ l.Internal e ∨
      Meant l m im (l.wrapsCommands im.live im.has) e

theorem why_right {input es rs memory table runtime symbols gs l m im a x} {row : Row}
    (h : Stands input es rs memory table runtime symbols gs l m im a x) (around : Around m symbols.addresses gs)
    (why : Why input es rs memory table runtime symbols gs row) :
    Right l m im ⟨CoreLink.named row.1,WasmSections.space row.2.1,row.2.2.val⟩ := by
  have made_func {n : String} {i : Nat} (small : i < 2^32) (is : n ∈ WasmLink.Meaning.madeFunctions)
      (h : .thing (.made n) 0 ∈ l.exported n ∧ im.at (.made n) = some i) : Meant l m im (l.wrapsCommands im.live im.has) ⟨n,.func,i⟩ :=
    WasmLink.Meaning.meant_made_func h.1 (by simpa [WasmLink.Meaning.isMade] using is) h.2 small
  cases why with
  | memory n name_ => exact .inl ⟨by simp [WasmSections.space],rfl,h.memory _ _ n name_⟩
  | @table t s is name_ =>
    unfold exports.TABLE at name_
    cases named_str name_
    rw [named_plain _ (by simp)]
    have := h.made "__indirect_function_table" .table t.val (by simp [is])
    exact .inr (.inr (.inr (by
      simpa [WasmSections.space] using WasmLink.Meaning.meant_made_table this.1 (by simp [WasmLink.Meaning.isMade,WasmLink.Meaning.tableName]) this.2 (by scalar_tac))))
  | symbol e_ is =>
    obtain ⟨o,y,v,ho,hy,hv,small,refers⟩ := exports_refer around is
    rcases h.symbols _ e_ o y v ho hy hv with ⟨there,number,made_,alone,own⟩ | which
    · rw [is.1]
      rw [alone,own] at refers
      generalize kindOf y.kind = kind at refers made_
      generalize e1 : row.2.2.val = i at refers small ⊢
      generalize WasmSections.space row.2.1 = space at refers ⊢
      refine .inr (.inr (.inr ?_))
      cases refers with
      | func => exact WasmLink.Meaning.meant_made_func there made_ number small
      | global => exact WasmLink.Meaning.meant_made_global there made_ number small
      | table => exact WasmLink.Meaning.meant_made_table there made_ number small
      | tag => simp [WasmLink.Meaning.isMade] at made_
      | data starts => exact WasmLink.Meaning.meant_made_data there (WasmLink.Meaning.made_apart made_) made_ number (by simpa using starts)
    obtain ⟨f,i,s,r,hs,means,named,kind,value,commands,wrapped,own,threads,fixed,above,placed⟩ := which
    rw [is.1]
    rw [h.base] at refers
    refine .inr (.inr (.inr (WasmLink.Meaning.refers_meant h.fits hs means named value (kind ▸ refers) small commands wrapped
      (fun n e => by simp [(own n e).1]) threads fixed (fun e => ⟨above e,by scalar_tac⟩) h.fixed placed (fun n e => (own n e).2))))
  | flag at_ all name_ kind points =>
    obtain ⟨label,k,i⟩ := row
    unfold exports.FLAG at name_
    cases named_str name_
    rw [named_plain _ (by simp)]
    obtain ⟨mem,number,is⟩ := h.flag _ at_ (h.all ▸ all)
    have starts := points_start around (by scalar_tac) points
    refine .inr (.inr (.inr ?_))
    simp only at kind
    simp only [WasmSections.space,kind]
    exact WasmLink.Meaning.meant_made_data mem (WasmLink.Meaning.made_apart is) is number starts
  | @function n k i s mem name_ =>
    unfold ownFunctions at mem
    simp only [List.mem_append,List.mem_map,Option.mem_toList,Prod.mk.injEq] at mem
    rcases mem with ⟨j,there,rfl,rfl,rfl⟩ | mem
    · cases named_str name_
      rw [named_plain _ (by simp)]
      exact .inr (.inl ⟨by simp [WasmSections.space],rfl,h.relocates (by simp [Option.mem_def.mp there])⟩)
    split at mem
    · rename_i all
      have all : l.options.exportAll = true := h.all ▸ all
      have := h.internal all
      simp only [List.mem_append,List.mem_map,Option.mem_toList,Prod.mk.injEq] at mem
      rcases mem with ⟨j,_,rfl,rfl,rfl⟩ | ⟨j,_,rfl,rfl,rfl⟩ | ⟨j,there,rfl,rfl,rfl⟩
      · cases named_str name_
        rw [named_plain _ (by simp)]
        exact .inr (.inr (.inl ⟨all,by simp [WasmSections.space],this.1,by simp⟩))
      · cases named_str name_
        rw [named_plain _ (by simp)]
        exact .inr (.inr (.inl ⟨all,by simp [WasmSections.space],this.2,by simp⟩))
      · cases named_str name_
        rw [named_plain _ (by simp)]
        obtain ⟨f,at_,rfl⟩ := Option.map_eq_some_iff.mp there
        exact .inr (.inr (.inr (by
          simpa [WasmSections.space] using made_func (by scalar_tac) (by decide)
            (h.made "__wasm_init_memory" .func f.id.val (by simp [at_])))))
    · cases mem
  | constructors is name_ =>
    unfold exports.CTORS at name_
    cases named_str name_
    rw [named_plain _ (by simp)]
    exact .inr (.inr (.inr (by simpa [WasmSections.space] using made_func (by scalar_tac) (by decide) (h.made "__wasm_call_ctors" .func _ (by simp [is])))))
  | @runtime e n row mem label name_ serves =>
    obtain ⟨label',k,i⟩ := row
    obtain ⟨there,number,kind,is,same⟩ := h.runtime e k i n _ mem serves label name_
    simp only [List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at same
    refine .inr (.inr (.inr ?_))
    rcases same with ⟨rfl,space⟩ | ⟨rfl,space⟩ | ⟨rfl,space⟩ <;> simp only [space]
    · exact WasmLink.Meaning.meant_made_func there is number (by scalar_tac)
    · exact WasmLink.Meaning.meant_made_global there is number (by scalar_tac)
    · exact WasmLink.Meaning.meant_made_table there is number (by scalar_tac)

/-- What the claim requires has to be on one of the lists that Bald chooses from. -/
structure Asks (st : WasmLink.Settings) (input : Input) (es : List (String × Ref)) (rs : List (bald_wasm_options.RuntimeExport × Unit))
    (memory : Option Str) (asked : Bool) (table : Option Std.U32) (runtime : exports.Runtime) (l : WasmLink.Meaning.Link) : Prop where
  required : ∀ n ∈ l.required, (∃ e ∈ es, CoreLink.named e.1 = n) ∨ ∃ s, CoreLink.named s = n ∧ ((∃ k, memory = some k ∧ Named s k) ∨
    (∃ f ∈ ownFunctions input.function_layout input.patcher.opts.export_all, Named s f.1) ∨
    (asked = true ∧ input.function_layout.ctors_id.isSome = true ∧ s = "__wasm_call_ctors") ∨
    ∃ e ∈ rs, ¬Omits runtime e.1 ∧ ∀ k, bald_wasm_options.RuntimeExport.name e.1 = ok k → Named s k)
  table : st.exportTable = true → table.isSome = true

theorem named_same {s t : String} {n : Str} (h : Named s n) (g : Named t n) : s = t := String.toByteArray_inj.mp (h.trans g.symm)

/-- What a map of names has for a name is of that name. -/
theorem split_named {V : Type} {k : Str} {hit : Option (String × V)} : ∀ {l : List (String × V)} {x y},
    alloc.collections.btree.map.split alloc.string.String.Insts.CoreBorrowBorrowStr Str.Insts.CoreCmpOrd k l = ok (x,hit,y) →
      ∀ e, hit = some e → e ∈ l ∧ Named e.1 k := by
  intro l
  induction l with
  | nil => intro x y run e is; cases same run; cases is
  | cons entry rest ih =>
    intro x y run e is
    unfold alloc.collections.btree.map.split at run
    obtain ⟨b,letters,run⟩ := bind_ok.mp run
    obtain ⟨o,order,run⟩ := bind_ok.mp run
    cases o with
    | lt =>
      obtain ⟨⟨_,_,_⟩,more,run⟩ := bind_ok.mp run
      cases same run
      exact ⟨List.mem_cons_of_mem _ (ih more e is).1,(ih more e is).2⟩
    | eq =>
      cases same run
      cases is
      have := (core.str.traits.OrdStr.cmp_eq b k).mp order
      exact ⟨by simp,this ▸ (borrowed letters).symm⟩
    | gt => cases same run; cases is

theorem get_named {V : Type} {m : alloc.collections.btree.map.BTreeMap String V alloc.alloc.Global} {k : Str} {v : V}
    (run : alloc.collections.btree.map.BTreeMap.get core.alloc.AllocatorCloneGlobal alloc.string.String.Insts.CoreBorrowBorrowStr
      alloc.string.String.Insts.CoreCmpOrd Str.Insts.CoreCmpOrd m k = ok (some v)) : ∃ e ∈ m.entries, Named e.1 k ∧ e.2 = v := by
  unfold alloc.collections.btree.map.BTreeMap.get alloc.collections.btree.map.BTreeMap.get_key_value at run
  obtain ⟨hit,found_,is⟩ := bind_ok.mp run
  obtain ⟨⟨_,_,_⟩,cut,e⟩ := bind_ok.mp found_
  cases same e
  cases hit with
  | none => cases same is
  | some e =>
    cases same is
    exact ⟨_,(split_named cut _ rfl).1,(split_named cut _ rfl).2,rfl⟩

/-- **Exports.** If the rows go into the export section, they meet the stage of the claim. -/
theorem exports_right {st : WasmLink.Settings} {input : Input} {es : alloc.collections.btree.map.BTreeMap String Ref alloc.alloc.Global}
    {rs : alloc.collections.btree.set.BTreeSet bald_wasm_options.RuntimeExport alloc.alloc.Global} {a : exports.Addresses}
    {globals globals' : alloc.vec.Vec Global} {rows : alloc.vec.Vec Row} {l : WasmLink.Meaning.Link} {m : WasmLink.Module}
    {im : WasmLink.Meaning.Image} {n : Assigned} {x : Selected}
    (run : choose_exports input es rs a globals = ok (.Ok rows,globals')) (around : Around m a globals'.val)
    (section_ : m.exports = moduleExports rows.val)
    (stands : ∀ memory own asked table runtime symbols, Chosen input memory own asked table runtime symbols → symbols.addresses = a →
      Stands input es.entries rs.entries memory table runtime symbols globals'.val l m im n x ∧
        Asks st input es.entries rs.entries memory asked table runtime l) :
    WasmLink.Meaning.Exports st l im m := by
  obtain ⟨memory,own,asked,table,runtime,symbols,chosen,same_,_,why,all,mem,tab,funcs,ctors,runs⟩ := choose_exact run
  obtain ⟨st1,ask⟩ := stands _ _ _ _ _ _ chosen same_
  have there {r : Row} (h : r ∈ rows.val) : (⟨CoreLink.named r.1,WasmSections.space r.2.1,r.2.2.val⟩ : WasmLink.Export) ∈ m.exports := by
    rw [section_,moduleExports]
    exact List.mem_toArray.mpr (List.mem_map.mpr ⟨r,h,rfl⟩)
  refine ⟨fun e he => ?_,fun q hq => ?_,fun yes => ?_⟩
  · rw [section_,moduleExports] at he
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toArray.mp he)
    exact why_right st1 (same_ ▸ around) (why r hr)
  · rcases ask.required q hq with ⟨e,he,rfl⟩ | ⟨t,rfl,⟨k,is,name_⟩ | ⟨f,hf,name_⟩ | ⟨yes,some_,rfl⟩ | ⟨e,he,not,name_⟩⟩
    · obtain ⟨r,hr,is⟩ := all e he
      exact ⟨_,there hr,congrArg CoreLink.named is.1⟩
    · obtain ⟨r,hr,is⟩ := mem k is
      exact ⟨_,there hr,congrArg CoreLink.named (named_same is name_)⟩
    · obtain ⟨r,hr,is⟩ := funcs f hf
      exact ⟨_,there hr,congrArg CoreLink.named (named_same is name_)⟩
    · obtain ⟨r,hr,is⟩ := ctors yes some_
      unfold exports.CTORS at is
      exact ⟨_,there hr,congrArg CoreLink.named (named_str is)⟩
    · rcases runs e he with no | ⟨r,hr,k,label,is⟩
      · exact absurd no not
      · exact ⟨_,there hr,congrArg CoreLink.named (named_same is (name_ k label))⟩
  · rcases tab (ask.table yes) with ⟨r,is,o,y,ho,hy,kind⟩ | ⟨r,hr,is,kind⟩
    · obtain ⟨e,he,name_,rfl⟩ := get_named is
      unfold exports.TABLE at name_
      have name_ := named_str name_
      obtain ⟨r,hr,same1,o',y',v,ho',hy',_,target⟩ := all e he
      cases ho.symm.trans ho'
      cases hy.symm.trans hy'
      refine ⟨_,there hr,(congrArg CoreLink.named (same1.trans name_)).trans (named_plain _ (by simp [WasmLink.Meaning.tableName])),?_⟩
      have number : y.kind.val = 5 := by rw [kind]; rfl
      generalize e1 : r.2.1.val = k at target
      generalize r.2.2.val = i at target
      cases target <;> simp_all [WasmSections.space]
    · unfold exports.TABLE at is
      exact ⟨_,there hr,(congrArg CoreLink.named (named_str is)).trans (named_plain _ (by simp)),by simp [WasmSections.space,kind]⟩

#print axioms exports_refer
#print axioms exports_right
end WasmExportClaim
