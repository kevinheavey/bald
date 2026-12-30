import WasmPrefixImports
import WasmPrefixFunctions
import WasmPrefixLoader
import WasmLinkWhole
import WasmLinkAssembled

/-! The order of the sections before the globals. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmFramed WasmPrefix
open WasmLink.Tables (Frame Laid customParts present typeSection importSection functionSection tableSection memorySection tagSection)
namespace WasmPrefixSteps
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `dylink.0` is there if a loader needs it: for position-independent code, for shared libraries, and if the loader has to find symbols. -/
theorem loader_exact {x : Prefix} {out p out' p' : Buffer} (run : dylink.write x out p = ok (.Ok (),out',p')) :
    ∃ pic, bald_wasm_options.Options.pic x.opts = ok pic ∧
      ((pic = true ∨ bald_wasm_options.Options.import_dynamic x.opts = ok true ∨ x.libraries.val ≠ []) ∧
        dylink.describe x (.from [] (by simp)) = ok (.Ok (),p') ∧
        ((bytes p'.val).size < 2^32 → out.val.length+(bytes p'.val).size+6 ≤ Std.Usize.max →
          bytes out'.val = bytes out.val ++ (Frame.plain 0 (bytes p'.val)).bytes) ∨
      pic = false ∧ bald_wasm_options.Options.import_dynamic x.opts = ok false ∧ x.libraries.val = [] ∧ out' = out) := by
  have described {r : Result (core.result.Result Unit anyhow.Error × Buffer × Buffer)} (h : r = ok (.Ok (),out',p')) (is : r = (do
      let p1 ← alloc.vec.Vec.clear p
      let (r, p2) ← dylink.describe x p1
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue _ =>
        let output1 ← bald_wasm_image_prefix.bald_wasm_binary.binary.section out 0#u8 (alloc.vec.Vec.deref p2)
        ok (core.result.Result.Ok (), output1, p2)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
        ok (r1, out, p2))) :
      dylink.describe x (.from [] (by simp)) = ok (.Ok (),p') ∧
        ((bytes p'.val).size < 2^32 → out.val.length+(bytes p'.val).size+6 ≤ Std.Usize.max →
          bytes out'.val = bytes out.val ++ (Frame.plain 0 (bytes p'.val)).bytes) := by
    rw [is] at h
    obtain ⟨_,clear,h⟩ := bind_ok.mp h
    cases same clear
    obtain ⟨⟨r,p2⟩,said,h⟩ := bind_ok.mp h
    ask r as ⟨⟩ from h
    obtain ⟨_,sec,h⟩ := bind_ok.mp h
    cases same h
    exact ⟨said,fun small room => finished rfl small room sec⟩
  unfold dylink.write at run
  obtain ⟨pic,hpic,run⟩ := bind_ok.mp run
  refine ⟨pic,hpic,?_⟩
  cases pic with
  | true => exact .inl ⟨.inl rfl,described run rfl⟩
  | false =>
    obtain ⟨loads,hloads,run⟩ := bind_ok.mp run
    cases loads with
    | true => exact .inl ⟨.inr (.inl hloads),described run rfl⟩
    | false =>
      obtain ⟨b,empty,run⟩ := bind_ok.mp run
      have empty := empty_exact empty
      cases b with
      | true => cases same run; exact .inr ⟨rfl,hloads,by simpa using empty.symm,rfl⟩
      | false => exact .inl ⟨.inr (.inr (by intro h; simp [h] at empty)),described run rfl⟩

/-- The custom section with what Bald knows about the module. -/
def described (x : Prefix) (size align entries : Std.U32) (tls : List (Str × Std.U32)) (weak : List ((Str × Str) × (Std.U32 × Str))) : WasmLink.Custom :=
  ⟨"dylink.0",WasmLink.Tables.dylink.put (WasmPrefixLoader.meant x size align entries tls weak)⟩

/-- A file starts with `dylink.0`, or without custom sections if no loader needs it. The section has the size of the data and the number of
table entries, which are zero and those behind the base for a module at a fixed address. -/
theorem loader_laid {x : Prefix} {o0 o1 p1 : Buffer} (header : bytes o0.val = WasmLink.Tables.header)
    (run : dylink.write x o0 (alloc.vec.Vec.new Std.U8) = ok (.Ok (),o1,p1)) :
    Laid (bytes o1.val) (customParts []) ∨ ∃ pic size align entries tls weak, bald_wasm_options.Options.pic x.opts = ok pic ∧
      (if pic then size.val = x.data_end.val ∧ entries.val = x.table_size.val else
        size.val = 0 ∧ entries.val = x.table_size.val-x.opts.module.table_base.val) ∧ dylink.alignment x = ok align ∧ dylink.tls_exports x = ok tls ∧
      dylink.weak_imports x = ok weak ∧
      ((∀ l ∈ x.libraries.val, l.name.toByteArray.size < 2^32) → (∀ e ∈ tls.val, e.1.val.length < 2^32) →
        (∀ i ∈ weak.val, i.1.1.val.length < 2^32 ∧ i.1.2.val.length < 2^32) → (∀ r ∈ x.opts.runtime_paths.val, r.toByteArray.size < 2^32) →
        WasmPrefixLoader.Fits (WasmPrefixLoader.meant x size align entries tls.val weak.val) →
        (WasmLink.Tables.customSection.put (described x size align entries tls.val weak.val)).size < 2^32 →
        (WasmLink.Tables.customSection.put (described x size align entries tls.val weak.val)).size+14 ≤ Std.Usize.max →
        Laid (bytes o1.val) (customParts [described x size align entries tls.val weak.val])) := by
  obtain ⟨pic,_,⟨_,said,wrote⟩ | ⟨_,_,_,rfl⟩⟩ := loader_exact run
  · obtain ⟨pic',size,align,entries,tls,weak,hp,ha,ht,hw,sizes_,contents⟩ := WasmPrefixLoader.describe_exact said
    refine .inr ⟨pic',size,align,entries,tls,weak,hp,sizes_,ha,ht,hw,fun s1 s2 s3 s4 fits small room => ?_⟩
    have is := contents s1 s2 s3 s4 fits (by simp [WasmLink.Tables.customSection,described] at room; simp; omega) p1 rfl
    have is : bytes p1.val = WasmLink.Tables.customSection.put (described x size align entries tls.val weak.val) := by
      simpa [bytes,WasmLink.Tables.customSection,described] using is
    have eight : o0.val.length = 8 := by
      have := congrArg ByteArray.size header
      rw [show WasmLink.Tables.header.size = 8 from rfl] at this; simpa using this
    rw [is] at wrote
    rw [wrote small (by omega),header]
    simpa [customParts,Frame.part,Frame.plain] using WasmLink.Tables.laid_header.frame (Frame.plain_good (id := 0) small)
  · exact .inl (header ▸ WasmLink.Tables.laid_header)

/-- **The start of the file is its header and these sections, in this order.** What each adds is proved apart. -/
theorem emit_exact {x : Prefix} {out p : Buffer} (run : emit x = ok (.Ok (out,p))) :
    ∃ o0 o1 o2 o3 o4 o5 o6 p1 p2 p3 p4 p5 p6 groups memory objects maps imported,
      bytes o0.val = WasmLink.Tables.header ∧ dylink.write x o0 (alloc.vec.Vec.new Std.U8) = ok (.Ok (),o1,p1) ∧
      bald_wasm_types.types.TypeGroups.groups x.types = ok groups ∧ write_types groups o1 p1 = ok (o2,p2) ∧
      bald_wasm_output_kind.memory.Interface.import (core.convert.AsRefBox Str) x.opts.memory_interface = ok memory ∧
      Imports.write ⟨memory,x.memory_type,alloc.vec.Vec.deref x.tables.imports,x.global_imports,x.imports,x.tag_imports,x.import_order⟩ o2 p2 = ok (o3,p3) ∧
      bald_wasm_object.numbering.FinalInputs.objects x.inputs = ok objects ∧ bald_wasm_object.numbering.FinalInputs.rows x.inputs = ok maps ∧
      Functions.write ⟨x.function_layout,x.functions,x.weak_functions,x.wrappers,x.tls_type,x.void_type,alloc.vec.Vec.deref objects,maps⟩ o3 p3 = ok (o4,p4) ∧
      write_tables (alloc.vec.Vec.deref x.tables.definitions) o4 p4 = ok (o5,p5) ∧
      bald_wasm_output_kind.memory.Interface.imported (core.convert.AsRefBox Str) x.opts.memory_interface = ok imported ∧
      (if imported = true then o6 = o5 ∧ p6 = p5 else write_memory x.memory_type o5 p5 = ok (o6,p6)) ∧
      write_tags x.live_tags (alloc.vec.Vec.deref objects) maps o6 p6 = ok (out,p) := by
  unfold emit at run
  obtain ⟨s,start,run⟩ := bind_ok.mp run
  obtain ⟨o0,copy,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,o1,p1⟩,h1,run⟩ := bind_ok.mp run
  ask r as ⟨⟩ from run
  obtain ⟨groups,hg,run⟩ := bind_ok.mp run
  obtain ⟨⟨o2,p2⟩,h2,run⟩ := bind_ok.mp run
  obtain ⟨memory,hm,run⟩ := bind_ok.mp run
  obtain ⟨⟨o3,p3⟩,h3,run⟩ := bind_ok.mp run
  obtain ⟨objects,ho,run⟩ := bind_ok.mp run
  obtain ⟨maps,ht,run⟩ := bind_ok.mp run
  obtain ⟨⟨o4,p4⟩,h4,run⟩ := bind_ok.mp run
  obtain ⟨⟨o5,p5⟩,h5,run⟩ := bind_ok.mp run
  obtain ⟨imported,hi,run⟩ := bind_ok.mp run
  obtain ⟨⟨o6,p6⟩,h6,run⟩ := bind_ok.mp run
  obtain ⟨⟨o7,p7⟩,h7,run⟩ := bind_ok.mp run
  cases same run
  refine ⟨o0,o1,o2,o3,o4,o5,o6,p1,p2,p3,p4,p5,p6,groups,memory,objects,maps,imported,?_,h1,hg,h2,hm,h3,ho,ht,h4,h5,hi,?_,h7⟩
  · obtain ⟨w,made,is⟩ := Straight.result (alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl))
    cases same (made.symm.trans copy)
    have is : o0.slice = s := by simpa using is.symm
    cases same start
    rw [show o0.val = _ from congrArg Slice.val is]
    rfl
  · cases imported with
    | true => cases same h6; exact ⟨rfl,rfl⟩
    | false => exact h6

/-- What `emit` has to be given, in the terms of the Lean linker: groups of encoded types, imports that fit, a type for each function and
tag, and room for all of it. `y` and `f` are its imports and functions. -/
structure Rows (y : Imports) (f : Functions) (groups : Slice (alloc.vec.Vec Std.U8)) (tables : Slice bald_wasm_image_prefix.bald_wasm_types.table_type.TableType)
    (tags : alloc.collections.btree.set.BTreeSet (Std.Usize × Std.Usize) alloc.alloc.Global) (ts : List WasmLink.FuncType) (ns : List Nat) (ks : List Std.U32)
    (total : Nat) : Prop where
  typed : groups.val.length < 2^32 ∧ groups.val.map (fun g => bytes g.val) = ts.map WasmLink.Tables.funcType.put
  imports : WasmPrefixImports.Fits y ∧ y.functions.val.length+y.globals.val.length+y.tags.val.length+y.tables.val.length+1 < 2^32
  /-- The order has each function and tag once. -/
  ordered : (WasmPrefixImports.ordered y).length = y.functions.val.length+y.tags.val.length
  functions : WasmPrefixFunctions.types f = ns.map some ∧ f.layout.function_count.val = ns.length
  defined : tables.val.length < 2^32 ∧ ∀ t ∈ tables.val, WasmValues.Packed t.element
  tagged : tags.entries.map (fun t => WasmPrefixFunctions.tagType f.objects.val f.type_maps.val t.1) = ks.map some ∧ tags.entries.length < 2^32
  small : total < 2^32
  sizes : ∀ n, (typeSection.put ts.toArray).size+(importSection.put (WasmPrefixImports.rows y n).toArray).size+(functionSection.put ns.toArray).size+
    (tableSection.put (tables.val.map meant).toArray).size+(memorySection.put #[limits y.memory_type]).size+
      (tagSection.put (ks.map (·.val)).toArray).size ≤ total

theorem memory_step {o5 o6 p5 p6 : Buffer} {imported : Bool} {m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType} {parts : List WasmLink.Tables.Part}
    (h : Laid (bytes o5.val) parts) (run : if imported = true then o6 = o5 ∧ p6 = p5 else write_memory m o5 p5 = ok (o6,p6))
    (small : (memorySection.put #[limits m]).size < 2^32) (room : o5.val.length+(memorySection.put #[limits m]).size+6 ≤ Std.Usize.max) :
    Laid (bytes o6.val) (parts ++ present [(5,memorySection.part (if imported = true then [] else [limits m]).toArray)]) ∧
      o6.val.length ≤ o5.val.length+(memorySection.put #[limits m]).size+6 := by
  cases imported with
  | true =>
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨step h memorySection 5 (if true = true then [] else [limits m]) (e := true) rfl (by rw [ite_eq_left rfl]; decide +kernel) (by simp [filled]),by omega⟩
  | false =>
    have w := write_memory_exact run small room
    exact ⟨step h memorySection 5 (if false = true then [] else [limits m]) (e := false) rfl (by simpa using small) (by simpa [filled] using w),
      grew (e := false) (id := 5) small (by simpa [filled] using w)⟩

theorem empty_same {α β γ : Type} {l : List α} {m : List β} {f : α → γ} {g : β → γ} (h : l.map f = m.map g) : l.isEmpty = m.isEmpty := by
  have := congrArg List.isEmpty h
  simpa only [List.isEmpty_map] using this

/-- The first sections after custom ones. `n` counts the loader's bases. -/
def first (y : Imports) (tables : Slice bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) (imported : Bool)
    (ts : List WasmLink.FuncType) (ns : List Nat) (ks : List Std.U32) (n : Nat) : List WasmLink.Tables.Part :=
  present [(1,typeSection.part ts.toArray),(2,importSection.part (WasmPrefixImports.rows y n).toArray),(3,functionSection.part ns.toArray),
    (4,tableSection.part (tables.val.map meant).toArray),(5,memorySection.part (if imported = true then [] else [limits y.memory_type]).toArray),
    (13,tagSection.part (ks.map (·.val)).toArray)]

theorem join6 (parts : List WasmLink.Tables.Part) (a b c d e f : UInt8 × Option ByteArray) :
    parts ++ present [a,b,c,d,e,f] = parts ++ present [a] ++ present [b] ++ present [c] ++ present [d] ++ present [e] ++ present [f] := by
  have join (a b : List (UInt8 × Option ByteArray)) : present (a ++ b) = present a ++ present b := by simp [present]
  simp only [List.append_assoc,← join]
  rfl

omit [Calls σ] in
theorem steps_laid {y : Imports} {f : Functions} {groups tables tags} {o1 o2 o3 o4 o5 o6 o7 p1 p2 p3 p4 p5 p6 p7 : Buffer} {imported : Bool}
    (h2 : write_types groups o1 p1 = ok (o2,p2)) (h3 : Imports.write y o2 p2 = ok (o3,p3)) (h4 : Functions.write f o3 p3 = ok (o4,p4))
    (h5 : write_tables tables o4 p4 = ok (o5,p5)) (h6 : if imported = true then o6 = o5 ∧ p6 = p5 else write_memory y.memory_type o5 p5 = ok (o6,p6))
    (h7 : write_tags tags f.objects f.type_maps o6 p6 = ok (o7,p7)) {parts ts ns ks total} (start : Laid (bytes o1.val) parts)
    (ok_ : Rows y f groups tables tags ts ns ks total) (room : o1.val.length+total+36 ≤ Std.Usize.max) :
    ∃ n, Laid (bytes o7.val) (parts ++ first y tables imported ts ns ks n) := by
  obtain ⟨⟨few1,types_⟩,⟨fits,few2⟩,ordered_,⟨fns,count⟩,⟨few4,packed⟩,⟨tags_,few13⟩,small,sizes⟩ := ok_
  have some_ := sizes 0
  have s2 (n) : (importSection.put (WasmPrefixImports.rows y n).toArray).size ≤ total := by have := sizes n; omega
  have w1 := write_types_exact h2 few1 types_ (by omega) (by omega)
  have l1 := grew (by omega) w1
  have f1 := step start typeSection 1 ts (empty_same types_) (by omega) w1
  obtain ⟨n,w2⟩ := WasmPrefixImports.write_exact h3 fits few2 ordered_ (fun n => by have := s2 n; omega) (fun n => by have := sizes n; omega)
  have total_ := sizes n
  have l2 := grew (Nat.lt_of_le_of_lt (s2 n) small) w2
  have f2 := step f1 importSection 2 _ rfl (Nat.lt_of_le_of_lt (s2 n) small) w2
  have code : CoreLink.Codec.u32.put f.layout.function_count.val ++ WasmPrefixFunctions.written (WasmPrefixFunctions.types f) = functionSection.put ns.toArray := by
    rw [fns,WasmPrefixFunctions.written_some,count]
    simp [functionSection,CoreLink.Codec.block,CoreLink.Codec.vec]
    rfl
  have w3 := WasmPrefixFunctions.write_functions_exact h4 (by rw [code]; omega) (by rw [code]; omega)
  rw [code] at w3
  have l3 := grew (by omega) w3
  have f3 := step f2 functionSection 3 ns (by rw [count]; cases ns <;> simp) (by omega) w3
  have w4 := write_tables_exact h5 few4 packed (by omega) (by omega)
  have l4 := grew (by omega) w4
  have f4 := step f3 tableSection 4 (tables.val.map meant) (by simp) (by omega) w4
  obtain ⟨f5,l5⟩ := memory_step f4 h6 (by omega) (by omega)
  have w6 := WasmPrefixFunctions.write_tags_exact h7 tags_ few13 (by omega) (by omega)
  have last : (tagSection.put (ks.map (·.val)).toArray).size < 2^32 := by omega
  have none_ : ks.isEmpty = (ks.map (·.val)).isEmpty := (List.isEmpty_map ..).symm
  have f6 := step (out' := o7) f5 tagSection 13 (ks.map (·.val)) none_ last
  have f7 := f6 w6
  refine ⟨n,?_⟩
  unfold first
  rw [join6]
  exact f7

/-- **What `emit` leaves is the start of a file with these sections.** The rest goes behind it. -/
theorem emit_laid {x : Prefix} {out p : Buffer} (run : emit x = ok (.Ok (out,p))) :
    ∃ o0 o1 p1 groups memory objects maps imported,
      bytes o0.val = WasmLink.Tables.header ∧ dylink.write x o0 (alloc.vec.Vec.new Std.U8) = ok (.Ok (),o1,p1) ∧
      bald_wasm_types.types.TypeGroups.groups x.types = ok groups ∧
      bald_wasm_output_kind.memory.Interface.import (core.convert.AsRefBox Str) x.opts.memory_interface = ok memory ∧
      bald_wasm_object.numbering.FinalInputs.objects x.inputs = ok objects ∧ bald_wasm_object.numbering.FinalInputs.rows x.inputs = ok maps ∧
      bald_wasm_output_kind.memory.Interface.imported (core.convert.AsRefBox Str) x.opts.memory_interface = ok imported ∧
      ∀ {parts ts ns ks total}, Laid (bytes o1.val) parts →
        Rows ⟨memory,x.memory_type,alloc.vec.Vec.deref x.tables.imports,x.global_imports,x.imports,x.tag_imports,x.import_order⟩
          ⟨x.function_layout,x.functions,x.weak_functions,x.wrappers,x.tls_type,x.void_type,alloc.vec.Vec.deref objects,maps⟩
          groups (alloc.vec.Vec.deref x.tables.definitions) x.live_tags ts ns ks total →
        o1.val.length+total+36 ≤ Std.Usize.max →
        ∃ n, Laid (bytes out.val) (parts ++
          first ⟨memory,x.memory_type,alloc.vec.Vec.deref x.tables.imports,x.global_imports,x.imports,x.tag_imports,x.import_order⟩
            (alloc.vec.Vec.deref x.tables.definitions) imported ts ns ks n) := by
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,p1,p2,p3,p4,p5,p6,groups,memory,objects,maps,imported,h0,h1,hg,h2,hm,h3,ho,ht,h4,h5,hi,h6,h7⟩ := emit_exact run
  exact ⟨o0,o1,p1,groups,memory,objects,maps,imported,h0,h1,hg,hm,ho,ht,hi,fun start ok_ room => steps_laid h2 h3 h4 h5 h6 h7 start ok_ room⟩

/-- A module with these tables has these sections. -/
theorem first_early {m : WasmLink.Module} {y : Imports} {tables : Slice bald_wasm_image_prefix.bald_wasm_types.table_type.TableType} {imported : Bool} {ts ns}
    {ks : List Std.U32} {n : Nat} (types : m.types = ts.toArray) (imports : m.imports = (WasmPrefixImports.rows y n).toArray) (functions : m.functions.map (·.type) = ns.toArray)
    (defined : m.tables = (tables.val.map meant).toArray) (memories : m.memories = (if imported = true then [] else [limits y.memory_type]).toArray)
    (tags : m.tags = (ks.map (·.val)).toArray) : first y tables imported ts ns ks n = WasmLink.Tables.early m := by
  unfold first WasmLink.Tables.early
  rw [types,imports,functions,defined,memories,tags]

#print axioms loader_exact
#print axioms loader_laid
#print axioms emit_exact
#print axioms emit_laid
#print axioms first_early
end WasmPrefixSteps
