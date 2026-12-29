import WasmPrefix

/-! The import section has a row for each import that Bald chose, in its order. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmFramed WasmPrefix
open Aeneas.Std.core.iter.traits.iterator
open WasmLink.Tables (Frame importEntry importSection)
open CoreLink (putAll)
namespace WasmPrefixImports
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The same item in the crate that writes the sections. -/
def item : bald_wasm_image_prefix.bald_wasm_index_sections.Item → _root_.bald_wasm_index_sections.Item
  | .Function ty => .Function ty | .Table ty => .Table (table ty) | .Memory ty => .Memory (memory ty)
  | .Global ty => .Global ty | .Tag ty => .Tag ty

def same_row (i : bald_wasm_image_prefix.bald_wasm_index_sections.Import) : _root_.bald_wasm_index_sections.Import := ⟨i.module,i.name,item i.item⟩

theorem write_same (i : bald_wasm_image_prefix.bald_wasm_index_sections.Import) (out : Buffer) :
    bald_wasm_image_prefix.bald_wasm_index_sections.Import.write i out = _root_.bald_wasm_index_sections.Import.write (same_row i) out := by
  obtain ⟨module,label,it⟩ := i
  cases it with
  | Memory m =>
    simp only [bald_wasm_image_prefix.bald_wasm_index_sections.Import.write,limits_same]
    rfl
  | _ => rfl

/-- A row of the section, as the Lean linker has it. -/
def entry (module label : Str) (it : bald_wasm_image_prefix.bald_wasm_index_sections.Item) : WasmLink.Import :=
  WasmSections.row (same_row ⟨module,label,it⟩)

/-- What the row says fits in its fields. -/
def Good (module label : Str) (it : bald_wasm_image_prefix.bald_wasm_index_sections.Item) : Prop :=
  WasmSections.Fits (same_row ⟨module,label,it⟩)

theorem write_appends {module label : Str} {it} (good : Good module label it) (out : Buffer) :
    Appends out (importEntry.put (entry module label it)) (bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨module,label,it⟩ out) := by
  rw [write_same]
  exact .of (WasmSections.import_put out _ good)

abbrev Item := bald_wasm_image_prefix.bald_wasm_index_sections.Item
abbrev Named := bald_wasm_object.object.Import × Std.U32

def tableRow (t : bald_wasm_object.object.Import × bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) := entry t.1.module t.1.name (.Table t.2)
def globalRow (g : bald_wasm_object.object.Import) := entry g.module g.name (.Global g.ty)
def functionRow (f : Named) := entry f.1.module f.1.name (.Function f.2)
def tagRow (t : Named) := entry t.1.module t.1.name (.Tag t.2)
def memoryRows (x : Imports) : List WasmLink.Import := x.memory.toList.map fun m => entry m.1 m.2 (.Memory x.memory_type)

/-- The function or tag that a place in the order stands for. -/
def picked (x : Imports) (o : Std.U8 × Std.U32) : Option WasmLink.Import :=
  if o.1 = 0#u8 then x.functions.val[o.2.val]?.map functionRow else x.tags.val[o.2.val]?.map tagRow

/-- Functions and tags in their order. -/
def ordered (x : Imports) : List WasmLink.Import :=
  match x.order with
  | none => x.functions.val.map functionRow ++ x.tags.val.map tagRow
  | some o => o.val.filterMap (picked x)

/-- What each import has to fit in. -/
structure Fits (x : Imports) : Prop where
  memory : ∀ m, x.memory = some m → Good m.1 m.2 (.Memory x.memory_type)
  tables : ∀ t ∈ x.tables.val, Good t.1.module t.1.name (.Table t.2)
  globals : ∀ g ∈ x.globals.val, Good g.module g.name (.Global g.ty)
  functions : ∀ f ∈ x.functions.val, Good f.1.module f.1.name (.Function f.2)
  tags : ∀ t ∈ x.tags.val, Good t.1.module t.1.name (.Tag t.2)

theorem globals_append {gs : Slice bald_wasm_object.object.Import} (good : ∀ g ∈ gs.val, Good g.module g.name (.Global g.ty)) (p : Buffer) :
    Appends p (putAll importEntry.put (gs.val.map globalRow)) (write_globals gs p) := by
  have := slice_append gs write_globals_loop.body
    (fun g w => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨g.module,g.name,.Global g.ty⟩ w) (fun g => importEntry.put (globalRow g))
    (fun i j w e => by simp [write_globals_loop.body,e]) (fun i j x w e => by simp [write_globals_loop.body,e,row])
    (fun g m w => write_appends (good g m) w) p
  rw [WasmSections.putAll_map] at this
  exact .started this

theorem picked_append {x : Imports} (fits : Fits x) (o : Std.U8 × Std.U32) (p : Buffer) :
    Appends p (((picked x o).map importEntry.put).getD .empty) (Imports.write_ordered x o.1 (UScalar.cast .Usize o.2) p) := by
  intro room w run
  unfold Imports.write_ordered at run
  have wide : (UScalar.cast .Usize o.2 : Std.Usize).val = o.2.val := widened _
  unfold picked at room ⊢
  split at run <;> rename_i kind
  · rw [ite_eq_left kind] at room ⊢
    obtain ⟨⟨i,ty⟩,at_,run⟩ := bind_ok.mp run
    have at_ := at_slice at_
    rw [wide] at at_
    rw [at_] at room ⊢
    obtain ⟨_,made,run⟩ := bind_ok.mp run
    cases same made
    exact write_appends (fits.functions _ (List.mem_of_getElem? at_)) p room w run
  · rw [ite_eq_right kind] at room ⊢
    obtain ⟨⟨i,ty⟩,at_,run⟩ := bind_ok.mp run
    have at_ := at_slice at_
    rw [wide] at at_
    rw [at_] at room ⊢
    obtain ⟨_,made,run⟩ := bind_ok.mp run
    cases same made
    exact write_appends (fits.tags _ (List.mem_of_getElem? at_)) p room w run

theorem putAll_picked {α β : Type} (code : β → ByteArray) (f : α → Option β) (l : List α) :
    putAll (fun a => ((f a).map code).getD .empty) l = putAll code (l.filterMap f) := by
  induction l with
  | nil => rfl
  | cons a l ih => cases h : f a <;> simp [CoreLink.putAll_cons,h,ih]

theorem ordered_append {x : Imports} (fits : Fits x) (p : Buffer) :
    Appends p (putAll importEntry.put (ordered x)) (Imports.write_functions x p) := by
  obtain ⟨m,mt,ts,gs,fs,tags,order⟩ := x
  unfold Imports.write_functions ordered
  cases order with
  | none =>
    simp only [WasmTypeGroups.putAll_append]
    have first := slice_append fs Imports.write_functions_loop0.body
      (fun f w => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨f.1.module,f.1.name,.Function f.2⟩ w) (fun f => importEntry.put (functionRow f))
      (fun i j w e => by simp [Imports.write_functions_loop0.body,e]) (fun i j ⟨_,_⟩ w e => by simp [Imports.write_functions_loop0.body,e,row])
      (fun f m w => write_appends (fits.functions f m) w)
    have next := slice_append tags Imports.write_functions_loop1.body
      (fun f w => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨f.1.module,f.1.name,.Tag f.2⟩ w) (fun f => importEntry.put (tagRow f))
      (fun i j w e => by simp [Imports.write_functions_loop1.body,e]) (fun i j ⟨_,_⟩ w e => by simp [Imports.write_functions_loop1.body,e,row])
      (fun f m w => write_appends (fits.tags f m) w)
    simp only [WasmSections.putAll_map] at first next
    exact .started ((first p).bind fun w => .started (next w))
  | some o =>
    have := slice_append o (Imports.write_functions_loop2.body m mt ts gs fs tags o)
      (fun a w => Imports.write_ordered ⟨m,mt,ts,gs,fs,tags,some o⟩ a.1 (UScalar.cast .Usize a.2) w)
      (fun a => ((picked ⟨m,mt,ts,gs,fs,tags,some o⟩ a).map importEntry.put).getD .empty)
      (fun i j w e => by simp [Imports.write_functions_loop2.body,e]) (fun i j ⟨_,_⟩ w e => by simp [Imports.write_functions_loop2.body,e,lift])
      (fun a _ w => picked_append fits a w) p
    rw [putAll_picked] at this
    exact .started this

/-- Everything that the module imports. The loader's bases, which are the first globals, come before functions. -/
def rows (x : Imports) (bases : Nat) : List WasmLink.Import :=
  memoryRows x ++ (x.tables.val.map tableRow ++ ((x.globals.val.take bases).map globalRow ++ (ordered x ++ (x.globals.val.drop bases).map globalRow)))

theorem count_exact {x : Imports} {n : Std.U32} (run : Imports.count x = ok n)
    (few : x.functions.val.length+x.globals.val.length+x.tags.val.length+x.tables.val.length+1 < 2^32) :
    n.val = x.functions.val.length+x.globals.val.length+x.tags.val.length+x.memory.toList.length+x.tables.val.length := by
  have cast {T : Type} (s : Slice T) (h : s.val.length < 2^32) : (UScalar.cast .U32 (Slice.len s)).val = s.val.length := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt h
  have bit : (core.convert.num.FromU32Bool.from (core.option.Option.is_some x.memory)).val = x.memory.toList.length := by
    cases x.memory <;> rfl
  have one : x.memory.toList.length ≤ 1 := by cases x.memory <;> simp
  unfold Imports.count at run
  obtain ⟨_,e,run⟩ := bind_ok.mp run; cases same e
  obtain ⟨_,e,run⟩ := bind_ok.mp run; cases same e
  obtain ⟨_,a,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run; cases same e
  obtain ⟨_,b,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run; cases same e
  obtain ⟨_,c,run⟩ := bind_ok.mp run
  obtain ⟨_,e,run⟩ := bind_ok.mp run; cases same e
  have a := summed (by first | exact .inl a | exact .inr a) (cast x.functions (by omega)) (cast x.globals (by omega)) (by omega)
  have b := summed (by first | exact .inl b | exact .inr b) a (cast x.tags (by omega)) (by omega)
  have c := summed (by first | exact .inl c | exact .inr c) b bit (by omega)
  exact summed (by first | exact .inl run | exact .inr run) c (cast x.tables (by omega)) (by omega)

theorem write_exact {x : Imports} {out p out' p' : Buffer} (run : Imports.write x out p = ok (out',p')) (fits : Fits x)
    (few : x.functions.val.length+x.globals.val.length+x.tags.val.length+x.tables.val.length+1 < 2^32)
    (full : (ordered x).length = x.functions.val.length+x.tags.val.length)
    (small : ∀ n, (importSection.put (rows x n).toArray).size < 2^32)
    (room : ∀ n, out.val.length+(importSection.put (rows x n).toArray).size+6 ≤ Std.Usize.max) :
    ∃ n, bytes out'.val = bytes out.val ++ filled (rows x n).isEmpty 2 (importSection.put (rows x n).toArray) := by
  unfold Imports.write at run
  obtain ⟨count,hcount,run⟩ := bind_ok.mp run
  have hcount := count_exact hcount few
  have length (n) : (rows x n).length = count.val := by
    rw [hcount]
    simp [rows,memoryRows,full]
    omega
  have put (n) : importSection.put (rows x n).toArray = CoreLink.Codec.u32.put count.val ++ putAll importEntry.put (rows x n) := by
    rw [← length n]
    simp [importSection,CoreLink.Codec.block,CoreLink.Codec.vec,CoreLink.Codec.u32,CoreLink.Codec.unsigned]
  split at run
  · rename_i zero
    cases same run
    refine ⟨0,?_⟩
    have : rows x 0 = [] := List.length_eq_zero_iff.mp ((length 0).trans (by simp [zero]))
    simp [this,filled]
  rename_i nonzero
  have some_ (n) : (rows x n).isEmpty = false := by
    have := length n
    have : count.val ≠ 0 := fun h => nonzero (UScalar.eq_of_val_eq (by simpa using h))
    cases h : rows x n <;> simp_all
  obtain ⟨p1,clear,run⟩ := bind_ok.mp run
  cases same clear
  obtain ⟨p2,h2,run⟩ := bind_ok.mp run
  obtain ⟨⟨o,p3⟩,h3,run⟩ := bind_ok.mp run
  have mem : o = x.memory ∧ (match x.memory with
      | none => ok p2
      | some m => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨m.1,m.2,.Memory x.memory_type⟩ p2) = ok p3 := by
    cases h : x.memory with
    | none => rw [h] at h3; cases same h3; exact ⟨rfl,rfl⟩
    | some m =>
      rw [h] at h3
      obtain ⟨_,a,h3⟩ := bind_ok.mp h3
      cases same h3
      exact ⟨rfl,a⟩
  obtain ⟨rfl,wrote3⟩ := mem
  obtain ⟨_,e,run⟩ := bind_ok.mp run
  cases same e
  obtain ⟨p4,h4,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨n,_,run⟩ := bind_ok.mp run
  obtain ⟨s,front,run⟩ := bind_ok.mp run
  obtain ⟨p5,h5,run⟩ := bind_ok.mp run
  obtain ⟨p6,h6,run⟩ := bind_ok.mp run
  obtain ⟨t,back,run⟩ := bind_ok.mp run
  obtain ⟨p7,h7,run⟩ := bind_ok.mp run
  obtain ⟨out2,sec,run⟩ := bind_ok.mp run
  cases same run
  have front : s.val = x.globals.val.take n.val := by
    change core.slice.index.SliceIndexRangeToUsizeSlice.index _ _ = _ at front
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index at front
    split at front
    · cases same front; simp [List.slice]
    · simp at front
  have back : t.val = x.globals.val.drop n.val := by
    change core.slice.index.SliceIndexRangeFromUsizeSlice.index _ _ = _ at back
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index at back
    split at back
    · cases same back; simp [Slice.drop]
    · simp at back
  have tables_ := slice_append x.tables Imports.write_loop.body
    (fun t w => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨t.1.module,t.1.name,.Table t.2⟩ w) (fun t => importEntry.put (tableRow t))
    (fun i j w e => by simp [Imports.write_loop.body,e]) (fun i j ⟨_,_⟩ w e => by simp [Imports.write_loop.body,e,row])
    (fun t m w => write_appends (fits.tables t m) w)
  simp only [WasmSections.putAll_map] at tables_
  have memory_ (w : Buffer) : Appends w (putAll importEntry.put (memoryRows x)) (match x.memory with
      | none => ok w
      | some m => bald_wasm_image_prefix.bald_wasm_index_sections.Import.write ⟨m.1,m.2,.Memory x.memory_type⟩ w) := by
    unfold memoryRows
    cases h : x.memory with
    | none => exact .done w
    | some m => simpa [putAll] using write_appends (fits.memory m h) w
  have all := (Appends.of (WasmBytes.uint_put (alloc.vec.Vec.from [] (by simp)) count)).bind fun w => (memory_ w).bind fun w => (tables_ w).bind fun w =>
    (globals_append (gs := s) (fun g m => fits.globals g (List.mem_of_mem_take (front ▸ m))) w).bind fun w => (ordered_append fits w).bind fun w =>
      globals_append (gs := t) (fun g m => fits.globals g (List.mem_of_mem_drop (back ▸ m))) w
  refine ⟨n.val,?_⟩
  have total := put n.val
  conv_rhs at total => simp only [rows,WasmTypeGroups.putAll_append,← front,← back]
  rw [some_,filled]
  simp only [Bool.false_eq_true,ite_false]
  have wrote := all (by
    have := room n.val
    rw [← total]
    simp
    omega) p' (bind_ok.mpr ⟨_,h2,bind_ok.mpr ⟨_,wrote3,bind_ok.mpr ⟨_,h4,bind_ok.mpr ⟨_,h5,bind_ok.mpr ⟨_,h6,h7⟩⟩⟩⟩⟩)
  exact finished (by
    rw [total]
    simpa [bytes] using wrote) (small n.val) (room n.val) sec

#print axioms picked_append
#print axioms write_exact
end WasmPrefixImports
