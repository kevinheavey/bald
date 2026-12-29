import WasmImagePrefix
import WasmSections
import WasmFramed

/-! The sections before the globals, as the Lean linker's codecs write them. -/
set_option linter.unusedSimpArgs false
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_prefix LinkBytes ParseRun WasmFramed
open WasmLink.Tables (Frame)
namespace WasmPrefix
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Contents that have been written follow with their section's name and size. -/
theorem closes {out out' : Buffer} {id : Std.U8} {s : ByteArray} {r : Result Buffer} {p : Buffer} (wrote : Puts (alloc.vec.Vec.from [] (by simp)) s r)
    (rows : r = ok p) (small : s.size < 2^32) (room : out.val.length+s.size+6 ≤ Std.Usize.max)
    (sec : _root_.bald_wasm_binary.binary.section out id (alloc.vec.Vec.deref p) = ok out') :
    bytes out'.val = bytes out.val ++ (Frame.plain (raw id) s).bytes := by
  obtain ⟨w,made,is⟩ := wrote (by simp; omega)
  cases same (made.symm.trans rows)
  exact finished (by simpa [bytes] using is) small room sec

theorem empty_exact {T : Type} {s : Slice T} {b : Bool} (h : core.slice.Slice.is_empty s = ok b) : b = s.val.isEmpty := by
  cases same h
  cases h : s.val <;> simp [Slice.length,h]

/-! ### Types, tables and memory -/

theorem write_types_exact {groups : Slice (alloc.vec.Vec Std.U8)} {ts : List WasmLink.FuncType} {out p out' p' : Buffer}
    (run : write_types groups out p = ok (out',p')) (few : groups.val.length < 2^32)
    (encoded : groups.val.map (fun g => bytes g.val) = ts.map WasmLink.Tables.funcType.put)
    (small : (WasmLink.Tables.typeSection.put ts.toArray).size < 2^32)
    (room : out.val.length+(WasmLink.Tables.typeSection.put ts.toArray).size+6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled groups.val.isEmpty 1 (WasmLink.Tables.typeSection.put ts.toArray) := by
  unfold write_types at run
  obtain ⟨b,empty,run⟩ := bind_ok.mp run
  cases empty_exact empty
  unfold filled
  cases he : groups.val.isEmpty with
  | true => rw [he] at run; cases same run; simp
  | false =>
    rw [he] at run
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    exact closes (WasmSections.types_put groups few ts encoded _) rows small room sec

/-- The same record in the crate that writes the sections. -/
def table (t : bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) : bald_wasm_index_sections.bald_wasm_types.table_type.TableType :=
  ⟨t.element,t.wide,t.minimum,t.maximum⟩

/-- A table as the Lean linker has it. -/
def meant (t : bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) : WasmLink.TableType :=
  WasmTypeWriters.table (WasmSections.table (table t))

theorem table_put (out : Buffer) (t : bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) (packed : WasmValues.Packed t.element) :
    Puts out (WasmLink.Tables.tableType.put (meant t)) (bald_wasm_image_prefix.bald_wasm_types.table_type.TableType.write t out) :=
  (WasmSections.table_put out (table t) packed).as rfl

theorem tables_put (ts : Slice bald_wasm_image_prefix.bald_wasm_types.table_type.TableType) (few : ts.val.length < 2^32)
    (packed : ∀ t ∈ ts.val, WasmValues.Packed t.element) (out : Buffer) :
    Puts out (WasmLink.Tables.tableSection.put (ts.val.map meant).toArray) (bald_wasm_image_prefix.bald_wasm_index_sections.tables out ts) := by
  have first := WasmBytes.uint_put out (UScalar.cast .U32 (Slice.len ts))
  have count : (UScalar.cast .U32 (Slice.len ts)).val = ts.val.length := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt few
  rw [count] at first
  have := first.bind fun w => WasmSections.rows_put (core.iter.traits.iterator.IteratorSliceIter _)
    bald_wasm_image_prefix.bald_wasm_index_sections.tables_loop.body
    bald_wasm_image_prefix.bald_wasm_types.table_type.TableType.write (fun t => WasmLink.Tables.tableType.put (meant t))
    (fun i j w e => by
      have e : core.slice.iter.IteratorSliceIter.next i = _ := e
      simp [bald_wasm_image_prefix.bald_wasm_index_sections.tables_loop.body,e])
    (fun i j x w e => by
      have e : core.slice.iter.IteratorSliceIter.next i = _ := e
      simp [bald_wasm_image_prefix.bald_wasm_index_sections.tables_loop.body,e]) ts.val (fun t m w => table_put w t (packed t m)) ⟨ts,0⟩
    (by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice ts 0) w
  rw [WasmSections.putAll_map] at this
  refine Puts.as (s := WasmLink.Tables.tableSection.put (ts.val.map meant).toArray)
    (by simpa [WasmLink.Tables.tableSection,CoreLink.Codec.block,CoreLink.Codec.vec,CoreLink.Codec.u32,CoreLink.Codec.unsigned] using this) ?_
  have start : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter ts = ok ⟨ts,0⟩ := rfl
  simp only [bald_wasm_image_prefix.bald_wasm_index_sections.tables,lift,Std.bind_ok,start]
  rfl

theorem write_tables_exact {ts : Slice bald_wasm_image_prefix.bald_wasm_types.table_type.TableType} {out p out' p' : Buffer}
    (run : write_tables ts out p = ok (out',p')) (few : ts.val.length < 2^32) (packed : ∀ t ∈ ts.val, WasmValues.Packed t.element)
    (small : (WasmLink.Tables.tableSection.put (ts.val.map meant).toArray).size < 2^32)
    (room : out.val.length+(WasmLink.Tables.tableSection.put (ts.val.map meant).toArray).size+6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ filled ts.val.isEmpty 4 (WasmLink.Tables.tableSection.put (ts.val.map meant).toArray) := by
  unfold write_tables at run
  obtain ⟨b,empty,run⟩ := bind_ok.mp run
  cases empty_exact empty
  unfold filled
  cases he : ts.val.isEmpty with
  | true => rw [he] at run; cases same run; simp
  | false =>
    rw [he] at run
    simp only [Bool.false_eq_true,ite_false] at run ⊢
    obtain ⟨p1,clear,run⟩ := bind_ok.mp run
    obtain ⟨p2,rows,run⟩ := bind_ok.mp run
    obtain ⟨out2,sec,run⟩ := bind_ok.mp run
    cases same run
    cases same clear
    exact closes (tables_put ts few packed _) rows small room sec

def page : bald_wasm_image_prefix.bald_wasm_memory_policy.PageSize → bald_wasm_index_sections.bald_wasm_memory_policy.PageSize
  | .Byte => .Byte | .Standard => .Standard

def growth : bald_wasm_image_prefix.bald_wasm_memory_policy.Growth → bald_wasm_index_sections.bald_wasm_memory_policy.Growth
  | .Unbounded => .Unbounded | .Bounded n => .Bounded n | .Shared n => .Shared n

/-- The same memory there. -/
def memory (m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType) : bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType :=
  ⟨m.initial,growth m.growth,page m.page,m.memory64⟩

/-- A memory as the Lean linker has it. -/
def limits (m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType) : WasmLink.Limits := WasmBytes.limits (WasmSections.memory (memory m))

private theorem byte_page (a : bald_wasm_image_prefix.bald_wasm_memory_policy.PageSize) :
    bald_wasm_image_prefix.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq a .Byte =
      bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq (page a) .Byte := by
  cases a <;> simp [page,bald_wasm_image_prefix.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq,
    bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.Insts.CoreCmpPartialEqPageSize.eq,
    Discriminant.read_discriminant,bald_wasm_image_prefix.bald_wasm_memory_policy.PageSize.read_discriminant,
    bald_wasm_index_sections.bald_wasm_memory_policy.PageSize.read_discriminant]

theorem limits_same (out : Buffer) (m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType) :
    bald_wasm_image_prefix.bald_wasm_binary.binary.memory_type out m =
      bald_wasm_index_sections.bald_wasm_binary.binary.memory_type out (memory m) := by
  unfold bald_wasm_image_prefix.bald_wasm_binary.binary.memory_type bald_wasm_index_sections.bald_wasm_binary.binary.memory_type
  have := byte_page m.page
  obtain ⟨min,growth_,custom,wide⟩ := m
  simp only [bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType.impl.page,
    bald_wasm_index_sections.bald_wasm_memory_policy.MemoryType.impl.page,memory,Std.bind_ok] at this ⊢
  rw [this]
  cases growth_ <;> rfl

theorem memory_same (out : Buffer) (m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType) :
    bald_wasm_image_prefix.bald_wasm_index_sections.memory out m = bald_wasm_index_sections.memory out (memory m) := by
  unfold bald_wasm_image_prefix.bald_wasm_index_sections.memory bald_wasm_index_sections.memory
  exact congrArg (Std.bind (bald_wasm_image_prefix.bald_wasm_binary.binary.uint out 1#u32)) (funext fun w => limits_same w m)

theorem write_memory_exact {m : bald_wasm_image_prefix.bald_wasm_memory_policy.MemoryType} {out p out' p' : Buffer}
    (run : write_memory m out p = ok (out',p')) (small : (WasmLink.Tables.memorySection.put #[limits m]).size < 2^32)
    (room : out.val.length+(WasmLink.Tables.memorySection.put #[limits m]).size+6 ≤ Std.Usize.max) :
    bytes out'.val = bytes out.val ++ (Frame.plain 5 (WasmLink.Tables.memorySection.put #[limits m])).bytes := by
  unfold write_memory at run
  obtain ⟨p1,clear,run⟩ := bind_ok.mp run
  obtain ⟨p2,rows,run⟩ := bind_ok.mp run
  obtain ⟨out2,sec,run⟩ := bind_ok.mp run
  cases same run
  cases same clear
  rw [memory_same] at rows
  exact closes (WasmSections.memory_put _ (memory m)) rows small room sec

#print axioms write_types_exact
#print axioms write_tables_exact
#print axioms write_memory_exact
end WasmPrefix
