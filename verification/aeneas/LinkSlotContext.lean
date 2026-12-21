import LinkSlotRefines
import LinkBatchSymbols

/-! Build a single resolution for every symbol index in an input. The
normalized defining file has one slot per reference, like the size view.
An absolute definition at address zero is still a surviving definition.
Read the global ID from the file map before entering the Rust routine. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types Slots.bald_resolve_types
open LinkReference.Batch Relr.Extracted.Reader
namespace LinkReference.Slots
set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

structure Base where
  context : FileSymbolContext
  file : ObjectFile

private def blank : Global := by
  repeat' first | exact default | exact ⟨0⟩ | constructor!

private def one {α : Type} (x : α) : Slice α := ⟨1,.cons x .nil,by scalar_tac⟩

private def sym (t : Destination) : Slots.bald_elf_abi.Sym :=
  let sectionId := if t.weak_undefined then 0#u16 else if t.address = 0#u64 then 65521#u16 else 1#u16
  ⟨1#u32,17#u8,0#u8,sectionId,t.address,t.size⟩

private def global (s : Symbols) (n : Std.U32) : Global :=
  let t := s.rows[n.val]?.join.getD Binding.nullTarget
  { blank with «def» := if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ }

def source (b : Base) (s : Symbols) : ObjectFile :=
  { b.file with first_global := s.firstGlobal, symbols := s.slice sym }

def context (b : Base) (s : Symbols) : FileSymbolContext :=
  { b.context with
    files := one (source b s)
    resolution := { b.context.resolution with
      gc_dead_globals := ⟨0,.nil,Nat.zero_le _⟩
      file_globals := ⟨one s.row⟩
      values := ⟨s.slice (·.address)⟩
      globals := .from (s.ids.map (global s)) (by simpa [Symbols.ids] using s.fits) } }

/-- The ordinary eager path. Lazy locals, wide addresses and mixed
symbol types are excluded. The caller has indexed a non-section symbol. -/
def lookupAt (c : FileSymbolContext) (f : Std.Usize) (file : ObjectFile) (n : Std.U32) :
    Result (SymbolValue × Std.U8) := do
  let i := index n
  let entry ← Slice.index_usize file.symbols i
  let ty ← Slots.bald_elf_abi.Sym.impl.sym_type entry
  let offset ← i - file.first_global
  let row ← Slice.index_usize c.resolution.file_globals.slice f
  let id ← Slice.index_usize row offset
  global_slot false false c (f,file) i id (ty,false)

private theorem difference (i first : Std.Usize) (le : first.val ≤ i.val) :
    ∃ offset, i - first = ok offset ∧ offset.val = i.val - first.val := by
  apply LinkRepair.Extracted.returns
  step*

/-- Correspondence for arbitrary file numbers, symbol numbers and global
IDs. The row is indexed relative to the file's local/global boundary. -/
theorem routed {c : FileSymbolContext} {o : ObjectFile} {f : Std.Usize}
    {n : Std.U32} {a : Slots.bald_elf_abi.Sym} {row : Slice GlobalId} {id : GlobalId}
    (read : o.symbols.val[(index n).val]? = some a)
    (gl : o.first_global.val ≤ (index n).val)
    (file : c.resolution.file_globals.val[f.val]? = some row)
    (mapping : row.val[(index n).val - o.first_global.val]? = some id) :
    lookupAt c f o n =
      global_slot false false c (f,o) (index n) id (a.st_info &&& 15#u8,false) := by
  obtain ⟨off,run,atOff⟩ := difference (index n) o.first_global gl
  have ids : Slice.index_usize c.resolution.file_globals.slice f = ok row := by
    change c.resolution.file_globals.slice.val[f.val]? = some row at file
    simp [Slice.index_usize,Slice.getElem?_Usize_eq,file]
  simp only [lookupAt,Slice.index_usize,Slice.getElem?_Usize_eq,read,bind_ok,
    Slots.bald_elf_abi.Sym.impl.sym_type,run]
  rw [Slice.index_usize,Slice.getElem?_Usize_eq] at ids
  rw [ids,bind_ok,atOff,mapping,bind_ok]

def lookup (c : FileSymbolContext) := lookupAt c 0#usize

variable {s : Symbols} {t : Destination} {n : Std.U32}

private theorem definition (hit : s.rows[n.val]? = some (some t)) :
    (global s n).def = if t.weak_undefined then .WeakUndef else .Section ⟨0#u32,n⟩ := by
  simp [global,hit]

theorem live (b : Base) (hit : s.rows[n.val]? = some (some t)) :
    Live (context b s) n (global s n) t.address := by
  refine ⟨?_,?_,?_,?_⟩
  · have clear : (context b s).resolution.gc_dead_globals.val = [] := rfl
    simp [swept,clear]
  · simp [context,alloc.vec.Vec.val,alloc.vec.Vec.from,index,Symbols.idAt hit]
  · change (s.slice (·.address)).val[(index n).val]?.getD 0#u64 = _
    simp [index,Symbols.entry (·.address) hit]
  · rw [definition hit]
    split <;> simp

theorem normal (b : Base) (hit : s.rows[n.val]? = some (some t))
    (weak : t.weak_undefined → t.address.val = 0) :
    Static (context b s) (source b s) (index n) (global s n).def t.address (Symbols.flag t) := by
  have read : (source b s).symbols.val[(index n).val]? = some (sym t) := by
    simpa [source,index] using Symbols.entry sym hit
  rw [definition hit,Symbols.flag]
  split
  · rename_i undef
    have zero : t.address = 0#u64 := UScalar.eq_of_val_eq (weak undef)
    rw [zero]
    exact .weak (noSection read (.inl (by simp [sym,undef])))
  · rename_i defined
    by_cases nz : t.address = 0#u64
    · rw [nz]
      refine .winner (o := source b s) ?_ (noSection read (.inr (by simp [sym,nz,defined])))
      change [source b s][(UScalar.cast .Usize 0#u32).val]? = _
      have zero : (UScalar.cast .Usize 0#u32).val = 0 := by scalar_tac
      rw [zero]; rfl
    · exact .placed nz

theorem assigned (b : Base) (hit : s.rows[n.val]? = some (some t))
    (gl : s.firstGlobal.val ≤ n.val) (weak : t.weak_undefined → t.address.val = 0) :
    lookup (context b s) (source b s) n = ok (t.address,Symbols.flag t) := by
  have src : (source b s).symbols.val[(index n).val]? = some (sym t) := by
    simpa [source,index] using Symbols.entry sym hit
  have ids : (context b s).resolution.file_globals.val[(0#usize).val]? = some s.row := by
    change [s.row][(0#usize).val]? = _
    have z : (0#usize).val = 0 := by scalar_tac
    rw [z];rfl
  have ty : (sym t).st_info &&& 15#u8 ≠ 6#u8 := by
    change 17#u8 &&& 15#u8 ≠ 6#u8
    decide
  unfold lookup
  rw [routed (id := n) src (by simpa [source,index] using gl) ids
    (by simpa [source,index] using Symbols.globalId hit gl)]
  exact assign (live b hit) ty (normal b hit weak)

end LinkReference.Slots
