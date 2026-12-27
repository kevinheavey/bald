import ApplyX86.Funs
import LinkRepairStore

/-! The Rust SIZE query reads the definition selected by resolution.
This part covers ordinary static symbol tables with no relaxation
deletions or --defsym aliases. -/
open Aeneas Aeneas.Std Result Direct
open Direct.bald_input_types Direct.bald_resolve_types Direct.bald_layout_placement
namespace LinkReference.Dispatch.Sizes
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
set_option linter.concreteInstances false

abbrev index (i : Std.U32) := UScalar.cast .Usize i

def Entry (o : ObjectFile) (id : InputSymbolId) (z : Std.U64) :=
  ∃ s, o.symbols.val[(index id.sym).val]? = some s ∧ s.st_size = z

variable {o : ObjectFile} {id : InputSymbolId} {z : Std.U64}
  {ds : Deletions} {fs : Slice ObjectFile} {r : Resolution}

open Direct.bald_reloc.symbol_size in
theorem entry (hit : Entry o id z) (empty : ds.map.entries = []) :
    closure.Insts.CoreOpsFunctionFnPairShared9ObjectFileInputSymbolIdU64.call
      (some ds) (o,id) = ok z := by
  obtain ⟨s,h,rfl⟩ := hit
  simp [index] at h
  simp [closure.Insts.CoreOpsFunctionFnPairShared9ObjectFileInputSymbolIdU64.call,
    SymbolId.impl.index,h,Slice.index_usize,core.option.Option.filter,
    closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared12Shared11DeletionsBool.call_once,
    Deletions.impl.is_empty,std.collections.hash.map.HashMap.is_empty,empty,
    core.option.Option.and_then]

open Direct.bald_reloc.symbol_size in
theorem localSize (hit : Entry o id z) (empty : ds.map.entries = [])
    (localId : index id.sym < o.first_global) :
    bald_reloc.symbol_size fs o r id (some ds) = ok z := by
  have get := entry hit empty
  obtain ⟨s,h,rfl⟩ := hit
  simp [index] at h localId
  simp [bald_reloc.symbol_size,SymbolId.impl.index,localId,core.slice.Slice.get,h,
    core.option.Option.map_or,
    closure_1.Insts.CoreOpsFunctionFnOnceTupleShared7SymU64.call_once,get]

/-- The runtime global points to the retained symbol, a COMMON
allocation, an ordinary weak reference with no discarded dynamic size,
or an assignment with no ELF symbol size. -/
inductive Winner (fs : Slice ObjectFile) (r : Resolution) (gi : GlobalId) :
    Definition → Std.U64 → Prop
  | defined {dest : InputSymbolId} {file size} :
      fs.val[(index dest.file).val]? = some file →
      Entry file dest size → Winner fs r gi (.Section dest) size
  | common (size align) : Winner fs r gi (.Common size align) size
  | weak : (∀ e ∈ r.discarded_dynamic_sizes.entries, e.1 ≠ gi) → Winner fs r gi .WeakUndef 0#u64
  | absolute (v w k f) : Winner fs r gi (.Absolute v w k f) 0#u64
  | linker : Winner fs r gi .LinkerDefined 0#u64

structure Row (o : ObjectFile) (r : Resolution) (id : InputSymbolId)
    (gi : GlobalId) (g : Global) : Prop where
  global : o.first_global.val ≤ (index id.sym).val
  ids : ∃ row, r.file_globals.val[(index id.file).val]? = some row ∧
    row.val[(index id.sym).val - o.first_global.val]? = some gi
  winner : r.globals.val[(index gi).val]? = some g

variable {gi : GlobalId} {g : Global}

theorem offset (h : Row o r id gi g) :
    ∃ i, index id.sym - o.first_global = ok i ∧
      i.val = (index id.sym).val - o.first_global.val := by
  have bound := h.global
  apply LinkRepair.Extracted.returns
  step*

/-- Rust compares the borrowed global with each key in the map. -/
theorem absent {V : Type} {m : std.collections.hash.map.HashMap GlobalId V}
    (missing : ∀ e ∈ m.entries, e.1 ≠ gi) :
    m.get (core.borrow.Borrow.Blanket GlobalId) GlobalId.Insts.CoreCmpEq gi = ok none := by
  obtain ⟨entries⟩ := m
  simp only [std.collections.hash.map.HashMap.get] at *
  induction entries with
  | nil => rfl
  | cons e entries ih =>
    simp only [List.forall_mem_cons] at missing
    simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket,core.borrow.Borrow.Blanket.borrow,
      GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,Ne.symm missing.1,ih missing.2]

theorem globalSize (hit : Row o r id gi g) (winner : Winner fs r gi g.def z)
    (empty : ds.map.entries = []) (aliases : r.defsym_aliases.val = []) :
    bald_reloc.symbol_size fs o r id (some ds) = ok z := by
  obtain ⟨i,sub,pos⟩ := offset hit
  -- The row starts at first_global, so the checked difference exists.
  have diff := UScalar.sub_equiv (index id.sym) o.first_global
  rw [sub] at diff
  have slot : index id.sym - o.first_global = ok i ∧
      lift (Std.Usize.wrapping_sub (index id.sym) o.first_global) = ok i :=
    ⟨sub, congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr diff.2.2.symm)⟩
  obtain ⟨row,ids,atId⟩ := hit.ids
  have get := hit.winner
  have larger := hit.global
  simp [index] at ids atId get larger
  simp [bald_reloc.symbol_size,SymbolId.impl.index,Nat.not_lt_of_ge larger,FileId.impl.index,
    alloc.vec.Vec.index_usize,ids,slot,core.slice.Slice.get,pos,atId,
    Resolution.impl.is_defsym_alias,alloc.vec.Vec.is_empty,aliases,GlobalId.impl.index,get]
  generalize g.def = d at *
  cases winner with
  | defined find sym =>
    simp [index] at find
    simp [Slice.index_usize,find,entry sym empty]
  | weak missing =>
    simp [absent missing,core.option.Option.unwrap_or]
  | common | absolute | linker => rfl

end LinkReference.Dispatch.Sizes
