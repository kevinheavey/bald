import LinkSlotArrays
import LinkSlotLoop

/-! The eager loop advances through the file map, not the resolution
table. Global IDs can be repeated or in any order. -/
open Aeneas Aeneas.Std Result
open Slots Slots.bald_input_types
open LinkReference.Batch Relr.Extracted.Reader
namespace LinkReference.Slots
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Only ordinary references: a section symbol can require a merge
lookup. No assumption about the initial output arrays is needed. -/
structure Rows (wide : Bool) (c : FileSymbolContext) (f : Std.Usize) (o : ObjectFile)
    (row : Slice GlobalId) (want : Nat → Pair) : Prop where
  file : c.resolution.file_globals.val[f.val]? = some row
  entry : ∀ i : Std.Usize, o.first_global.val ≤ i.val → i.val < o.symbols.val.length →
    ∃ a id, o.symbols.val[i.val]? = some a ∧
      row.val[i.val - o.first_global.val]? = some id ∧
      a.st_info &&& 15#u8 ≠ 3#u8 ∧
      global_slot wide false c (f,o) i id (a.st_info &&& 15#u8,false) = ok (want i.val)

/-- The translated closure uses the relative offset to look up an ID,
then passes the absolute symbol number to the assignment routine. -/
theorem routed (wide : Bool) (c : FileSymbolContext) (f : Std.Usize) (o : ObjectFile)
    {row : Slice GlobalId} {id : GlobalId} {off : Std.Usize} (i : Std.Usize) {ty : Std.U8}
    (mapping : row.val[off.val]? = some id) (plain : ty ≠ 3#u8) :
    assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call
      wide false (BuiltinFn _ _) ((fun _ => ok ()),o,c,f,row) (off,i,ty) =
        global_slot wide false c (f,o) i id (ty,false) := by
  simp [assign_globals.closure.Insts.CoreOpsFunctionFnTupleUsizeUsizeU8PairSymbolValueU8.call,
    BuiltinFn,bald_elf_types.STT_SECTION,plain,Slice.index_usize,mapping]

/-- Translate the file-map lookup and the per-file closure as well as the
iteration. Prefetching is a read-only hint, modeled as returning unit. -/
theorem fill {wide : Bool} {c : FileSymbolContext} {f : Std.Usize} {o : ObjectFile}
    {row : Slice GlobalId} {want : Nat → Pair} (rows : Rows wide c f o row want)
    (bound : o.first_global.val ≤ o.symbols.val.length)
    (vs : Slice SymbolValue) (fs : Slice (Option Std.U8))
    (vl : vs.val.length = o.symbols.val.length) (fl : fs.val.length = o.symbols.val.length) :
    ∃ vs' fs', assign_globals wide false (BuiltinFn _ _) c (f,o) o.first_global
      vs fs (fun _ => ok ()) = ok (vs',fs') ∧
      Written vs vs' o.first_global.val (fun i => (want i).1) ∧
      Written fs fs' o.first_global.val (fun i => some (want i).2) := by
  simp [assign_globals,alloc.vec.Vec.index_usize,rows.file]
  refine fill_suffix ?_ bound vs fs vl fl
  intro off i pos inside
  obtain ⟨a,id,read,mapping,plain,slot⟩ := rows.entry i (by omega) inside
  rw [show i.val - o.first_global.val = off.val by omega] at mapping
  exact ⟨a,read,(routed wide c f o i mapping plain).trans slot⟩

@[simp] theorem source_length (b : Base) (s : Symbols) :
    (source b s).symbols.val.length = s.rows.length := by
  simp [source,Symbols.slice]

private theorem represent {i : Std.Usize} (small : i.val < 2^32) :
    ∃ n : Std.U32, index n = i := by
  let n : Std.U32 := scalar i.val
  have eq : n.val = i.val := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt small)
  exact ⟨n,UScalar.eq_of_val_eq (by simp [index,eq])⟩

theorem normalized (b : Base) {s : Symbols} (valid : Shape s) :
    Rows b.wide (context b s) 0#usize (source b s) s.row (expected b.wide s) := by
  refine ⟨file_row b s,?_⟩
  intro i gl inside
  rw [source_length] at inside
  obtain ⟨n,rfl⟩ := represent (Nat.lt_of_lt_of_le inside valid.count)
  have lt : n.val < s.rows.length := by simpa [index] using inside
  have hit := List.getElem?_eq_getElem lt
  have lower : s.firstGlobal.val ≤ n.val := by simpa [source,index] using gl
  obtain ⟨a,read,plain,slot⟩ := assigned b hit lower
  have mapping : s.row.val[(index n).val - (source b s).first_global.val]? = some (s.redirect n) := by
    simpa [source,index] using Symbols.globalId hit lower
  exact ⟨a,s.redirect n,read,mapping,plain,by simpa [index] using slot⟩

end LinkReference.Slots
