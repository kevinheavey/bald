import LinkEagerLive
import LinkSlotRows

/-! Relate a file of the shared eager context to the observations
of one initialized contribution. The relation includes files with
an empty symbol table or an empty nonlocal suffix. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4300000

structure Source (c : FileSymbolContext) (pos : Std.U32) (obj : ObjectFile)
    (s : Symbols) : Prop where
  loaded : c.files.val[pos.val]? = some obj
  ids : c.resolution.file_globals.val[pos.val]? = some s.row
  shape : Slots.Shape s
  boundary : obj.first_global = s.firstGlobal
  length : obj.symbols.val.length = s.rows.length
  entry : ∀ u : Std.Usize, s.firstGlobal.val ≤ u.val → u.val < s.rows.length →
    Slots.Inspect c obj (Slots.index pos) u ∧
      ∃ a, obj.symbols.val[u.val]? = some a ∧ a.st_info &&& 15#u8 ≠ 3#u8 ∧
        a.st_info &&& 15#u8 ≠ 6#u8

variable {r : Request} {j : Job} {l : Layout} {fs : Slice InputFile} {seed : InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {choose : SelectorFn} {b : Slots.Base} {place : Placements} {c : FileSymbolContext}
    {s : Symbols} {pos : Std.U32} {idx : Nat} {bytes : ByteArray} {f : FileInfo}
    {g : bald_resolve_binding.bald_resolve_types.Global} {md : Metadata}

theorem Tables.source (h : Tables b place fs res ps choose r j l addr c)
    (read : readInfoAs 8 1 bytes = .ok f) (parsed : metadata idx bytes .reference f = .ok md)
    (size : bytes.size ≤ Std.Usize.max) (direct : f.sections.size < 0xff00)
    (atFile : fs.val[pos.val]? = some (projectFile seed bytes f))
    (same : SameRows s (collect choose j l g idx bytes f))
    (ids : res.file_globals.val[pos.val]? = some s.row) :
    Source c pos (file b.file (projectFile seed bytes f)) s := by
  have countEq : s.rows.length = Batch.count f := by simp [same.rows,collect]
  have len := names_length read parsed size
  have start : s.firstGlobal.val = firstNonlocal f := by
    rw [same.boundary]
    apply Keys.host_index
    unfold Batch.count at len
    omega
  have decl := declarations parsed
  refine ⟨?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · simp [h.files.objects,fileTable,atFile]
  · change c.resolution.file_globals.slice.val[pos.val]? = _
    rw [h.ids]
    exact ids
  · rw [start,countEq]; omega
  · rw [countEq]; exact (Nat.min_le_right ..).trans decl.count
  · exact UScalar.eq_of_val_eq ((boundary read parsed size _ _).trans start.symm)
  · rw [length,countEq]
  · intro u lo hi
    rw [start] at lo
    rw [countEq] at hi
    exact h.files.use atFile read decl size direct lo hi

end LinkReference.Eager
