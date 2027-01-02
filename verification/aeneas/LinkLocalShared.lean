import LinkLocalDirectory

/-! The translated local loop can run against the full placement
table. This preserves the exact values and flag bytes produced by
the original single-file call, even on unused and dropped symbols. -/
open Aeneas Aeneas.Std Result
open Locals LinkPlan LinkObjects LinkLayout LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Defining LinkReference.Eager
open bald_resolve_binding.bald_resolve_types
open _root_.Slots (FileSymbolContext)
namespace LinkReference.LocalValue
set_option maxHeartbeats 4400000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {out bytes : ByteArray} {idx : Nat} {f : FileInfo}
    {c : FileSymbolContext} {s : Symbols} {choose : SelectorFn} {g : Global} {o : Object}

theorem shared_visits (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (read : readInfoAs 8 1 bytes = .ok f) (size : bytes.size ≤ Std.Usize.max)
    (decl : Declarations idx bytes f o)
    (same : SameRows s (collect choose j (layout j) g idx bytes f)) (shape : Slots.Shape s)
    (table : (directory c).val[(Slots.index (fileId j idx)).val]? =
      some (Locals.bald_layout_placement.Placements.pack (tabulate f (fileCell j (layout j) idx)))) (wide : Bool) :
    (input j (layout j) idx bytes f).SameVisits (shared c j idx bytes f) wide s := by
  intro i before
  have inside := before.trans_le shape.boundary
  have valid : i.val < Batch.count f := by
    simpa only [same.rows,collect,List.length_map,List.length_range] using inside
  have bound := (Nat.lt_min.mp valid).2
  have slot := Array.getElem?_eq_getElem bound
  obtain ⟨a,key,decoded,_,field,_⟩ := Binding.read_projected size read slot
  have spec := file_row (idx := idx) ready image (i := i)
    (Nat.lt_of_lt_of_le bound decl.count) (loaded decoded valid) field
  have eq := spec.same (file := 0#usize) (ctx := (shared c j idx bytes f).context)
    (pos := (shared c j idx bytes f).pos) (by decide) rfl (same_slot c j idx bytes f).2 rfl table
  change evaluate _ _ (source bytes f) i = _ at eq
  simp only [input,shared] at eq ⊢
  simp only [eager.visit,eq]

theorem shared_assignment {ps : List NamePart} {fs : Slice InputFile}
    {addr : NameAddress} {res : NativeTable} {seed : InputFile} {b : Slots.Base}
    (h : Tables b (forFiles j fs) fs res ps choose r j (layout j) addr c)
    (ready : prepare r = .ok j) (image : Implements j (layout j) out)
    (pos : (files j)[(fileId j idx).val]? = some idx)
    (obj : fs.val[(fileId j idx).val]? = some (projectFile seed bytes f))
    (read : readInfoAs 8 1 bytes = .ok f) (size : bytes.size ≤ Std.Usize.max)
    (decl : Declarations idx bytes f o) (same : SameRows s (collect choose j (layout j) g idx bytes f))
    (null : choose j (layout j) g none false = ok (.resolved Binding.nullTarget)) (shape : Slots.Shape s) :
    (shared c j idx bytes f).assign b.wide s = (input j (layout j) idx bytes f).assign b.wide s := by
  have localRows := agrees ready image read size decl same null shape b.wide
  exact localRows.same_assignment shape
    (shared_visits ready image read size decl same shape (in_directory h pos obj) b.wide)

end LinkReference.LocalValue
