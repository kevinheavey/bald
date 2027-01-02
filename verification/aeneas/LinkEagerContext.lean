import LinkEagerGlobals
import LinkDefiningReader
import LinkReadyTable

/-! Assemble one input for the eager loop. The selected globals and
the file-to-global vectors come from the SIZE resolution. Evaluate
the translated selectors once in global ID order, including names
which will never have a relocation. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types _root_.Slots.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

abbrev Placements := Nat → Slice _root_.Slots.bald_layout_placement.Placement

def placementRows (fs : Slice InputFile) (place : Placements) :=
  Slice.from ((List.range fs.val.length).map (fun i => _root_.Slots.bald_layout_placement.Placements.pack (place i))) (by simp)

def address (o : Option Destination) := (o.getD Binding.nullTarget).address

def install (b : Slots.Base) (place : Placements) (fs : Slice InputFile)
    (res : NativeTable) (gs : Slice Global) (vs : Slice Std.U64) : FileSymbolContext :=
  { b.context with
    files := fileTable b.file fs
    resolution := { b.context.resolution with
      gc_dead_globals := ⟨0,.nil,Nat.zero_le _⟩
      file_globals := ⟨res.file_globals.slice⟩
      globals := ⟨gs⟩
      values := ⟨vs⟩ }
    layout := { b.context.layout with
      sections := { b.context.layout.sections with
        placements := ⟨placementRows fs place⟩ } } }

def setup (b : Slots.Base) (place : Placements) (fs : Slice InputFile)
    (res : NativeTable) (ps : List NamePart) (choose : SelectorFn)
    (r : Request) (j : Job) (l : Layout) (addr : NameAddress) : Result FileSymbolContext := do
  let gs ← bindings res.globals.slice
  let targets ← readTargets ps choose r j l addr
  let vs ← asSlice (targets.map address)
  ok (install b place fs res gs vs)

structure Tables (b : Slots.Base) (place : Placements) (fs : Slice InputFile)
    (res : NativeTable) (ps : List NamePart) (choose : SelectorFn)
    (r : Request) (j : Job) (l : Layout) (addr : NameAddress) (c : FileSymbolContext) : Prop where
  run : setup b place fs res ps choose r j l addr = ok c
  files : Files b.file fs c
  placements : ∀ i, i < fs.val.length → c.layout.sections.placements.val[i]? = some (_root_.Slots.bald_layout_placement.Placements.pack (place i))
  ids : c.resolution.file_globals.slice = res.file_globals.slice
  kept : c.resolution.gc_dead_globals.val = []
  globals : Bindings fs res.globals.slice c.resolution.globals.slice
  values : c.resolution.values.val = (nameTargets ps choose r j l addr).map address
  count : c.resolution.values.val.length = res.globals.val.length

variable {r : Request} {j : Job} {l : Layout} {fs : Slice InputFile} {base : InputFile}
    {lld : Bool} {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {total : Std.U32} {choose : SelectorFn}

theorem tables (ready : prepare r = .ok j) (host : Binding.InMemory r) (fits : FitsFiles j)
    (files : Loaded base r j fs) (resolved : Resolved lld r j addr ps total res.globals.slice)
    (read : readTargets ps choose r j l addr = ok (nameTargets ps choose r j l addr))
    (len : (nameTargets ps choose r j l addr).length = total.val)
    (b : Slots.Base) (place : Placements) :
    ∃ c, Tables b place fs res ps choose r j l addr c := by
  have size : (joinedNames ps).length = total.val := by simpa [nameTargets] using len
  obtain ⟨gs,copied⟩ := mapped ready host fits files resolved size
  have bound : ((nameTargets ps choose r j l addr).map address).length ≤ Std.Usize.max := by
    rw [List.length_map,len,← resolved.count]
    exact res.globals.slice.property
  refine ⟨install b place fs res gs (.from _ bound),?_,⟨rfl,?_⟩,?_,rfl,rfl,copied,?_,?_⟩
  · rw [setup,copied.run,bind_ok,read,bind_ok,asSlice,dite_eq_left bound,bind_ok]
  · intro i lt
    refine ⟨place i,?_⟩
    change (placementRows fs place).val[i]? = _
    simp [placementRows,lt]
  · intro i lt
    change (placementRows fs place).val[i]? = _
    simp [placementRows,lt]
  · exact Slice.from_val ..
  · change (Slice.from _ bound).val.length = res.globals.slice.val.length
    rw [Slice.from_val,List.length_map,len,resolved.count]

end LinkReference.Eager
