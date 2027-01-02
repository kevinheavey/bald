import LinkDefiningPlain
import LinkSlotStatic

/-! Share the selected file table between the SIZE reader and the
eager assignment translation. The two generated Rust type families
have separate names for the same ELF symbol and object fields. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects
open LinkReference.Defining LinkReference.Batch
open _root_.Slots _root_.Slots.bald_input_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 3800000

abbrev InputFile := Direct.bald_input_types.ObjectFile

def symbol (x : Direct.bald_elf_abi.Sym) : _root_.Slots.bald_elf_abi.Sym :=
  ⟨x.st_name,x.st_info,x.st_other,x.st_shndx,x.st_value,x.st_size⟩

def file (seed : ObjectFile) (input : InputFile) : ObjectFile :=
  { seed with elf32 := input.elf32, big_endian := input.big_endian
              first_global := input.first_global, shndx_ext := input.shndx_ext
              symbols := .from (input.symbols.val.map symbol) (by simp) }

def fileTable (seed : ObjectFile) (fs : Slice InputFile) : Slice ObjectFile :=
  .from (fs.val.map (file seed)) (by simp)

structure Files (seed : ObjectFile) (fs : Slice InputFile) (c : FileSymbolContext) : Prop where
  objects : c.files = fileTable seed fs
  placements : ∀ i, i < fs.val.length →
    ∃ row, c.layout.sections.placements.val[i]? = some (_root_.Slots.bald_layout_placement.Placements.pack row)

variable {seed : ObjectFile} {fs : Slice InputFile} {c : FileSymbolContext} {obj : InputFile}
    {id : Direct.bald_input_types.InputSymbolId} {z : Std.U64} {n : Nat}

theorem Files.definition (h : Files seed fs c) (atFile : fs.val[id.file.val]? = some obj)
    (hit : FileEntry obj id z n) :
    Slots.StaticDefinition c (.Section ⟨id.file,id.sym⟩) := by
  apply Slots.StaticDefinition.defined (obj := file seed obj)
  · simp [h.objects,fileTable,Slots.index,atFile]
  obtain ⟨s,atSym,_,field⟩ := hit
  refine ⟨⟨symbol s,?_,?_⟩,?_⟩
  · simp [Dispatch.Sizes.index] at atSym
    simp [file,atSym,Slots.index]
  · simp only [Dispatch.Sizes.index,Keys.wide] at field
    simp only [Slots.index,Keys.wide]
    exact ⟨_,field⟩
  · rw [Keys.wide]
    exact h.placements _ (List.getElem?_eq_some_iff.mp atFile).choose

variable {idx : Nat} {b : ByteArray} {f : FileInfo} {o : LinkResolve.Object}
    {base : InputFile} {pos : Std.U32}

@[simp] theorem length (seed : ObjectFile) (base : InputFile) (b : ByteArray) (f : FileInfo) :
    (file seed (projectFile base b f)).symbols.val.length = count f := by
  simp [file,projectFile,LocalValue.source]

theorem boundary {md : Metadata} (read : readInfoAs 8 1 b = .ok f)
    (parsed : metadata idx b .reference f = .ok md) (size : b.size ≤ Std.Usize.max)
    (seed : ObjectFile) (base : InputFile) :
    (file seed (projectFile base b f)).first_global.val = firstNonlocal f := by
  apply Keys.host_index
  have := names_length read parsed size
  unfold count at this
  omega

theorem Files.use (h : Files seed fs c)
    (atFile : fs.val[pos.val]? = some (projectFile base b f))
    (read : readInfoAs 8 1 b = .ok f) (decl : Declarations idx b f o)
    (size : b.size ≤ Std.Usize.max) {u : Std.Usize} (gl : firstNonlocal f ≤ u.val)
    (inside : u.val < count f) :
    let obj := file seed (projectFile base b f)
    Slots.Inspect c obj (Slots.index pos) u ∧
      ∃ s, obj.symbols.val[u.val]? = some s ∧ s.st_info &&& 15#u8 ≠ 3#u8 ∧
        s.st_info &&& 15#u8 ≠ 6#u8 := by
  intro obj
  obtain ⟨s,atSym,field,ordinary,tls⟩ := global_symbol read decl size gl inside base
  have here : obj.symbols.val[u.val]? = some (symbol s) := by simp [obj,file,atSym]
  refine ⟨⟨⟨_,here,field⟩,?_⟩,_,here,ordinary,tls⟩
  rw [Keys.wide]
  exact h.placements _ (List.getElem?_eq_some_iff.mp atFile).choose

end LinkReference.Eager
