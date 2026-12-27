import DriverPCNumber
import DriverPositiveExampleControls

/-! The actual PC32 selection. Indices below are zero-based, including
the null section in each object. The atom array omits unloaded sections. -/
namespace LinkReference.Equivalence.DriverPCNumber.Examples
open SystemLink Relr.Elf.Objects
open DriverPositiveExample.PC
open LinkShared.Run (two two_is two_size)
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

noncomputable abbrev chosen := program.link.source.files
noncomputable def src : ObjectFile := chosen[0]!
noncomputable def dst : ObjectFile := chosen[1]!
noncomputable def code : SystemLink.Contribution := src.sections[1]!
noncomputable def target : SystemLink.Contribution := dst.sections[1]!
def pc32 : Reloc := ⟨3,2,2,-4,none,none⟩

theorem paths : chosen.toList.map (·.path) = ["a.o","b.o"] := by kernel_rfl

theorem uniqueFile {i j : Nat} {x y : ObjectFile} (a : chosen[i]? = some x)
    (b : chosen[j]? = some y) (same : x.path = y.path) : i = j :=
  uniqueKey (key := ObjectFile.path) (by rw [paths]; decide) a b same

theorem srcAt : chosen[0]? = some src := by kernel_rfl
theorem dstAt : chosen[1]? = some dst := by kernel_rfl

theorem sourceRead : ∃ f, Direct files program 0 src a f := by
  have path : src.path = "a.o" := by kernel_rfl
  have bytes : src.bytes = first := (show src.bytes = one by kernel_rfl).trans one_is
  apply direct asked unexcused srcAt
  · rw [path,bytes]; rfl
  · rw [bytes,← one_is,one_size]; decide
  · kernel_rfl
  · rw [path,bytes]; exact read_a

theorem targetRead : ∃ f, Direct files program 1 dst SystemExample.b f := by
  have path : dst.path = "b.o" := by kernel_rfl
  have bytes : dst.bytes = LinkShared.second := (show dst.bytes = two by kernel_rfl).trans two_is
  apply direct asked unexcused dstAt
  · rw [path,bytes]; rfl
  · rw [bytes,← two_is,two_size]; decide
  · kernel_rfl
  · rw [path,bytes]; exact SystemExample.read_b

theorem sourceCode : src.sections[1]? = some code := by kernel_rfl
theorem targetCode : dst.sections[1]? = some target := by kernel_rfl
theorem loaded : code.alloc = true ∧ target.alloc = true := by constructor <;> kernel_rfl

/-- Every retained atom has a different file/section pair. In particular
the data sections are 3 in a.o and 2 in b.o. -/
theorem atomKeys : program.atoms.toList.map (fun x => (x.file,x.data.index)) =
    [(0,1),(0,3),(0,4),(1,1),(1,2),(1,3)] := by kernel_rfl

theorem uniqueAtom {i j : Nat} {x y : Atom} (a : program.atoms[i]? = some x)
    (b : program.atoms[j]? = some y) (same : (x.file,x.data.index) = (y.file,y.data.index)) : i = j :=
  uniqueKey (key := fun z : Atom => (z.file,z.data.index)) (by rw [atomKeys]; decide) a b same

/-- Exhaustive across both files and all sections, even before asking
whether the section supplying a row survives selection. -/
theorem allRows : numbered chosen = [(0,1,0,pc32)] := by kernel_rfl

theorem onlyRow {i j k : Nat} {o raw : ObjectFile} {f : FileInfo} {d : SystemLink.Contribution} {r : Reloc}
    (h : Direct files program i o raw f) (sec : o.sections[j]? = some d)
    (live : d.alloc = true ∨ d.kind = 7)
    (row : (directoryRows o.bytes o.bytes f f j)[k]? = some r) :
    (i,j,k,r) = (0,1,0,pc32) := by
  rw [rowAt h.selected h.ordinary sec live] at row
  have mem := numbered_mem h.slot sec row
  rw [allRows] at mem
  exact List.mem_singleton.mp mem

/-- The relocation's symbol number belongs to a.o. The definition
has a different symbol number in b.o, even though both names are f. -/
theorem symbols {f g : FileInfo} (h : Direct files program 0 src a f)
    (t : Direct files program 1 dst SystemExample.b g) :
    ∃ u v x y, src.symbols[pc32.symbol]? = some u ∧ dst.symbols[1]? = some v ∧
      a.symbols[pc32.symbol]? = some u ∧ SystemExample.b.symbols[1]? = some v ∧
      f.symbols[pc32.symbol]? = some x ∧ g.symbols[1]? = some y ∧
      u.name = "f" ∧ v.name = "f" ∧ CoreLink.ofLetters x.name = "f" ∧ CoreLink.ofLetters y.name = "f" ∧
      Short.placed x.sect = .undefined ∧ Short.placed y.sect = .inside 1 := by
  have use : a.symbols[pc32.symbol]? = some a.symbols[2]! := by kernel_rfl
  have defn : SystemExample.b.symbols[1]? = some SystemExample.b.symbols[1]! := by kernel_rfl
  obtain ⟨x,hx,nx,lx⟩ := symbolAt h.selected use (by decide)
  obtain ⟨y,hy,ny,ly⟩ := symbolAt t.selected defn (by decide)
  refine ⟨_,_,x,y,?_,?_,use,defn,hx,hy,?_,?_,?_,?_,?_,?_⟩
  all_goals first | rw [← nx] | rw [← ny] | rw [← lx] | rw [← ly] | skip
  all_goals kernel_rfl

/-- The very same contributions occur in the reader, the selection
and the kept atoms. Symbol 2 of a.o refers to f defined in b.o. -/
theorem livePair :
    ∃ f g, Direct files program 0 src a f ∧ Direct files program 1 dst SystemExample.b g ∧
      a.sections[1]? = some code ∧ SystemExample.b.sections[1]? = some target ∧
      code.index = 1 ∧ target.index = 1 ∧
      program.atoms[0]? = some ⟨0,code⟩ ∧ program.atoms[3]? = some ⟨1,target⟩ ∧
      code.relocs[0]? = some pc32 ∧
      (directoryRows src.bytes src.bytes f f 1)[0]? = some pc32 ∧
      directoryRows dst.bytes dst.bytes g g 1 = [] ∧
      program.link.place (program.link.key 0 pc32.symbol) = .inside 1 1 0 := by
  obtain ⟨f,h⟩ := sourceRead
  obtain ⟨g,t⟩ := targetRead
  obtain ⟨a1,ai,_⟩ := sectionAt h.selected sourceCode
  obtain ⟨b1,bi,_⟩ := sectionAt t.selected targetCode
  have row : code.relocs[0]? = some pc32 := by kernel_rfl
  refine ⟨f,g,h,t,a1,b1,ai,bi,by kernel_rfl,by kernel_rfl,row,?_,?_,crossFile.2.1⟩
  · rw [rowAt h.selected h.ordinary sourceCode (.inl loaded.1),row]
  · have rows := t.selected.relocations t.expanded targetCode (.inl loaded.2)
    rw [bi] at rows
    rw [← rows]; kernel_rfl

theorem controls {f g : FileInfo} (h : Direct files program 0 src a f)
    (t : Direct files program 1 dst SystemExample.b g) :
    chosen[1]? ≠ some src ∧ src.sections[3]? ≠ some code ∧
    (directoryRows src.bytes src.bytes f f 1)[1]? = none ∧
    (directoryRows dst.bytes dst.bytes g g 1)[0]? = none := by
  refine ⟨fun wrong => absurd (uniqueFile srcAt wrong rfl) (by decide),?_,?_,?_⟩
  · intro wrong
    exact absurd (uniqueSection h.selected sourceCode wrong rfl) (by decide)
  · rw [rowAt h.selected h.ordinary sourceCode (.inl loaded.1)]; kernel_rfl
  · rw [rowAt t.selected t.ordinary targetCode (.inl loaded.2)]; kernel_rfl

#print axioms uniqueFile
#print axioms uniqueAtom
#print axioms onlyRow
#print axioms symbols
#print axioms livePair
#print axioms controls
end LinkReference.Equivalence.DriverPCNumber.Examples
