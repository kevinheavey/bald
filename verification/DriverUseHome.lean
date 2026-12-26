import DriverLivePair
import DriverHomePairSelection

/-! From a physical RELA row to the selected definition on the static GNU PC32 pair. -/
namespace LinkReference.Equivalence.DriverUseHome
open SystemLink SystemLink.Stages Relr.Elf Relr.Elf.Objects
open DriverPositiveExample.PC (program files)
open DriverPCNumber.Examples (src dst code target sourceCode)
open DriverLivePcWitness (scanInput)
open DriverDomainRela (Field decode)
open DriverHomePair (binding report)
open LinkObjects (rowOffsets)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The relocation itself occurs in the report. Its scan key is the global
whose binding was checked, including the precise provider and symbol row. -/
theorem selected {i n : Nat} {x : Atom} {r : Reloc} (use : DriverLivePair.Use i x n r) :
    (x.file,r) ∈ report.uses program ∧
    scanInput.link.key x.file r.symbol = DriverHomePair.target ∧
    scanInput.link.key x.file r.symbol ∈ report.used program ∧
    scanInput.link.key x.file r.symbol ∉ report.moved program ∧
    DriverStrongHome.Winner program binding
      (program.link.name (scanInput.link.key x.file r.symbol)) 1 1 ∧
    program.link.definition (scanInput.link.key x.file r.symbol) =
      some (1,binding.files[1]!.symbols[1]!) := by
  obtain ⟨rfl,rfl,rfl,rfl⟩ := DriverLivePair.use_iff.mp use
  have key : scanInput.link.key 0 DriverPCNumber.Examples.pc32.symbol =
      DriverHomePair.target := by kernel_rfl
  obtain ⟨used,still,g,j,_,defn,win,_⟩ := DriverHomePair.remote
  obtain ⟨_,_,_,name,_,lookup⟩ := DriverHomePair.lookup
  rw [name,lookup] at win
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj win)
  obtain ⟨f,s,w,_⟩ := DriverHomePair.boundTarget.position
  have pos := w.lookup
  rw [name,lookup] at pos
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj pos)
  refine ⟨?_,key,?_⟩
  · rw [DriverHomePair.uses,DriverHomePair.live]
    exact .head _
  · rw [show (⟨0,code⟩ : Atom).file = 0 from rfl,key]
    exact ⟨used,still,w,defn.trans (congrArg (fun y => some (1,y)) w.same.symm)⟩

/-- The section and offset are taken from the callee's ELF directory
and symbol table. The independent winner, report and scan agree on both. -/
def Destination (k : Key) : Prop :=
  ∃ g t v, DriverPCNumber.Direct files program 1 dst SystemExample.b g ∧
    g.sections[1]? = some t ∧ g.symbols[1]? = some v ∧
    Short.placed v.sect = .inside t.index ∧ v.value < target.data.size ∧
    scanInput.atoms[3]? = some ⟨1,target⟩ ∧ t.index = target.index ∧
    scanInput.plan.place k = .inside 1 t.index v.value ∧
    binding.files[1]!.symbols[1]!.location = .inside t.index ∧
    binding.files[1]!.symbols[1]!.value = v.value ∧
    binding.read (1,1) = .inside ("b.o",0) t.index v.value ∧
    Chosen.home program k = binding.read (1,1) ∧
    report.homes[program.link.name k]? = some (binding.read (1,1))

theorem destination {i n : Nat} {x : Atom} {r : Reloc} (use : DriverLivePair.Use i x n r) :
    Slots.serves scanInput {} DriverNoSlotPC.unchanged x n = true ∧
    Destination (scanInput.link.key x.file r.symbol) := by
  obtain ⟨_,g,_,t,_,v,_,direct,_,slot,_,_,_,_,_,_,_,_,_,_,sym,_,_,_,sect,idx,
    fits,atom,place,serves⟩ := DriverLivePair.correspondence use
  have atTarget := place
  rw [idx] at atTarget
  have off := ((DriverLivePair.target_iff use).mp ⟨atom,atTarget⟩).2.2
  have sec : t.index = 1 := idx.trans (by kernel_rfl)
  refine ⟨serves,g,t,v,direct,slot,sym,sect,fits,atom,idx,place,?_⟩
  rw [sec,off,(selected use).2.1,DriverHomePair.lookup.2.2.2.1]
  have read : binding.read (1,1) = .inside ("b.o",0) 1 0 := by kernel_rfl
  rw [read]
  exact ⟨by kernel_rfl,by kernel_rfl,rfl,DriverHomePair.home.1,DriverHomePair.home.2.1⟩

/-- Start with any loaded record in either selected object. No premise
about a live use, winning name, section or offset is required. -/
theorem fromRecord {i j n p : Nat} {o raw : ObjectFile} {f : FileInfo}
    {s : Objects.Section} {d : SystemLink.Contribution}
    (h : DriverPCNumber.Direct files program i o raw f)
    (sec : o.sections[j]? = some d) (loadedSection : d.alloc = true ∨ d.kind = 7)
    (entry : f.sections[j]? = some s) (record : (rowOffsets f s)[n]? = some p) :
    let r := decode o.bytes p
    let k := scanInput.link.key i r.symbol
    Field o.bytes p ∧ DriverLivePair.Use 0 ⟨i,d⟩ n r ∧
    Slots.serves scanInput {} DriverNoSlotPC.unchanged ⟨i,d⟩ n = true ∧
    (i,r) ∈ report.uses program ∧ k ∈ report.used program ∧ k ∉ report.moved program ∧
    i ≠ 1 ∧ DriverStrongHome.Winner program binding (program.link.name k) 1 1 ∧
    program.link.definition k = some (1,binding.files[1]!.symbols[1]!) ∧ Destination k := by
  obtain ⟨caller,_,_,_,field,use⟩ :=
    DriverLivePair.fromRecord h sec loadedSection entry record
  obtain ⟨mem,_,used,still,win,defn⟩ := selected use
  obtain ⟨serves,dest⟩ := destination use
  exact ⟨field,use,serves,mem,used,still,by omega,win,defn,dest⟩

theorem positive :
    report.Fits program ∧
    ∃ f s, DriverPCNumber.Direct files program 0 src DriverPositiveExample.PC.a f ∧
      f.sections[1]? = some s ∧ (rowOffsets f s)[0]? = some 168 ∧
      Destination (scanInput.link.key 0 (decode src.bytes 168).symbol) := by
  obtain ⟨f,h⟩ := DriverPCNumber.Examples.sourceRead
  obtain ⟨s,slot,_,_,rows,_⟩ := DriverLivePair.sourceRows h
  have row : (rowOffsets f s)[0]? = some 168 := by rw [rows]; rfl
  have result := fromRecord h sourceCode (.inl DriverPCNumber.Examples.loaded.1) slot row
  obtain ⟨_,_,_,_,_,_,_,_,_,dest⟩ := result
  exact ⟨DriverHomePair.fits,f,s,h,slot,row,dest⟩

/-- Even with the correct provider and spelling, either coordinate
alone suffices to distinguish an incorrect report. -/
theorem moved_iff (sectionIndex offset : Nat) :
    DriverHomePair.target ∈ {report with homes := report.homes.insert "f" (.inside ("b.o",0) sectionIndex offset)}.moved program ↔
      sectionIndex ≠ 1 ∨ offset ≠ 0 := by
  refine (DriverHomePair.moved_iff _ ?_).trans ?_
  · exact DriverHomePair.live
  simp <;> omega

#print axioms fromRecord
#print axioms positive
#print axioms moved_iff
end LinkReference.Equivalence.DriverUseHome
