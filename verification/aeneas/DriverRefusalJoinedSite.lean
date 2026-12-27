import DriverRefusalJoinedRead

/-! The row proof for a single reference selected by the binder.
The synthetic image symbols need no corresponding input definition. -/
namespace LinkReference.Equivalence.DriverRefusalJoined
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open DriverDiagLive DriverDiagnosticRoom DriverProductionRefusal DriverRefusalRows
open bald_input_types (GlobalId ObjectFile)
open DriverReadJoin (Reader)
set_option maxRecDepth 16384
set_option maxHeartbeats 6000000
variable {σ α ρ : Type} [Foreign σ] [Calls σ] [SharedTypes.Foreign α]
  [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ]
  {p : BaldStage.Program α} {j : Job σ} {r : Reader ρ α} {a : Access σ}

theorem capacity (seen : Seen r p.files) (copy : Handoff r a p j) :
    ∀ o ∈ j.args.files.val, fileCount (rows a.toIteratorLaws) o < 2^32 := by
  obtain ⟨u,v,pair,⟨src⟩,other⟩ := seen
  intro o mem
  apply DriverRefusalRows.room a (copy.capacity o mem)
  obtain ⟨k,found⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨w,here,_,_,_,sections⟩ := copy.same.slot _ _ found
  rw [← sections,List.length_map]
  have member := List.mem_of_getElem? here
  rw [pair] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · rw [src.read.sections.length_eq]; decide
  · rw [other.sections.length_eq,Array.length_toList,(LinkObjects.tables other.read).1]
    decide +kernel

/-- Coordinates and identity on both sides of the foreign job projection. -/
def SameSite (p : BaldStage.Program α) (a : Access σ) {id : GlobalId}
    (ref : Reference j.res j.args id) (s : PC32 ref (rows a.toIteratorLaws)) : Prop :=
  ref.source.file = 0 ∧ ref.source.index.val = 2 ∧ s.sec = 1#usize ∧
  s.relocation = DriverProductionRefusal.relocation pc ∧ p.live 0 1 = true ∧
  (∃ u x, p.files[0]? = some u ∧ u.file.symbols.val[2]? = some x ∧
    symbol x = ref.sym ∧ BaldStage.text u.file.strtab x.st_name.val = [103] ∧
    u.rows 1 = [pc] ∧ (u.rows 1).map DriverProductionRefusal.relocation =
      rows a.toIteratorLaws ref.source.obj 1) ∧
  ∃ row, p.binding.files[0]? = some row ∧ row[1]? = some id

theorem locate (seen : Seen r p.files) (copy : Handoff r a p j)
    {id : GlobalId} (ref : Reference j.res j.args id)
    (file : ref.source.file = 0) (index : ref.source.index.val = 2) :
    ∃ s : PC32 ref (rows a.toIteratorLaws), SameSite p a ref s := by
  obtain ⟨u,v,pair,⟨src⟩,_⟩ := seen
  have start : p.files[0]? = some u := by rw [pair];rfl
  have here := ref.source.atFile
  rw [file] at here
  obtain ⟨w,atW,_,fg,syms,secs⟩ := copy.same.slot _ _ here
  cases Option.some.inj (atW.symm.trans start)
  have bridge := copy.foreign 0 src.raw _ (start.trans (congrArg some src.stamped)) here
  obtain ⟨call,matchRows⟩ := DriverRefusalRows.agreement src bridge
  have exactRow := exactRows src.read
  obtain ⟨x,atX,_,_,spelling⟩ := undefinedSymbol src.read src.empty
  have atSym := ref.source.atSymbol
  rw [index,← syms,List.getElem?_map,atX] at atSym
  have one : ref.source.obj.first_global.val = 1 := by rw [← fg];exact firstGlobal src.read
  have mapped := ref.source.maps
  rw [one,index] at mapped
  obtain ⟨s,atS,kind⟩ := textAt src.read
  have section_ : ref.source.obj.sections.val[1]? = some (header s) := by
    rw [← secs,List.getElem?_map,atS];rfl
  have named : ObjectFile.section_name ref.source.obj (header s) = ok textName := by
    apply bridge.names _ (List.mem_of_getElem? section_)
    have tab : u.file.shstrtab = src.raw.shstrtab := congrArg (fun w => w.file.shstrtab) src.stamped
    rw [← tab]
    exact nameAt src.read atS
  obtain ⟨mask,maskAt,clear⟩ := copy.kept
  have code : (header s).sh_type = 1#u32 := UScalar.eq_of_val_eq kind.kind
  have flags : (header s).sh_flags = 6#u64 := UScalar.eq_of_val_eq kind.flags
  let site : PC32 ref (rows a.toIteratorLaws) := {
    machine := by apply UScalar.eq_of_val_eq; rw [bridge.machine,src.data]; decide +kernel
    wide := bridge.class32.trans src.wide
    little := bridge.endian.trans src.little
    sec := 1#usize
    header := header s
    atSection := section_
    code := code
    flags := flags
    allocFlag := a.alloc.trans bald_input_parse.loads_flag
    exclude := by rw [a.exclude]; unfold bald_input_parse.bald_elf_types.SHF_EXCLUDE; rfl
    named := named
    validation := bridge.validation.trans src.validation
    classified := classText a
    mask := mask
    atMask := by rw [file];exact maskAt
    clear := clear
    relocation := DriverProductionRefusal.relocation pc
    «within» := by change 3 + 4 ≤ s.sh_size.val; rw [kind.size]; decide
    packed := by rw [index];decide
    decode := extract a
    recorded := by
      change DriverProductionRefusal.relocation pc ∈ rows a.toIteratorLaws ref.source.obj 1
      rw [← matchRows,exactRow]
      exact List.mem_cons_self
    available := ⟨_,call⟩ }
  refine ⟨site,file,index,rfl,rfl,copy.same.kept _ _ _ _ _ here section_ code flags maskAt clear,
    ⟨u,x,start,atX,Option.some.inj atSym,spelling,exactRow,matchRows⟩,ref.source.row.val,?_,mapped⟩
  rw [← copy.same.numbers,List.getElem?_map,← file,ref.source.atRow];rfl

#print axioms capacity
#print axioms locate
end LinkReference.Equivalence.DriverRefusalJoined
