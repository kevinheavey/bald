import DriverRefusalWeak
import DriverRefusalJoinedRead

/-! The allocation lengths from resolve_phase1 exclude trailing cells.
The three stored IDs and their bounds come from the existing assignment
and walk evidence for the same job, without a global provider invariant. -/
open Aeneas Aeneas.Std
namespace LinkReference.Equivalence.DriverRefusalTables
open bald_undefined_diagnose DriverDiagLive DriverProductionRefusal
open DriverRefusalWeak (ResultForPair)
open DriverRefusalJoined (Seen)
open DriverReadJoin (Reader)
open bald_input_types (GlobalId)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000
variable {α σ : Type} [SharedTypes.Foreign α] [Foreign σ]
  {p : BaldStage.Program α} {j : Job σ}

/-- The extent clause of DriverScanPrograms.Columns.allocated. Only
lengths, before using any winner, symbol lookup or resolution bound. -/
def Allocated (p : BaldStage.Program α) : Prop :=
  List.Forall₂ (fun u row =>
    row.length = u.file.symbols.val.length - min u.file.first_global.val u.file.symbols.val.length)
    p.files p.binding.files

private theorem extent (same : Projection p j) (size : Allocated p) {k : Nat} {u o row}
    (file : p.files[k]? = some u) (obj : j.args.files.val[k]? = some o)
    (numbers : j.res.file_globals.val[k]? = some row) :
    o.first_global = u.file.first_global ∧
      row.val.length = u.file.symbols.val.length - min u.file.first_global.val u.file.symbols.val.length := by
  obtain ⟨v,atV,_,first,_⟩ := same.slot _ _ obj
  cases Option.some.inj (atV.symm.trans file)
  have slot : p.binding.files[k]? = some row.val := by
    rw [← same.numbers,List.getElem?_map,numbers];rfl
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp file
  obtain ⟨lt',eq'⟩ := List.getElem?_eq_some_iff.mp slot
  have cell := (List.forall₂_iff_get.mp size).2 k lt lt'
  simp only [List.get_eq_getElem,eq,eq'] at cell
  exact ⟨first.symm,cell⟩

private theorem winning {f : Nat} (hit : DriverRefusalWeak.Retained p j f 1) {o}
    (obj : j.args.files.val[f]? = some o) :
    ∃ row id, j.res.file_globals.val[f]? = some row ∧
      row.val[1 - o.first_global.val]? = some id ∧
      (show Std.U32 from id).val < j.res.globals.val.length := by
  obtain ⟨id,sym,occ,file,index,⟨g,found,_⟩,_⟩ := hit
  have atO := occ.atFile
  have atR := occ.atRow
  rw [file] at atR atO
  have eq := Option.some.inj (atO.symm.trans obj)
  have cell := occ.maps
  rw [index,eq] at cell
  exact ⟨_,_,atR,cell,(List.getElem?_eq_some_iff.mp found).1⟩

private theorem providerSize {v : BaldStage.Parsed α}
    (read : BaldStage.Reads v LinkShared.second LinkShared.info₂) :
    v.file.symbols.val.length = 2 ∧ v.file.first_global.val = 1 := by

  have both := DriverRefusalWeak.provider
  rw [DriverRefusalWeak.decoded,read.read] at both
  have key := Prod.mk.inj (Option.some.inj both)
  have order : LinkObjects.orderedBindings LinkShared.info₂ = true := key.1
  have syms : LinkShared.info₂.symbols.toList =
      [DriverRefusalWeak.localRow,DriverRefusalWeak.providedRow] := key.2
  have lo := read.globals order 0 DriverRefusalWeak.localRow (by rw [← Array.getElem?_toList,syms];rfl)
  have hi := read.globals order 1 DriverRefusalWeak.providedRow (by rw [← Array.getElem?_toList,syms];rfl)
  have a := lo.mp (by decide)
  have b := mt hi.mpr (by decide)
  exact ⟨by rw [read.symbols.1,← Array.length_toList,syms];rfl,by omega⟩

variable {ρ : Type} [bald_input_parse.Foreign ρ] [bald_input_parse.Calls ρ] {r : Reader ρ α}

theorem slots (seen : Seen r p.files) (same : Projection p j) (size : Allocated p)
    (pair : ResultForPair p j) (k : Nat) (o) (obj : j.args.files.val[k]? = some o) :
    ∃ row, j.res.file_globals.val[k]? = some row ∧
      ∀ id ∈ row.val, (show Std.U32 from id).val < j.res.globals.val.length := by
  obtain ⟨u,v,files,⟨src⟩,other⟩ := seen
  have inside := (List.getElem?_eq_some_iff.mp obj).1
  rw [same.files,files] at inside
  change k < 2 at inside
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · obtain ⟨row,id,atR,start,small⟩ := winning pair.start obj
    obtain ⟨fg,len⟩ := extent same size (k := 0) (u := u) (by rw [files];rfl) obj atR
    have one : o.first_global.val = 1 := by rw [fg];exact DriverRefusalRows.firstGlobal src.read
    rw [src.read.symbols.1,DriverRefusalRows.firstGlobal src.read] at len
    change row.val.length = 2 at len
    rw [one] at start
    obtain ⟨miss⟩ := pair.missing
    have atO := miss.ref.source.atFile
    have otherRow := miss.ref.source.atRow
    rw [miss.file] at atO otherRow
    have second := miss.ref.source.maps
    rw [Option.some.inj (otherRow.symm.trans atR),Option.some.inj (atO.symm.trans obj),miss.index,one] at second
    refine ⟨row,atR,?_⟩
    intro g mem
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp mem
    have := (List.getElem?_eq_some_iff.mp atN).1
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · cases Option.some.inj (atN.symm.trans start);exact small
    · cases Option.some.inj (atN.symm.trans second);exact miss.ref.inRange
  · obtain ⟨row,id,atR,provided,small⟩ := winning pair.provider obj
    obtain ⟨fg,len⟩ := extent same size (k := 1) (u := v) (by rw [files];rfl) obj atR
    obtain ⟨count,one⟩ := providerSize other
    rw [count,one] at len
    rw [fg,one] at provided
    refine ⟨row,atR,?_⟩
    intro g mem
    obtain ⟨n,atN⟩ := List.mem_iff_getElem?.mp mem
    have := (List.getElem?_eq_some_iff.mp atN).1
    obtain rfl : n = 0 := by omega
    cases Option.some.inj (atN.symm.trans provided);exact small

#print axioms slots
end LinkReference.Equivalence.DriverRefusalTables
