import DriverScanUsesTable
import DriverScanUsesReference

/-! From an undefined ELF reference and a strong definition in a
successful direct link to the per-relocation contract of fromScan. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanUses
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open Scan.Forms Scan.Static Scan.Loop
open BaldStage (Binding Parsed Match)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [Foreign σ]
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)} {t : Inputs σ}
  {r : bald_elf_abi.Rela}

open SystemLink (Input Choosing request Resolved Atom Plan)
open SystemLink.Meaning (Selection)
open SystemLink.Stages (Chosen)
open DriverBindOrdinary
open Relr.Elf.Objects (FileInfo)
open bald_reloc_scan_loop bald_reloc_records

variable {δ ω : Type} [bald_resolve_assign.Foreign δ] [bald_resolve_walk.Foreign ω]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := δ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {on : Nat → bald_resolve_walk.Contents}
  {infos : Nat → FileInfo} {route : List Nat → Nat}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ω) → List Nat}
  {shown : Nat → Nat → Option (BindFinish.Walk.Global (σ := ω))}
  {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {p : Selection} {c : Choosing} {f j : Nat} {y : Relr.Elf.Objects.Symbol}

/-- Exact criterion before reference selection. This also covers a
weak undefined reference to a sole strong definition. The sweep test
uses the ID recovered from this very reference. -/
theorem fromWalk {fs : Array SystemLink.ObjectFile} (tables : Tables files res us b t)
    (run : DriverResolvedStrong.Run spell inputs on infos route read shown raw us m b fs)
    (valid : t.file.val < fs.size) (use : (infos t.file.val).symbols[(row r).symbol]? = some y)
    (global : y.binding ≠ 0) (undef : y.sect = 0)
    (free : CoreLink.ofLetters y.name ∉ Resolved.assignedNames)
    (strong : DriverStrongHome.Strong fs (CoreLink.ofLetters y.name) f j)
    (unique : ∀ g k, DriverStrongHome.Strong fs (CoreLink.ofLetters y.name) g k → g = f ∧ k = j) :
    ∃ id, globalAt (context t) (row r).symbol = some id ∧
      (Use (context t) r ↔ ¬ ((do let n ← bald_reloc.bald_input_types.GlobalId.index id
                                  bald_reloc.swept res n) = ok false ∧ fs[f]!.symbols[j]!.kind = 10)) := by
  obtain ⟨u,y',file,caller,_,zero,_⟩ := record (run.direct 0 (by decide)) valid use global
  obtain ⟨x,o,v,z,hit,sec,hf,hj,provider,slot,info⟩ := walked run valid use global free strong unique
  obtain ⟨id,atId,iff⟩ := tables.exact (r := r) file caller (zero.mpr undef) hit sec hf hj provider slot
  rw [info] at iff
  exact ⟨id,atId,iff⟩

variable (tables : Tables files res us b t)
    (run : DriverResolvedStrong.Run spell inputs on infos route read shown raw us m b c.files)
    (opts : OrdinaryOptions o) (search : (request o).choose xs = .ok c)
    (chosen : Chosen.choose o xs named = .ok p) (size : p.link.source.files.size = c.files.size)
    (plain : Standalone c (CoreLink.ofLetters y.name)) (order : DirectOrder c)
include tables run opts search chosen size plain order

/-- This works at any relocation naming the undefined row. Only
the strong provider has to be non-IFUNC. -/
theorem forScan (valid : t.file.val < c.files.size) (use : (infos t.file.val).symbols[(row r).symbol]? = some y)
    (one : y.binding = 1) (undef : y.sect = 0)
    (free : CoreLink.ofLetters y.name ∉ Resolved.assignedNames)
    (strong : DriverStrongHome.Strong c.files (CoreLink.ofLetters y.name) f j)
    (ordinary : c.files[f]!.symbols[j]!.kind ≠ 10) :
    Use (context t) r ∧
    (∃ sec, p.plan.place (p.link.key t.file.val (row r).symbol) =
      .inside f sec c.files[f]!.symbols[j]!.value) ∧
    p.plan.kind (p.link.key t.file.val (row r).symbol) ≠ 10 := by
  obtain ⟨unique,place,kind⟩ := reference run opts search chosen size plain order valid use one undef free strong
  refine ⟨?_,place,kind ▸ ordinary⟩
  have global : y.binding ≠ 0 := by rw [one]; decide
  obtain ⟨_,_,iff⟩ := fromWalk (r := r) tables run valid use global undef free strong unique
  exact iff.mpr fun h => ordinary h.2

/-- Apply DriverScanDirect.fromScan to the actual PC32 record. The
reader, retained section and successful reference scan are upstream. -/
theorem pc32 [Calls σ] {atom : Atom} {q : Plan} {file orig : SystemLink.ObjectFile}
    {x : X86 (σ := σ)} {rs : Nat → Relocations} {texts : Nat → X86Section}
    {i k : Std.Usize} {s : Relr.Elf.Objects.Section}
    (machine : p.options.machine = .x86) (exe : p.options.kind = .exec)
    (scan : Plan.scan p.options p.link p.atoms = .ok q) (kept : atom ∈ p.atoms)
    (pos : t.file.val = atom.file) (slot : p.link.source.files[atom.file]? = some file)
    (sel : Selected file orig (infos atom.file)) (regular : DriverPCNumber.plain file = true)
    (sectionAt : file.sections[atom.data.index]? = some atom.data) (live : atom.data.alloc = true)
    (idx : k.val = atom.data.index) (head : (infos atom.file).sections[k.val]? = some s)
    (loaded : s.flags &&& 2 ≠ 0) (stored : s.kind ≠ 8 ∧ s.kind ≠ 0 ∧ s.flags &&& 0x800 = 0)
    (rela : ∀ w ∈ LinkObjects.tablesFor (infos atom.file) s, w.kind = 4 ∧ w.stride = 24)
    (held : Held x (context t) rs texts file.bytes (infos atom.file))
    (got : Relocations.get (rs k.val) i = ok (some r)) (pc : (row r).code = 2)
    (use : (infos atom.file).symbols[(row r).symbol]? = some y)
    (one : y.binding = 1) (undef : y.sect = 0)
    (free : CoreLink.ofLetters y.name ∉ Resolved.assignedNames)
    (strong : DriverStrongHome.Strong c.files (CoreLink.ofLetters y.name) f j)
    (ordinary : c.files[f]!.symbols[j]!.kind ≠ 10) :
    bald_input_types.ObjectFile.relas_for (context t).obj k = ok (.Ok (rs k.val)) ∧
    X86.Insts.Bald_reloc_scan_loopRelocScanU8.section x (context t) k (rs k.val) = ok (.Ok (texts k.val)) ∧
    ∃ records_, Edited.rowsFor file.bytes (infos atom.file) s = some records_ ∧
      Served p atom (ordinal records_ i.val) (context t) (texts k.val) (rs k.val) i r := by
  have valid : t.file.val < c.files.size := by
    rw [pos,← size]
    exact (Array.getElem?_eq_some_iff.mp slot).1
  rw [← pos] at use
  obtain ⟨h,⟨_,place⟩,kind⟩ := forScan (r := r) tables run opts search chosen size plain order
    valid use one undef free strong ordinary
  rw [pos] at place kind
  exact fromScan machine exe scan kept slot sel regular sectionAt live idx head loaded stored rela held got pc h place kind

#print axioms fromWalk
#print axioms forScan
#print axioms pc32
end LinkReference.Equivalence.DriverScanUses
