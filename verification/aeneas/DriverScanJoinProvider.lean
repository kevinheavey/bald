import DriverScanJoinFile
import DriverScanJoinBound
import DriverScanUses

/-! One fixed GNU caller, one retained PC32 at a physical row index,
and an empty section. The walked binding feeds both the scan-wide
interposition test and the symbol-specific flags of the PC32. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverScanJoinProvider
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open Scan.Forms Scan.Static Scan.Loop
open BaldStage (Binding Parsed Match)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]
  {files : Slice (bald_reloc.bald_input_types.ObjectFile (σ := ρ))}
  {res : bald_reloc.bald_resolve_types.Resolution (σ := ρ)} {t : Inputs σ}

open SystemLink (Input Choosing request Resolved Atom Plan)
open SystemLink.Meaning (Selection)
open SystemLink.Stages (Chosen)
open DriverBindOrdinary
open Relr.Elf.Objects (FileInfo)
open bald_reloc_scan_x86_64.bald_reloc_scan_loop bald_reloc_records

variable {δ ω : Type} [bald_resolve_assign.Foreign δ] [bald_resolve_walk.Foreign ω]
  {spell : bald_resolve_assign.bald_global_name.ShortBytes (σ := δ) → List Nat}
  {inputs : bald_resolve_walk.Inputs (σ := ω)} {on : Nat → bald_resolve_walk.Contents}
  {infos : Nat → FileInfo} {route : List Nat → Nat}
  {read : bald_resolve_walk.bald_global_name.ShortBytes (σ := ω) → List Nat}
  {shown : Nat → Nat → Option (BindFinish.Walk.Global (σ := ω))}
  {raw : List ByteArray} {m : Match}
  {o : SystemLink.Options} {xs : List Input} {named : List Nat}
  {p : Selection} {c : Choosing} {f j : Nat} {y : Relr.Elf.Objects.Symbol}

open DriverScanJoin DriverScanJoinRows DriverScanJoinFile DriverScanTargetsDispatch
open DriverReadJoin (Reader Contracts Eligible)
attribute [local instance high] DriverScanText.shared

variable [bald_reloc_scan_x86_64.Calls σ] {α : Type} [bald_input_parse.Foreign α] [bald_input_parse.Calls α]
    [bald_input_parse.Quiet α] [bald_input_parse.QuietTables α] [bald_input_parse.QuietClasses α]
    (reader : Reader α σ) (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
    {program : BaldStage.Program σ} {stage : BaldStage.Sections} {access : DriverScanTargets.Access σ}
    {path : String}
    (tables : DriverScanUses.Tables files res program.files program.binding t)
    (defs : ∀ g ∈ program.binding.globals, regular g.def)
    (features : ∀ v ∈ t.options.files.val, t.hasIfunc v.symbol_features = false)

include laws keys tables defs features

theorem static_of_tables {bytes info} (good : Eligible path bytes info)
    (put : Installed reader program t.file.val path bytes) : DriverScanSeeds.Static t := by
  have obj := tables.object
  rw [← tables.objects,List.getElem?_map] at obj
  obtain ⟨v,file,same⟩ := Option.map_eq_some_iff.mp obj
  have wide := (material reader laws keys good put file same.symm).2.1
  exact tables.reached.static defs wide features tables.object tables.borrow

/-- The supplied row is a reference record. Its translated counterpart,
the scanner, both reader results and the flag tests are conclusions. -/
theorem joined
    (targets : DriverScanTargets.Tables access program stage t)
    (placed : DriverScanTargets.Placed stage t.file.val)
    (run : DriverResolvedStrong.Run spell inputs on infos route read shown raw program.files m
      program.binding c.files)
    (opts : OrdinaryOptions o) (search : (request o).choose xs = .ok c)
    (chosen : Chosen.choose o xs named = .ok p) (size : p.link.source.files.size = c.files.size)
    (plain : DriverScanUses.Standalone c (CoreLink.ofLetters y.name)) (order : DirectOrder c)
    {atom : Atom} {q : Plan} {file orig : SystemLink.ObjectFile}
    {i k d : Std.Usize} {s other : Relr.Elf.Objects.Section}
    {records : List LinkCrel.Record} {recd : LinkCrel.Record}
    (good : Eligible path file.bytes (infos atom.file))
    (put : Installed reader program t.file.val path file.bytes)
    (codes : Domain program stage t.file.val file.bytes (infos atom.file))
    (few : ∀ v, program.files[t.file.val]? = some v →
      ∀ n < (infos atom.file).sections.size, (v.rows n).length < 2^32)
    (machine : p.options.machine = .x86) (exe : p.options.kind = .exec)
    (scan : Plan.scan p.options p.link p.atoms = .ok q) (kept : atom ∈ p.atoms)
    (pos : t.file.val = atom.file) (slot : p.link.source.files[atom.file]? = some file)
    (sel : Selected file orig (infos atom.file)) (regularFile : DriverPCNumber.plain file = true)
    (sectionAt : file.sections[atom.data.index]? = some atom.data) (live : atom.data.alloc = true)
    (idx : k.val = atom.data.index) (head : (infos atom.file).sections[k.val]? = some s)
    (pick : Picks program stage t.file.val k.val)
    (rela : ∀ w ∈ LinkObjects.tablesFor (infos atom.file) s, w.kind = 4 ∧ w.stride = 24)
    (decode : Edited.rowsFor file.bytes (infos atom.file) s = some records)
    (hit : records[i.val]? = some recd) (pc : recd.code = 2)
    (there : (infos atom.file).sections[d.val]? = some other)
    (also : Picks program stage t.file.val d.val)
    (none_ : Edited.rowsFor file.bytes (infos atom.file) other = some [])
    (use : (infos atom.file).symbols[recd.symbol]? = some y)
    (one : y.binding = 1) (undef : y.sect = 0)
    (free : CoreLink.ofLetters y.name ∉ Resolved.assignedNames)
    (strong : DriverStrongHome.Strong c.files (CoreLink.ofLetters y.name) f j)
    (ordinary : c.files[f]!.symbols[j]!.kind ≠ 10) :
    ∃ x rows text r, Whole t x ∧ Held x (context t) rows text file.bytes (infos atom.file) ∧
      Taken t stage x (rows k.val) (text k.val) k s ∧ count (rows k.val) = records.length ∧
      row r = recd ∧ Use (context t) r ∧
      Served p atom (ordinal records i.val) (context t) (text k.val) (rows k.val) i r ∧
      (∀ out : bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands,
        scan_relocation false (target (σ := σ)) x (text k.val) (context t) (k,rows k.val,i) true out =
          ok (.Ok 1#usize,x,text k.val,out)) ∧
      Taken t stage x (rows d.val) (text d.val) d other ∧
      count (rows d.val) = 0 ∧ text d.val = DriverScanText.blank ∧
      ∀ n, Relocations.get (rows d.val) n = ok none := by
  have static := static_of_tables reader laws keys tables defs features good put
  have direct := run.direct 0 (by decide)
  have bound : Bounds program t.file.val (infos atom.file) := by
    rw [← pos] at few ⊢
    exact DriverScanJoinBound.bounds direct.together direct.slots few
  obtain ⟨x,rows,text,r,all,held,taken,num,get,same,nobits,nonnull,empty_⟩ :=
    pair reader laws keys good put targets static placed codes bound head pick decode hit there also none_
  have valid : t.file.val < c.files.size := by
    rw [pos,← size]
    exact (Array.getElem?_eq_some_iff.mp slot).1
  rw [← same] at use pc
  have caller : (infos t.file.val).symbols[(row r).symbol]? = some y := by rw [pos]; exact use
  have bits := (DriverScanUses.forScan (r := r) tables run opts search chosen size plain order
    valid caller one undef free strong ordinary).1
  obtain ⟨_,_,rs,found,served⟩ := DriverScanUses.pc32 tables run opts search chosen size plain order
    machine exe scan kept pos slot sel regularFile sectionAt live idx head taken.2.2.1
    ⟨nobits,nonnull,taken.2.2.2.1⟩ rela held get pc use one undef free strong ordinary
  cases Option.some.inj (decode.symm.trans found)
  have ready := all.2.2.2.2.1
  exact ⟨x,rows,text,r,all,held,taken,num,same,bits,served,
    served.run x (absolute t) ready.built ready.direct k,empty_⟩

#print axioms static_of_tables
#print axioms joined
end LinkReference.Equivalence.DriverScanJoinProvider
