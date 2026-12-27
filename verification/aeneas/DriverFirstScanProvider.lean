import DriverFirstScan
import DriverFirstScanCount

/-! Join the return of the extracted flag walk to the original stamped
occurrence and both selected branches. All indices and the scanner
are shared with the actual first range. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverFirstScanProvider
open DriverProductionFlags DriverScanSeeds DriverScanDirect
open Scan.Forms Scan.Static Scan.Loop
open BaldStage (Binding Parsed Match)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {ρ σ : Type} [bald_reloc.Foreign ρ] [bald_reloc_scan_x86_64.Foreign σ]
  {t : Inputs σ}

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

open DriverFirstScan DriverScanFlagSeed
open DriverScanJoin DriverScanJoinRows DriverScanJoinFile DriverScanTargetsDispatch
open DriverReadJoin (Reader Contracts Eligible)
attribute [local instance high] DriverScanText.shared

variable [bald_reloc_scan_x86_64.Calls σ] {α : Type} [bald_input_parse.Foreign α] [bald_input_parse.Calls α]
    [bald_input_parse.Quiet α] [bald_input_parse.QuietTables α] [bald_input_parse.QuietClasses α]
    (reader : Reader α σ) (laws : Contracts reader) (keys : DriverScanText.Targets reader.views)
    {program : BaldStage.Program σ} {stage : BaldStage.Sections} {access : DriverScanTargets.Access σ}
    {path : String}

    {walk : Walk ρ}
    (facts : JobFacts walk program.binding t)

include laws keys facts

theorem pc32 {bytes : List Std.U8} (built : walk.run walk.call = ok bytes)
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
    (small : DriverFirstScanCount.targets file.bytes (infos atom.file) = true)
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
    ∃ job_ : Inputs σ, ∃ x rows text r, job_.common.global_flags.val = bytes ∧
      Started walk t job_ x ∧ Held x (context job_) rows text file.bytes (infos atom.file) ∧
      Taken job_ stage x (rows k.val) (text k.val) k s ∧ count (rows k.val) = records.length ∧
      row r = recd ∧ Use (context job_) r ∧ AtPC walk job_ r ∧
      Served p atom (ordinal records i.val) (context job_) (text k.val) (rows k.val) i r ∧
      (∀ out : bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands,
        scan_relocation false (target (σ := σ)) x (text k.val) (context job_) (k,rows k.val,i) true out =
          ok (.Ok 1#usize,x,text k.val,out)) ∧
      Taken job_ stage x (rows d.val) (text d.val) d other ∧
      count (rows d.val) = 0 ∧ text d.val = DriverScanText.blank ∧
      ∀ n, Relocations.get (rows d.val) n = ok none := by
  obtain ⟨job_,success,out⟩ := first_from_walk built t
  obtain ⟨placedTables,used⟩ := tables facts targets success
  obtain ⟨_,_,eq,_⟩ := first_success facts success
  subst job_
  have few : ∀ v, program.files[t.file.val]? = some v →
      ∀ n < (infos atom.file).sections.size, (v.rows n).length < 2^32 := by
    intro v slot_
    have own := facts.object
    rw [targets.files,List.getElem?_map,slot_,Option.map_some] at own
    have got := (material reader laws keys good put slot_ (Option.some.inj own).symm).1
    exact DriverFirstScanCount.bound reader laws good got small
  obtain ⟨x,rows,text,r,whole,held,taken,num,record,bits,served,step,empty_⟩ :=
    DriverScanJoinProvider.joined reader laws keys used facts.noDSO facts.ordinary
      placedTables placed run opts search chosen size plain order good put codes few machine exe
      scan kept pos slot sel regularFile sectionAt live idx head pick rela decode hit pc there also
      none_ use one undef free strong ordinary
  have start_ := started facts success whole
  exact ⟨_,x,rows,text,r,out,start_,held,taken,num,record,bits,
    atPC start_.2.2.2.2.2.2.1 bits,served,step,empty_⟩

#print axioms pc32
end LinkReference.Equivalence.DriverFirstScanProvider
