import DriverNoIPLTGather
import DriverScanSeedsSections
import ScanEnd
import ScanHeard
import BaldStages

/-! IFUNC fields of the scanner, finish and layout extractions. The
two transports below describe copies on all values, before restricting
the inputs to PC32. No condition on the outcome of either scan call. -/
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64
open bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports
namespace LinkReference.Equivalence.DriverNoIPLT
open DriverScanSeeds bald_layout_placement

abbrev Raw := bald_reloc_scan_x86_64.bald_reloc_scan_loop.demands.Demands
abbrev Finished := _root_.bald_reloc_scan_loop.bald_reloc_scan.ScanResult

def toFinish : bald_got_key.GotTarget → _root_.bald_reloc_scan_loop.bald_got_key.GotTarget
  | .Global g => .Global g
  | .Local f s => .Local f s

def toLayout : _root_.bald_reloc_scan_loop.bald_got_key.GotTarget →
    bald_layout_ifunc_aliases.bald_got_key.GotTarget
  | .Global g => .Global g
  | .Local f s => .Local f s

variable {φ : Type} [_root_.bald_reloc_scan_loop.Foreign φ]

/-- Interface of DriverProductionSlots.finish.project and layout.project.
The length is used only for the deduplication bound. The actual target
lists and the optional lists are carried in order, including duplicates. -/
structure Copies (φ : Type) [_root_.bald_reloc_scan_loop.Foreign φ] where
  pack : Raw → _root_.bald_reloc_scan_loop.demands.Demands (σ := φ)
  publish : Finished → Scan
  length : ∀ d, (pack d).got.val.length = d.got.val.length
  targets : ∀ d, (pack d).ifunc_targets.val = d.ifunc_targets.val.map toFinish
  canonical : ∀ d, (pack d).canonical_ifuncs.map (·.val) =
    d.canonical_ifuncs.map (fun v => v.val.map toFinish)
  keys : ∀ s, (publish s).ifunc_targets.val = s.ifunc_targets.val.map toLayout
  direct : ∀ s, (publish s).canonical_ifuncs.map (·.val) =
    s.canonical_ifuncs.map (fun v => v.val.map toLayout)

theorem finished (c : Copies φ) (d : Raw) (few : ScanRepeats.Half d.got.val)
    (targets : d.ifunc_targets.val = []) (canonical : d.canonical_ifuncs = none) :
    ∃ s, _root_.bald_reloc_scan_loop.demands.Demands.finish (c.pack d) = ok s ∧
      Ordinary (c.publish s) := by
  have room : ScanRepeats.Half (c.pack d).got.val := by
    unfold ScanRepeats.Half
    rw [c.length]
    exact few
  obtain ⟨s,run,h,_⟩ := ScanRepeats.finished _ room 0
  have empty : s.ifunc_targets.val = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro k
    rw [h.ifuncs.mem,c.targets,targets]
    simp
  have absent : (c.pack d).canonical_ifuncs = none := by
    simpa [canonical] using c.canonical d
  have none_ : s.canonical_ifuncs = none := by
    have a := h.canonical
    rw [absent] at a
    cases e : s.canonical_ifuncs <;> simp_all only [ScanRepeats.Alike]
  exact ⟨s,run,by rw [c.keys,empty]; rfl,by simpa [none_] using c.direct s⟩

variable {σ : Type} [Foreign σ] [Calls σ]

/-- One complete ordinary placement range. The ordinary feature field
of Static is precisely the conclusion of DriverProductionFeatures.ordinary. -/
structure DirectFile (p : Inputs σ) : Prop where
  static : DriverScanSeeds.Static p
  gnu : p.common.lld = false
  range : ∃ r, ScanTargets.indices p.places = ok r ∧ r.start.val ≤ r.end.val ∧
    ∀ i : Std.Usize, r.start.val ≤ i.val → i.val < r.end.val → Reads p i

def rangeScan (p : Inputs σ) (r : core.ops.range.Range Std.Usize) := do
  let scanner ← start p
  let initial ← seed scanner
  bald_reloc_scan_x86_64.bald_reloc_scan_loop.scan_sections
    (_root_.Scan.Static.target (σ := σ)) scanner (context p) p.places r initial

def run (c : Copies φ) (p : Inputs σ) : Option Scan :=
  match (ScanTargets.indices p.places).match with
  | .ok r =>
    match (rangeScan p r).match with
    | .ok (.Ok (),_,d) =>
      match (_root_.bald_reloc_scan_loop.demands.Demands.finish (c.pack d)).match with
      | .ok s => some (c.publish s)
      | _ => none
    | _ => none
  | _ => none

theorem scanned (c : Copies φ) (p : Inputs σ) (h : DirectFile p) :
    ∃ s, run c p = some s ∧ Ordinary s := by
  obtain ⟨⟨a,b⟩,indices,le,reads⟩ := h.range
  obtain ⟨x,d,_,_,sc,_,got,_,_,targets,canonical,_⟩ :=
    no_needs p h.static a b _ indices ⟨le,Nat.le_refl _⟩ reads
  obtain ⟨s,finish,ok_⟩ := finished c d (by simp [ScanRepeats.Half,got]) targets canonical
  refine ⟨_,?_,ok_⟩
  have exact_ : rangeScan p ⟨a,b⟩ = ok (.Ok (),x,d) := sc
  unfold run
  rw [indices]
  simp only [Result.match.ok,exact_,finish]

/-- File numbering follows the parsed files, including files with no
loaded relocations. Both extractions see the same flag bytes. -/
structure InputsFor (p : BaldStage.Program σ) (jobs : Nat → Inputs σ)
    (flags : Slice Std.U8) : Prop where
  direct : ∀ i < p.files.length, DirectFile (jobs i)
  numbered : ∀ i < p.files.length, (jobs i).file.val = i
  files : ∀ i < p.files.length, (jobs i).options.files.val = p.files.map (·.file)
  flagsOf : ∀ i < p.files.length, (jobs i).common.global_flags = flags
  resolution : ∀ i < p.files.length, (jobs i).common.resolution.globals.val = p.binding.globals
  globals : ∀ i < p.files.length, p.binding.files[i]? = some (jobs i).globals.val

theorem batch (c : Copies φ) (p : BaldStage.Program σ) (jobs : Nat → Inputs σ)
    (flags : Slice Std.U8) (h : InputsFor p jobs flags) (fit : p.files.length ≤ Std.Usize.max) :
    ∃ scans : Slice Scan, (List.range p.files.length).mapM (fun i => run c (jobs i)) =
      some scans.val ∧ scans.val.length = p.files.length ∧ ∀ s ∈ scans.val, Ordinary s := by
  obtain ⟨ys,go,rel⟩ := _root_.Scan.Static.map_success
    (xs := List.range p.files.length) (run := fun i => run c (jobs i))
    (good := fun _ s => Ordinary s)
    (fun i m => scanned c _ (h.direct i (List.mem_range.mp m)))
  have len := rel.length_eq.symm.trans List.length_range
  refine ⟨.from ys (len ▸ fit),?_⟩
  rw [Slice.from_val]
  refine ⟨go,len,?_⟩
  intro s mem
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
  exact (List.forall₂_iff_get.mp rel).2 i (by rw [List.length_range]; omega) hi

#print axioms finished
#print axioms scanned
#print axioms batch
end LinkReference.Equivalence.DriverNoIPLT
