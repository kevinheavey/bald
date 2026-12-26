import ScanHeld
import ScannedRows
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan
/-! Bald scans every file of a link that the reference reads without an error. -/
namespace Scan.Reads
open Scan.Forms Scan.Static BaldStage bald_reloc_records bald_reloc_scan_loop bald_layout_placement
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the scan needs to know about a parsed object beyond the claim of stage 79. -/
structure Scannable.Object (u : Parsed σ) (b : ByteArray) (f : Relr.Elf.Objects.FileInfo) : Prop where
  beside : Beside u
  /-- The object keeps no decompressed content. -/
  raw : u.file.decompressed = none
  /-- It names section 0 as such, and not through the table for large section numbers. -/
  extended : ∀ (n : Nat) y s, u.file.symbols.val[n]? = some y → f.symbols[n]? = some s → y.st_shndx.val = 0xffff → s.sect ≠ 0
  few : ∀ i < f.sections.size, (u.rows i).length < 2^32
  room : b.size + 32 ≤ Std.Usize.max ∧ f.sections.size ≤ 2^32

/-- **Bald's scan of a file ends without an error and asks for no GOT slot**, if the reference reads the link with this file.
For a static link at fixed addresses without IFUNCs. What is assumed about the file's sections is `Sent`. -/
theorem linked_scanned {settings : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkObjects.LinkOptions}
    {i ps} (h : Linking settings d raw us m b opt i ps) {file : Nat} {u : Parsed σ} {old : ByteArray} {f : Relr.Elf.Objects.FileInfo}
    (holds : Holds raw file old f) (parsed : us[file]? = some u) (object : Scannable.Object u old f)
    (x : X86) (first_ : x.options.initial_exec = none) (symbols absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false false symbols false absolute = ok x.classes)
    (cx : FileCx) (is : cx.obj = u.file) (closed : Closed cx) (pic : cx.common.pic = false) (still : cx.has_ifuncs = false) (once : cx.common.all_errors = false)
    (places : ScanTargets) (first last : Std.Usize) (all : core.ops.range.Range Std.Usize)
    (indices : ScanTargets.indices places = ok all) (range : first.val ≤ last.val ∧ last.val ≤ all.end.val) (few : last.val ≤ f.sections.size)
    (sent : ∀ i : Std.Usize, i.val < last.val → Sent x cx places (loads u f) old f i)
    (out : demands.Demands) (space : out.absolute.val.length + ((List.range last.val).map (loads u f)).sum ≤ Std.Usize.max)
    (space' : noted out + ((List.range last.val).map (loads u f)).sum ≤ Std.Usize.max) :
    ∃ d, scan_sections (target (σ := σ)) x cx places ⟨first,last⟩ out = ok (.Ok (),x,d) ∧ d.got = out.got := by
  have read : BaldStage.Reads u old f := by
    have both := List.forall₂_iff_get.mp h.reads
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp parsed
    obtain ⟨lt',eq⟩ := List.getElem?_eq_some_iff.mp holds.1
    have := both.2 file lt lt'
    simp only [List.get_eq_getElem,eq] at this
    exact this f holds.2
  obtain ⟨rows,text,held,many⟩ := held_of read object.beside object.raw object.extended object.few object.room.1 x cx is
  have sum : total rows last.val = ((List.range last.val).map (loads u f)).sum := by unfold total; simp only [many]
  refine file_scanned x first_ symbols absolute table cx closed pic still once held (good := BaldStage.Plain) (fun n h => ?_) (h.scannable file old f holds) places first last all
    indices range ⟨few,object.room.2⟩ (fun i lt => ?_) out (by rw [sum]; exact space) (by rw [sum]; exact space')
  · rcases h with rfl | h
    · decide
    · exact (by decide : ∀ n ∈ LinkObjects.ordinaryCodes, n ∈ plain) n h
  · simp only [many]
    exact sent i lt

#print axioms linked_scanned
end Scan.Reads
