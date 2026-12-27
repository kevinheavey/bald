import ParsePlainScan
import ReaderFile

/-! Plain section headers disable rewrites in the parser. Follow the result
of parse_for_link into the same object that supplies the eager rows. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun bald_input_parse
namespace LinkReference.Equivalence.DriverScanText
open Relr.Elf.Objects (readInfoAs)
open bald_input_parse_tables

private theorem one_extra {d : Slice Std.U8} {hs f}
    (read : readInfoAs 8 1 (bytes d.val) = .ok f) (headers : HeadersOf d hs) :
    OneExtra hs.sections.val := by
  intro i j x y hx hy kx ky
  obtain ⟨_,rows⟩ := rows_agree headers (LinkObjects.tables read)
  obtain ⟨s,gs,_,rs⟩ := rows i x hx
  obtain ⟨w,gw,_,rw_⟩ := rows j y hy
  have atS : f.sections.toList[i]? = some s := by rwa [Array.getElem?_toList]
  have atW : f.sections.toList[j]? = some w := by rwa [Array.getElem?_toList]
  refine lone (l := f.sections.toList) (p := fun s => s.kind == 18) ?_ atS atW
    (by simp [← rs.kind,kx]) (by simp [← rw_.kind,ky])
  rcases (header_of read).2.1 with ⟨_,_,_,extra,more⟩ | ⟨free,_⟩
  · cases extra with
    | none => rw [no_extra more]; simp
    | some t => rw [(extra_of more).1]; simp
  · have := List.all_eq_true.mp free s (List.mem_of_getElem? atS)
    simp [Relr.Elf.Objects.symbolIndependent,← rs.kind,kx] at this

variable {σ : Type} [Foreign σ] [Calls σ]

set_option maxHeartbeats 1200000 in
/-- A successful GNU read of plain ELF64 data retains no decompressed
overrides, including when the header walk repaired alignments. -/
theorem raw (layouts : Layouts σ) {par storage options} {nm : Str} {d : Slice Std.U8} {a f}
    (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (clear : plainSections (bytes d.val) f = true) : a.decompressed = none := by
  have head := (header_of read).1
  have start := head.start
  have count := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  unfold object_file at run
  peel run with b _b
  skip run with _absent
  iterate 3 peel run with _v _step
  peel run with r parse
  pass run with hs e
  subst e
  have headers := headers_ok layouts plain parse
  peel run with probe _probe
  peel run with r scan
  obtain ⟨r,hs'⟩ := r
  pass run with walk e
  subst e
  cases walk with
  | Lto => cases same run
  | Unaligned => cases same run
  | Object s =>
    have noRewrite := ParsePlain.scan_plain gnu headers (LinkObjects.tables read)
      (one_extra read headers) clear scan
    replace run := (tested run).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,run⟩ := run
    peel run with _r _tables
    pass run with t _e
    iterate 2 peel run with _r _step
    pass run with _v _e
    peel run with _r _relocs
    pass run with p _e
    iterate 2 peel run with _v _step
    peel run with r contents
    pass run with dec e
    subst e
    rw [ParsePlain.bypass] at contents
    swap
    · exact noRewrite
    cases same contents
    iterate 10 peel run with _v _step
    pass run with ct _e
    peel run with _r _classes
    pass run with c _e
    iterate 18 peel run with _v _step
    cases same run
    rfl

#print axioms raw
end LinkReference.Equivalence.DriverScanText
