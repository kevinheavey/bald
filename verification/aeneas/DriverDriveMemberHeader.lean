import ParseTables
import ParseReference
import DriverProductionObserveInput

/-! Follow the machine word at offset 18 into the eager object.
Neither the reference's successful read nor the object's machine is
an additional input when DriverFreshExits.plain holds. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace LinkReference.Equivalence.DriverDriveMember
open bald_input_parse bald_input_parse.bald_input_parse_tables
open Relr.Elf.Objects (readInfoAs)

theorem readOfPlain {b : ByteArray} (p : DriverFreshExits.plain b) :
    ∃ f, readInfoAs 8 1 b = .ok f := by
  unfold DriverFreshExits.plain DriverFreshExits.eager at p
  dsimp only at p
  split at p
  · cases p
  cases h : readInfoAs 8 1 b with
  | ok f => exact ⟨_,rfl⟩
  | error e => rw [h] at p; cases p

theorem policy {b : ByteArray} (p : DriverFreshExits.plain b) :
    Relr.Elf.number b 18 2 = 62 := by
  obtain ⟨_,read⟩ := readOfPlain p
  exact (header_of read).1.machine

variable {σ : Type} [Foreign σ] [Calls σ]

omit [Calls σ] in
/-- The alignment retry can replace the section slice, never the ELF header. -/
private theorem kept {storage} {nm : Str} {hs hs' policy_ s}
    (h : scan_sections (σ := σ) storage nm hs policy_ = ok (.Ok (.Object s),hs')) :
    hs'.ehdr = hs.ehdr := by
  unfold scan_sections at h
  peel h with r walk
  peel h with cf go
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  · cases v with
    | Object _ =>
      peel h with p e
      cases same e
      cases same h
      rfl
    | Lto =>
      peel h with p e
      cases same e
      cases same h
    | Unaligned =>
      peel h with p e
      cases same e
      replace h := (tested h).resolve_right fun ⟨no,_⟩ => no rfl
      obtain ⟨_,h⟩ := h
      peel h with l norm
      peel h with r second
      cases same h
      rfl
  · peel h with r bad
    cases same h
    exact (residual bad).elim

set_option maxHeartbeats 1200000 in
theorem machine (layouts : Layouts σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f} (gnu : options.lld = false)
    (read : readInfoAs 8 1 (bytes d.val) = .ok f)
    (h : object_file (σ := σ) par storage nm d options = ok (.Ok (some a))) :
    a.e_machine.val = 62 := by
  have head := (header_of read).1
  have start := head.start
  have count := head.count
  have plain : Plain (bytes d.val) := ⟨head.elf64,head.little,head.machine,by omega,by omega⟩
  have size := head.size
  rw [bytes_size] at size
  unfold object_file at h
  peel h with b _b
  skip h with _absent
  iterate 3 peel h with _a _call
  peel h with r parse
  pass h with hs e
  subst e
  have headers := headers_ok layouts plain parse
  peel h with probe _p
  peel h with r scan_
  obtain ⟨r,hs'⟩ := r
  pass h with walk e
  subst e
  cases walk with
  | Lto => cases same h
  | Unaligned => cases same h
  | Object s =>
    have eq := kept scan_
    replace h := (tested h).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,h⟩ := h
    peel h with _r _tables
    pass h with t _e
    iterate 2 peel h with _r _call
    pass h with _v _e
    peel h with _r _relocs
    pass h with p _e
    iterate 3 peel h with _r _call
    pass h with dec _e
    iterate 10 peel h with _r _call
    pass h with ct _e
    peel h with _r _classes
    pass h with c _e
    iterate 18 peel h with _r _call
    cases same h
    change hs'.ehdr.e_machine.val = 62
    rw [eq,headers.ehdr.machine,field_field _ _ _ _ _ (by decide),
      ← LinkFields.number_unsigned _ _ _ (by omega)]
    exact head.machine

#print axioms readOfPlain
#print axioms policy
#print axioms machine
end LinkReference.Equivalence.DriverDriveMember
