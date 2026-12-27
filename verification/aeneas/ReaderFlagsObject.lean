import ReaderFlagsWalk

/-! Agreement for a successful GNU-mode object_file and a successful
system read on the same bytes. No hypothesis on either returned flag. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse.ReaderFlags
open SystemLink.ReaderFlags
open Relr.Elf.Objects (readInfoAs sectionNames)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The two bits observed by stack_note, before any default stack policy. -/
def stack (features : Std.U16) : Option Bool :=
  if (bits features).1 then some (bits features).2 else none

set_option maxHeartbeats 1800000 in
theorem object_file_flags (layouts : Layouts σ) (cast : FlagCast σ) {par storage options} {nm : Str}
    {d : Slice Std.U8} {a f path o}
    (gnu : options.lld = false)
    (run : object_file (σ := σ) par storage nm d options = ok (.Ok (some a)))
    (old : readInfoAs 8 1 (bytes d.val) = .ok f)
    (read : SystemLink.ObjectFile.read path (bytes d.val) = .ok o) (x86 : o.machine = .x86)
    (index : sectionNames (bytes d.val) ≠ 0) (usual : Ordinary (headers (bytes d.val) f)) :
    stack a.section_features = note o.sections.toList ∧
    (stack a.section_features).getD false = o.execStack ∧ a.e_flags.val = o.flags := by
  obtain ⟨rows,flags,exec⟩ := fields read x86 old
  have head := (header_of old).1
  have plain : Plain (bytes d.val) :=
    ⟨head.elf64,head.little,head.machine,Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide) head.start),head.count.ne'⟩
  unfold object_file at run
  peel run with b _b
  skip run with _missing
  iterate 3 peel run with _v _e
  peel run with r parse
  pass run with hs eq
  subst eq
  have file := file_flags layouts cast plain parse
  have sameRows := directory (headers_ok layouts plain parse) (LinkObjects.tables old) index rows
  peel run with probe _p
  peel run with r scanned_
  obtain ⟨r,hs'⟩ := r
  pass run with walk e
  subst e
  cases walk with
  | Lto => cases same run
  | Unaligned => cases same run
  | Object scan_ =>
    obtain ⟨kept,seen⟩ := scanned gnu scanned_
    rw [SeenBits,sameRows,scan (aligned rows) usual] at seen
    replace run := (tested run).resolve_left fun ⟨yes,_⟩ => by rw [gnu] at yes; cases yes
    obtain ⟨_,run⟩ := run
    peel run with _v _e
    pass run with t _t
    iterate 2 peel run with _v _e
    pass run with _v _r
    peel run with _v _e
    pass run with p _p
    peel run with sf order
    iterate 2 peel run with _v _e
    pass run with _v _d
    iterate 10 peel run with _v _e
    pass run with _v _ct
    peel run with _v _e
    pass run with _v _c
    iterate 12 peel run with _v _e
    peel run with output common
    iterate 5 peel run with _v _e
    cases same run
    have result : stack output = note o.sections.toList := by
      rw [stack,large common,ordered order,seen]
      cases note o.sections.toList <;> rfl
    exact ⟨result,(congrArg (·.getD false) result).trans exec.symm,by
      change hs'.ehdr.e_flags.val = _
      rw [kept,file,flags]⟩

#print axioms object_file_flags
end bald_input_parse.ReaderFlags
