import ScanBound
open Aeneas Aeneas.Std Result bald_reloc_scan_x86_64 bald_reloc_scan_x86_64.bald_reloc_scan_x86_64_imports bald_reloc_scan_x86_64.bald_reloc_scan LinkReference.TlsLower
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
/-! What the scan notes for a whole section of an executable or of a shared library. -/
namespace Scan.Loop
open Scan.Forms Scan.Static Scan.Slots Imports bald_reloc_scan_loop bald_reloc_records
open bald_got_key (GotEntry GotTarget)
open bald_layout_types (ImportKind)
open bald_reloc_scan_loop.demands (Demands)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **A loaded section of an executable that links shared libraries.** The scan accepts it, and asks the loader for exactly the uses of symbols and the
GOT slots that `Asked` and `Sizes` give its relocations, in their order. -/
theorem program_section (x : X86) (own : x.options.initial_exec = none) (ifuncs : x.options.symbolic_ifuncs = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass x.options.pie false true false absolute = ok x.classes)
    (cx : FileCx) (image : x.options.pie = true → cx.common.pic = true) (program : Program cx) (machine : cx.obj.e_machine.val = 62) (once : cx.common.all_errors = false)
    (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (space : text.bytes.val.length + 32 ≤ Std.Usize.max)
    (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (n : Nat → Std.Usize) (left : Nat → Bool) (named stub : Nat → List GotTarget)
    (asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) → (∀ j, j + 1 = i.val → (n j).val = 0) →
      (row r).offset ≤ text.bytes.val.length ∧ (cx.common.pic = true → (row r).code ∈ distances → Strong cx (row r).symbol) ∧
        (x.options.pie = true → (row r).code ∉ narrow ∧ (absolute = true → (row r).code ∈ moved → Moving cx r)) ∧
        (left i.val = decide ((row r).code = 1) ∧ Asked x.options.pie cx text rows i r (uses i.val) (new i.val) (n i.val) ∨
          Sizes cx text r (uses i.val) (left i.val) ∧ new i.val = [] ∧ n i.val = 0#usize) ∧
          named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else []))
    (quiet : ∀ i, (n i).val = 1 → uses (i + 1) = [] ∧ new (i + 1) = [] ∧ (n (i + 1)).val = 0 ∧ left (i + 1) = false ∧ named (i + 1) = [] ∧ stub (i + 1) = [])
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows named) (whole rows stub) more out b := by
  refine section_notes cx.has_ifuncs x cx ⟨program.known,program.named⟩ machine once shndx text rows head is loaded small uses new n left named stub (fun i r here before => ?_) quiet out honest more room
  have lt : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans here
    simp at this
  obtain ⟨inside,strong,wide,⟨is_,asked⟩ | ⟨size,none_,zero⟩,isNamed,isStub⟩ := asked i r here before
  rotate_left
  · rw [none_,zero]
    exact ⟨left i.val,by rw [decide_eq_false size.other,Bool.false_or],size_ready x _ _ absolute table cx ⟨program.known,program.named⟩ shndx text rows small i r lt size,isNamed,isStub⟩
  refine ⟨false,by rw [is_,Bool.or_false],?_,isNamed,isStub⟩
  by_cases checked : x.options.pie = true ∧ absolute = true ∧ (row r).code ∈ moved
  · obtain ⟨pie,yes,type_⟩ := checked
    rw [pie,yes] at table
    exact checked_ready x ifuncs table cx (image pie) program machine shndx text rows small i r lt (strong (image pie)) type_ ((wide pie).2 yes type_) asked
  · refine asked_ready x own ifuncs keep absolute table cx program machine shndx text rows small space i r lt inside strong (fun p => (wide p).1) (fun p => ?_) asked
    by_cases q : absolute = true
    · exact .inr fun m => checked ⟨p,q,m⟩
    · exact .inl (by simpa using q)

/-- **A loaded section of a shared library.** The scan accepts it, and asks the loader for exactly the uses of symbols and the GOT slots that `Exports`,
`Sizes` and, for an exported IFUNC, `Resolves` give its relocations, in their order. -/
theorem library_section (x : X86) (own : x.options.initial_exec = none) (keep : x.options.keep_slots = false) (absolute : Bool)
    (table : bald_reloc_scan_x86_64_classes.build_rclass false true true false absolute = ok x.classes)
    (cx : FileCx) (ifuncs : Apart x cx) (dso : Dso cx) (once : cx.common.all_errors = false) (shndx : Std.Usize) (text : X86Section) (rows : Relocations)
    (head : bald_elf_abi.Shdr) (is : cx.obj.sections.val[shndx.val]? = some head) (loaded : head.sh_flags &&& 2#u64 ≠ 0#u64)
    (small : shndx.val < 2^32 ∧ count rows < 2^32) (uses : Nat → List (Id × ImportKind)) (new : Nat → List GotEntry) (left : Nat → Bool) (named stub : Nat → List GotTarget)
    (asked : ∀ (i : Std.Usize) r, Relocations.get rows i = ok (some r) →
      ∃ late, left i.val = (decide ((row r).code = 1) || late) ∧ (Exports cx text r (uses i.val) (new i.val) late ∨ Sizes cx text r (uses i.val) late ∧ new i.val = [] ∨
        Resolves x cx text r (uses i.val) (new i.val) late) ∧
        named i.val = (if cx.has_ifuncs then ifuncsOf cx r else []) ∧ stub i.val = (if cx.has_ifuncs then stubsOf cx head r else []))
    (out : Demands) (honest : Honest out) (more : Nat) (room : Room out (count rows + more)) :
    ∃ b, scan_relocations cx.has_ifuncs (target (σ := σ)) x cx shndx rows true text out = ok (.Ok (),x,text,b) ∧
      Grows (whole rows uses) (whole rows new) (whole rows (fields shndx.val left)) (whole rows named) (whole rows stub) more out b := by
  refine section_notes cx.has_ifuncs x cx dso.toListed dso.machine once shndx text rows head is loaded small uses new (fun _ => 0#usize) left named stub (fun i r here _ => ?_) (by simp) out honest more room
  have lt : i.val < count rows := by
    by_contra over
    have := (past rows i over).symm.trans here
    simp at this
  obtain ⟨late,is_,asked,isNamed,isStub⟩ := asked i r here
  refine ⟨late,is_,?_,isNamed,isStub⟩
  rcases asked with asked | ⟨size,none_⟩ | resolves
  · exact exports_ready x own ifuncs keep absolute table dso shndx text rows small i r lt asked
  · rw [none_]
    exact size_ready x _ _ absolute table cx dso.toListed shndx text rows small i r lt size
  · exact resolves_ready x own keep absolute table cx dso shndx text rows small i r lt resolves

#print axioms program_section
#print axioms library_section
end Scan.Loop
