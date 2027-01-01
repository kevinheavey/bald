import ContentsRefuse

/-! When the reference sees no section requiring a rewrite, the section walk
cannot request a rewrite. This includes the walk after alignment repair. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open bald_input_parse_tables
open bald_elf_abi (Shdr)
open Relr.Elf.Objects (FileInfo)
open LinkReference.Equivalence (label)

/-- Check even unloaded, empty and null sections. Bald checks compression before
dispatching on section kind and before inspecting any payload. -/
def plainSections (b : ByteArray) (f : FileInfo) : Bool :=
  f.sections.toList.all fun s =>
    s.flags &&& 0x800 == 0 && !LinkFinish.hasPrefix (label b f s) ".zdebug_" &&
      !(s.kind == 3 && LinkFinish.hasPrefix (label b f s) ".stabstr\x00")

namespace ParsePlain

def legacy : List Std.U8 := [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8,95#u8]

def stabs : List Std.U8 := [46#u8,115#u8,116#u8,97#u8,98#u8,115#u8,116#u8,114#u8,0#u8]

def marker (names : Slice Std.U8) (x : Shdr) : Prop :=
  x.sh_flags.val &&& 0x800 ≠ 0 ∨ legacy <+: names.val.drop x.sh_name.val ∨
    (x.sh_type.val = 3 ∧ stabs <+: names.val.drop x.sh_name.val)

theorem kind_marker {s t : SectionScan} {i x nm} (h : SectionScan.note_kind s i x nm = ok t) :
    t.has_rewrites = s.has_rewrites ∨ (x.sh_type.val = 3 ∧ stabs <+: nm.val) := by
  unfold SectionScan.note_kind at h
  repeat' first
    | (cases same h; exact .inl rfl)
    | (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h
    | dsimp only at h
  rename_i _ ty dot made b starts yes
  cases same made
  exact .inr ⟨by rw [ty]; rfl,starts_ok starts yes⟩

theorem gnu_keeps {s t : SectionScan} {x nm p b}
    (h : SectionScan.note_gnu s x nm p = ok (b,t)) : t.has_rewrites = s.has_rewrites := by
  unfold SectionScan.note_gnu at h
  repeat' first
    | (cases same h; rfl)
    | (replace h := bind_ok.mp h; obtain ⟨_,_,h⟩ := h)
    | split at h

theorem note_marker {s t : SectionScan} {i x nm p names}
    (h : SectionScan.note s i x nm p = ok (false,t)) (named : name_at names x.sh_name = ok nm)
    (yes : t.has_rewrites = true) : s.has_rewrites = true ∨ marker names x := by
  obtain ⟨_,_,kind⟩ | h := note_path h
  · obtain same_ | ⟨ty,stab⟩ := kind_marker kind
    · exact .inl (same_.symm.trans yes)
    exact .inr (.inr (.inr ⟨ty,prefix_drop (by decide) named stab⟩))
  unfold SectionScan.note_special at h
  peel h with a _a
  peel h with b _b
  peel h with c _c
  peel h with g _g
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  focus
    peel h with r gnu
    obtain ⟨b,r⟩ := r
    obtain ⟨_,h⟩ | ⟨_,h⟩ := tested h
    · cases same h
    have kept := gnu_keeps gnu
    dsimp only at kept
    rw [← kept]
  all_goals
    peel h with flag isFlag
    cases same (compressed_flag.symm.trans isFlag)
    peel h with bits and_
    cases same and_
    peel h with z starts
    peel h with r2 kind
    cases same h
    obtain same_ | ⟨ty,stab⟩ := kind_marker kind
    case inr => exact .inr (.inr (.inr ⟨ty,prefix_drop (by decide) named stab⟩))
    rw [same_] at yes
    simp only [Bool.or_eq_true] at yes
    obtain prev | rfl := yes
    · exact .inl prev
    obtain ⟨flag,_⟩ | ⟨_,starts⟩ := tested starts
    · exact .inr (.inl (by simpa [UScalar.eq_equiv] using flag))
    · peel starts with dot isDot
      cases same isDot
      exact .inr (.inr (.inl (prefix_drop (pre := legacy) (by decide) named (starts_ok starts rfl))))

variable {σ : Type} [Foreign σ]

theorem scan_plain {storage} {nm : Str} {hs hs' policy z} {d : Slice Std.U8} {f}
    (headers : HeadersOf d hs) (tables : LinkObjects.Tables (bytes d.val) f)
    (one : OneExtra hs.sections.val) (plain : plainSections (bytes d.val) f = true)
    (run : scan_sections (σ := σ) storage nm hs policy = ok (.Ok (.Object z),hs')) :
    z.has_rewrites = false := by
  by_contra yes
  obtain ⟨x,mem,why⟩ := scan_bit (bit := fun _ rewrite => rewrite) (reason := marker)
    note_marker rfl run (by simpa using yes)
  obtain ⟨⟨l,rfl,repaired⟩,_⟩ := scan_ok one run
  obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨s,there,_,kind,_,_,_,_,_,flags⟩ := (agree_of headers tables repaired).rows _ _ at_
  have clear := List.all_eq_true.mp plain s (Array.mem_toList_iff.mpr (Array.mem_of_getElem? there))
  simp only [Bool.and_eq_true,beq_iff_eq] at clear
  rcases why with flag | dotted | ⟨ty,stab⟩
  · exact flag (by rw [flags]; exact clear.1.1)
  · have found := label_prefix (text := ".zdebug_") (pre := legacy) (by decide) (by decide)
      headers.names tables (headers_at headers tables repaired at_ there).1 dotted
    simp [found] at clear
  · have found := label_prefix (text := ".stabstr\x00") (pre := stabs) (by decide) (by decide)
      headers.names tables (headers_at headers tables repaired at_ there).1 stab
    simp [found,← kind,ty] at clear

theorem bypass [Calls σ] {par storage nm inputs expansion} (plain : inputs.has_rewrites = false) :
    bald_input_decompress.sections.parse_for_link (σ := σ) par storage nm inputs expansion = ok (.Ok none) := by
  simp [bald_input_decompress.sections.parse_for_link,plain]

#print axioms scan_plain
#print axioms bypass
end ParsePlain
end bald_input_parse
