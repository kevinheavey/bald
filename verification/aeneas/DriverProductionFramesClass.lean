import DriverDomainNames
import InputParse
import ParseRun
import StubBytes

/-! The mode-aware frame spelling test from the object parser. The raw domain
excludes dotted spellings as well as the exact spelling for allocated rows.
The null row may have an arbitrary spelling. -/
open Aeneas Aeneas.Std Result
open LinkReference.Equivalence SystemLink
open CoreLink (letters)
open bald_input_parse bald_input_parse.bald_section_class
namespace DriverProductionFramesClass

private theorem same {k : Std.Usize} (n : Slice Std.U8) (a : Std.Array Std.U8 k) :
    core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n a =
      ok (n.val.map UScalar.val == a.val.map UScalar.val) := by
  rw [Stub.equal]
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,beq_iff_eq,
    (List.map_injective_iff.mpr fun _ _ h => UScalar.eq_of_val_eq h).eq_iff]

/-- The exact spelling is special in both modes. Only GNU collects a dotted
suffix, including an empty suffix after the dot. -/
theorem name_exact (n : Slice Std.U8) (lld : Bool) :
    is_eh_frame n lld =
      ok (n.val.map UScalar.val == letters ".eh_frame" ||
        !lld && (letters ".eh_frame.").isPrefixOf (n.val.map UScalar.val)) := by
  unfold is_eh_frame
  simp only [same,core.slice.Slice.starts_with_u8,lift,bind_ok]
  change (if (n.val.map UScalar.val == letters ".eh_frame") = true then ok true else
    if lld then ok false else ok ((letters ".eh_frame.").isPrefixOf (n.val.map UScalar.val))) = _
  cases (n.val.map UScalar.val == letters ".eh_frame") <;> cases lld <;> rfl

theorem raw {b : ByteArray} {path : String} {o : ObjectFile}
    (reg : DriverGnuDomain.regular b = true) (read : ObjectFile.read path b = .ok o)
    (i : Nat) (lt : i < o.sections.size) (alloc : o.sections[i]!.alloc = true)
    (n : Slice Std.U8) (spelling : n.val.map UScalar.val = letters o.sections[i]!.name)
    (lld : Bool) : is_eh_frame n lld = ok false := by
  have absent := (DriverDomainNames.absent reg read i lt).1 alloc
  have exactName : (letters o.sections[i]!.name == letters ".eh_frame") = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have : o.sections[i]!.name = ".eh_frame" := letters_injective (eq_of_beq h)
    simp [Frames.named,this] at absent
  have dotted : ∀ s ∈ DriverDomainNames.permitted,
      (letters ".eh_frame.").isPrefixOf (letters s) = false := by decide +kernel
  rcases DriverDomainNames.sectionName reg read i lt with ⟨_,_,dead⟩ | allowed
  · cases alloc.symm.trans dead
  rw [name_exact,spelling,exactName,dotted _ allowed,Bool.and_false,Bool.false_or]

/-- Bit 6 of the translated byte is the EH_FRAME flag. -/
def marked (c : Std.U8) := c.bv.getLsbD 6

theorem unmarked (c : Std.U8) : marked c = false ↔ c &&& SectionClass.EH_FRAME = 0#u8 := by
  unfold SectionClass.EH_FRAME
  rw [UScalar.eq_equiv_bv_eq]
  change c.bv.getLsbD 6 = false ↔ c.bv &&& 64#8 = 0#8
  exact (by decide : ∀ b : BitVec 8, b.getLsbD 6 = false ↔ b &&& 64#8 = 0#8) c.bv

private theorem marked_or (c d : Std.U8) : marked (c ||| d) = (marked c || marked d) := by
  change (c.bv ||| d.bv).getLsbD 6 = _
  rw [BitVec.getLsbD_or]
  rfl

private theorem selected {p : Prop} [Decidable p] {x y z : Std.U8}
    (run : (if p then ok x else ok y) = ok z)
    (a : marked x = false) (b : marked y = false) : marked z = false := by
  split at run <;> rw [← ParseRun.same run] <;> assumption

private theorem from_header {h : bald_elf_abi.Shdr} {c : Std.U8}
    (run : SectionClass.of h = ok c) : marked c = false := by
  have alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
    rw [bald_elf_types.SHF_ALLOC,Straight.shl _ _ (by decide)]; rfl
  have merge : bald_elf_types.SHF_MERGE = ok 16#u64 := by
    rw [bald_elf_types.SHF_MERGE,Straight.shl _ _ (by decide)]; rfl
  have group : bald_elf_types.SHF_GROUP = ok 512#u64 := by
    rw [bald_elf_types.SHF_GROUP,Straight.shl _ _ (by decide)]; rfl
  have retain : SHF_GNU_RETAIN = ok 2097152#u64 := by
    rw [SHF_GNU_RETAIN,bald_elf_types.SHF_GNU_RETAIN,Straight.shl _ _ (by decide)]; rfl
  have pinned : marked SectionClass.GC_PINNED = false := by unfold SectionClass.GC_PINNED; rfl
  have copied : marked SectionClass.COPIED = false := by unfold SectionClass.COPIED; rfl
  have named : marked SectionClass.NAMED = false := by unfold SectionClass.NAMED; rfl
  simp only [SectionClass.of,alloc,merge,group,retain,bind_ok,lift] at run
  peel run with a ra
  peel run with b rb
  peel run with d rd
  have ha := selected ra (by unfold SectionClass.ALLOC; rfl) rfl
  have hb := selected rb (by rw [marked_or,ha]; unfold SectionClass.MERGE; rfl) ha
  have hd := selected rd (by rw [marked_or,hb,pinned]; rfl) hb
  split at run
  · rw [← ParseRun.same run,marked_or,marked_or,hd,copied,named]; rfl
  peel run with x _rx
  peel run with y _ry
  peel run with e re
  peel run with f rf
  have he : marked e = false := by
    split at re
    · rw [← ParseRun.same re]; exact hd
    · exact selected re (by rw [marked_or,hd,copied]; rfl) hd
  have hf := selected rf he (by rw [marked_or,he,named]; rfl)
  simp only [core.hint.cold_path,bind_ok] at run
  split at run
  · exact selected run (by rw [marked_or,hf,pinned]; rfl) hf
  · rw [← ParseRun.same run]; exact hf

/-- The parser can store the header class directly, record a plain hint,
or test the measured spelling. Each premise concerns a successful call. -/
theorem classes {b : ByteArray} {path : String} {o : ObjectFile}
    (reg : DriverGnuDomain.regular b = true) (read : ObjectFile.read path b = .ok o)
    (i : Nat) (lt : i < o.sections.size) (alloc : o.sections[i]!.alloc = true)
    (n : Slice Std.U8) (spelling : n.val.map UScalar.val = letters o.sections[i]!.name)
    (lld : Bool) {h : bald_elf_abi.Shdr} {c : Std.U8} (init : SectionClass.of h = ok c) :
    marked c = false ∧
      (∀ d, SectionClass.with_plain_gc_name c = ok d → marked d = false) ∧
      (∀ d, SectionClass.with_gc_name_for c n h lld = ok d → marked d = false) := by
  have base := from_header init
  have named : marked SectionClass.GC_NAMED = false := by unfold SectionClass.GC_NAMED; rfl
  have pinned : marked SectionClass.GC_PINNED = false := by unfold SectionClass.GC_PINNED; rfl
  have sframe : marked SectionClass.SFRAME = false := by unfold SectionClass.SFRAME; rfl
  refine ⟨base,?_,?_⟩
  · intro d run
    unfold SectionClass.with_plain_gc_name at run
    repeat peel run with x hx
    simp only [lift] at hx
    rw [← ParseRun.same run,← ParseRun.same hx,marked_or,base,named]; rfl
  intro d run
  have no := raw reg read i lt alloc n spelling lld
  simp only [SectionClass.with_gc_name_for,no,lift,bind_ok,Bool.false_eq_true,ite_false] at run
  peel run with loaded _loaded
  split at run
  swap
  peel run with source _source
  split at run
  · rw [← ParseRun.same run]; exact base
  all_goals
    peel run with pin _pin
    peel run with k rk
    have off := selected rk (by rw [marked_or,marked_or,base,named,pinned]; rfl)
      (by rw [marked_or,base,named]; rfl)
    peel run with t _rt
    exact selected run (by rw [marked_or,off,sframe]; rfl) off

/-- Mode controls use the same slice and translation for both drivers. -/
theorem dotted_modes (n : Slice Std.U8)
    (spelling : n.val.map UScalar.val = letters ".eh_frame.text") :
    is_eh_frame n false = ok true ∧ is_eh_frame n true = ok false := by
  rw [name_exact,name_exact,spelling]
  exact ⟨rfl,rfl⟩

theorem exact_modes (n : Slice Std.U8) (spelling : n.val.map UScalar.val = letters ".eh_frame")
    (lld : Bool) : is_eh_frame n lld = ok true := by
  rw [name_exact,spelling,beq_self_eq_true,Bool.true_or]

theorem near_miss (n : Slice Std.U8) (spelling : n.val.map UScalar.val = letters ".eh_frame_hdr")
    (lld : Bool) : is_eh_frame n lld = ok false := by
  rw [name_exact,spelling]
  cases lld <;> rfl

#print axioms name_exact
#print axioms raw
#print axioms unmarked
#print axioms classes
end DriverProductionFramesClass
