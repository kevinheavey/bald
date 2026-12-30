import PeExportRequest
import ByteText
import WordText
import OwnedText
import NumberWords

/-! Bald reads the number of an export as the Lean linker does: with the prefixes of C. -/
open Aeneas Aeneas.Std Result bald_pe_export_request
open core.num.radix
open ByteText (text)
open NumberWords
namespace OrdinalWords
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

/-- Bald takes each number that the Lean linker takes, for the same one. -/
theorem ordinal_exact {t : Slice Std.U8} {source : Str} {m : Nat} (h : PeLink.Link.number (text t.val) = .ok m) (pos : 0 < m) (small : m < 65536) :
    ∃ z, ordinal t source = ok (.Ok z) ∧ z.inner.val.val = m := by
  obtain ⟨lo,hi,read,rest⟩ := number_parts h
  obtain ⟨full,plain,value_⟩ := WordText.inBase_value hi read
  rw [chars_codes] at value_
  have ascii : Ascii t.val := by
    intro b mem
    rcases rest b mem with inside | low
    · have := plain _ (List.mem_map_of_mem (f := fun b : Std.U8 => Char.ofNat b.val) inside)
      rwa [ByteText.code (ByteText.low b)] at this
    · exact low
  obtain ⟨r,d,run,rv,dv⟩ := radix_exact t ascii
  have run : bald_args_spelling.auto_radix_digits t = ok (r,d) := run
  have valid : (Str.utf8 t).validateUTF8 = true := ByteArray.validateUTF8_eq_true_iff.mpr (OwnedText.ascii t ascii)
  rw [← dv,← rv] at value_
  rw [← dv] at full
  rw [← rv] at lo hi
  cases ds : Slice.val d with
  | nil => rw [ds] at full; simp at full
  | cons b bs =>
    rw [ds] at value_
    have first : digit b.val < r.val := by
      rw [NumberWords.code,List.map_cons,value] at value_
      by_contra no; rw [ite_eq_right no] at value_; cases value_
    have plus : b.val ≠ 43 := by intro e; rw [e] at first; have : digit 43 = 36 := by decide
                                 omega
    have minus : b.val ≠ 45 := by intro e; rw [e] at first; have : digit 45 = 36 := by decide
                                  omega
    let big : Std.U64 := .ofNatCore m (by show m < 2^64; omega)
    have parsed : core.num.U64.from_str_radix d r = ok (.Ok big) := by
      unfold core.num.U64.from_str_radix
      rw [ite_eq_left ⟨lo,hi⟩]
      show ok (unsigned r.val ((Slice.val d).map UScalar.val)) = _
      rw [ds,List.map_cons]
      have : unsigned r.val (b.val :: bs.map UScalar.val) = accumulate r.val 0#u64 (b.val :: bs.map UScalar.val) := by cases bs <;> simp [unsigned,plus]
      rw [this]
      exact congrArg ok ((accumulate_iff r.val (by omega) 0#u64 big _).mpr value_)
    have signs : core.str.Str.starts_with (core.str.pattern.PatternArrayChar 2#usize) d (Array.make 2#usize ['+','-']) = ok false := by
      have p : core.str.pattern.character '+' = [43#u8] := by decide +kernel
      have n : core.str.pattern.character '-' = [45#u8] := by decide +kernel
      have np : ¬ (43#u8 = b) := fun e => plus (by rw [← e]; rfl)
      have nn : ¬ (45#u8 = b) := fun e => minus (by rw [← e]; rfl)
      simp [core.str.Str.starts_with,core.str.pattern.width,p,n,ds,np,nn]
    have fits : big.val < 2^16 := by show m < 2^16; omega
    let small_ : Std.U16 := .ofNatCore m (by show m < 2^16; omega)
    have nonzero : small_.val ≠ 0 := by show m ≠ 0; omega
    refine ⟨⟨⟨small_,nonzero⟩⟩,?_,rfl⟩
    have short : core.num.U16.from_str_radix d r = ok (.Ok small_) := by
      unfold core.num.U16.from_str_radix
      simp only [parsed,bind_ok,bind_tc_ok]
      rw [dite_eq_left fits]; rfl
    unfold ordinal
    simp only [core.str.converts.from_utf8,valid,ite_true,core.result.Result.Insts.AnyhowContext.with_context,core.result.Result.Insts.CoreOpsTry.branch,run,signs,Bool.false_eq_true,ite_false,short,
      core.result.Result.ok,core.option.Option.Insts.AnyhowContextTNever.with_context,core.num.nonzero.NonZero.new,uncurry_apply_pair,bind_ok,bind_tc_ok]
    simp [nonzero]
#print axioms ordinal_exact

end OrdinalWords
