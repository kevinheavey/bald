import UnwindCompressed
import MachoLinkUnwound

/-! The bytes that both encoders return, as a table in which the unwinder can search. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_write bald_macho_unwind_table
open UnwindBytes UnwindTable UnwindRegular
open MachoLink.Runtime (mode)
open MachoLink.Tables.Unwinding (Stored Made table rowsOf hasLsda)
namespace UnwindBlob

set_option linter.unusedSimpArgs false

/-- The bytes `blob` have the entries `es`. Where several say the same, one can stand for all. -/
def Shows (x64 : Bool) (dwarf : Nat) (names : List Std.U32) (finish : Nat) (es : List Item) (blob : List UInt8) : Prop :=
  if es = [] then blob = [] else ∃ common groups, Made common (names.map (·.val)) finish groups ∧ blob = table common (names.map (·.val)) finish groups ∧
    ∀ at_, Option.Rel (MachoLink.Unwound.Serves x64 dwarf) (MachoLink.Unwound.governs (es.map entry) at_) (MachoLink.Unwound.governs (rowsOf groups) at_)

theorem made_is {es : List Item} {common names : List Std.U32} {ps : List write.Page} {finish : Std.U32}
    (good : Divides (common.map (·.val)) es ps) (few : common.length ≤ 127) (small : (made es common ps names finish).length < 2^32)
    (sorted : Increasing finish.val es) (flags : ∀ e ∈ es, e.lsda_off.isSome = hasLsda e.encoding.val) :
    Made (common.map (·.val)) (names.map (·.val)) finish.val (cut es ps) := by
  have words : ∀ l : List Std.U32, ∀ c ∈ l.map (·.val), c < 2^32 := by
    intro l c mem
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp mem
    exact v.hBounds
  refine ⟨small,finish.hBounds,⟨by simpa using few,words common⟩,words names,groups_fit good flags,?_,?_⟩
  · rw [rows_cut good]; exact List.pairwise_map.mpr sorted.1
  · rw [rows_cut good]
    intro r mem
    obtain ⟨e,inside,rfl⟩ := List.mem_map.mp mem
    exact sorted.2 e inside

theorem governs_map (es : List Item) (at_ : Nat) :
    MachoLink.Unwound.governs (es.map entry) at_ = (UnwindCompressed.governs es at_).map entry := by
  unfold MachoLink.Unwound.governs UnwindCompressed.governs
  rw [List.filter_map,List.getLast?_map]; rfl

theorem same (x64 : Bool) (dwarf : Nat) (o : Option Stored) : Option.Rel (MachoLink.Unwound.Serves x64 dwarf) o o := by
  cases o with
  | none => exact .none
  | some e => exact .some ⟨rfl,rfl,Nat.le_refl _,.inl rfl⟩

theorem regular_shows {es : Slice Item} {names : Slice Std.U32} {finish : Std.U32} {out : Bytes} {x64 dwarf}
    (h : regular es names finish = ok (.Ok out)) (flags : ∀ e ∈ es.val, e.lsda_off.isSome = hasLsda e.encoding.val) :
    Shows x64 dwarf names.val finish.val es.val (raw out.val) := by
  obtain ⟨r,run,is⟩ := regular_written es names finish
  rw [h] at run
  obtain rfl : core.result.Result.Ok out = r := by simpa using run
  rcases is with ⟨sorted,size_,o,same_,none_,some_⟩ | ⟨_,why,bad⟩
  · cases same_
    unfold Shows
    split
    · next e => simp [none_ e,raw]
    · next e =>
      obtain ⟨ps,sums,pages,is⟩ := some_ e
      have good : Divides (([] : List Std.U32).map (·.val)) es.val ps := sums.divides
      refine ⟨[],_,made_is good (Nat.zero_le _) (by rw [made_length e sums pages]; exact size_) sorted flags,is,fun at_ => ?_⟩
      rw [rows_cut good]; exact same ..
  · cases bad

theorem reads_mode {x86 : Bool} {e : Item} : UnwindCompressed.Reads x86 e ↔ x86 = true ∧ mode e.encoding.val = 3 := by
  unfold UnwindCompressed.Reads
  refine and_congr_right fun _ => ?_
  have value : bald_macho_types.UNWIND_MODE_MASK.val = (2^4-1)*2^24 := by simp [bald_macho_types.UNWIND_MODE_MASK]
  have three : X86_MODE_STACK_IND.val = 3*2^24 := by simp [X86_MODE_STACK_IND]
  have mask : e.encoding.val &&& bald_macho_types.UNWIND_MODE_MASK.val = e.encoding.val/2^24%16*2^24 := by
    rw [value]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and,Nat.testBit_mul_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_div_two_pow,
      show (16 : Nat) = 2^4 from rfl,Nat.testBit_mod_two_pow]
    by_cases low : 24 ≤ i
    · simp only [low,decide_true,Bool.true_and,Nat.sub_add_cancel low]; rw [Bool.and_comm]
    · simp [low]
  rw [mask,three]
  unfold mode
  constructor <;> intro h <;> omega

/-- No two functions name the same record in `__eh_frame`. -/
def Single (dwarf : Nat) (es : List Item) : Prop := ∀ a ∈ es, ∀ b ∈ es, a.encoding = b.encoding → mode a.encoding.val = dwarf →
  a.encoding.val%2^24 ≠ 0 → a.func_off = b.func_off

theorem compressed_shows {es : Slice Item} {names : Slice Std.U32} {finish : Std.U32} {out : Bytes} {x64 : Bool} {dwarf}
    (h : compressed es names finish x64 = ok (.Ok out)) (flags : ∀ e ∈ es.val, e.lsda_off.isSome = hasLsda e.encoding.val)
    (single : Single dwarf es.val) : Shows x64 dwarf names.val finish.val es.val (raw out.val) := by
  obtain ⟨r,run,is⟩ := UnwindCompressed.compressed_written es names finish x64
  rw [h] at run
  obtain rfl : core.result.Result.Ok out = r := by simpa using run
  rcases is with ⟨o,same_,sorted,none_,some_⟩ | ⟨⟨why,bad⟩,_⟩
  · cases same_
    unfold Shows
    split
    · next e => simp [none_ e,raw]
    · next e =>
      obtain ⟨fs,common,ps,folded,good,few,small,is⟩ := some_ e
      refine ⟨_,_,made_is good few small (folded.increasing sorted) (fun e mem => flags e (folded.sublist.subset mem)),is,fun at_ => ?_⟩
      rw [rows_cut good,governs_map,governs_map]
      have serves := folded.serves sorted.1 at_
      have inside : ∀ {l : List Item} {e}, UnwindCompressed.governs l at_ = some e → e ∈ l := fun h =>
        (List.mem_filter.mp (List.mem_of_getLast? h)).1
      cases a : UnwindCompressed.governs es.val at_ <;> cases b : UnwindCompressed.governs fs at_ <;> rw [a,b] at serves
      · exact .none
      · cases serves
      · cases serves
      · next e e' =>
        cases serves with | some serves =>
        obtain ⟨code,lsda,start⟩ := serves
        have eq : (entry e').code = (entry e).code := by simp only [entry,code]
        have table_ : (entry e').lsda = (entry e).lsda := by simp only [entry,lsda]
        rcases start with start | ⟨none_,reads,lt⟩
        · exact .some ⟨eq,table_,by simp only [entry,start]; exact Nat.le_refl _,.inl (by simp only [entry,start])⟩
        · refine .some ⟨eq,table_,Nat.le_of_lt lt,.inr ⟨by simp [entry,none_],fun ⟨x,m⟩ => reads (reads_mode.mpr ⟨x,m⟩),fun m => ?_⟩⟩
          by_contra some_
          have := single e (inside a) e' (folded.sublist.subset (inside b)) code.symm m some_
          rw [this] at lt; omega
  · cases bad

#print axioms regular_shows
#print axioms compressed_shows
end UnwindBlob
