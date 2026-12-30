import ArgsPeValues
import CliText
import CliByteBoundary
import Straight

/-! `/functionpadmin[:N]`: the count that the option stores, in any radix that LLVM reads. -/
open Aeneas Aeneas.Std Result bald_args_pe_values
open core.num.radix CliNumeric
open CliDriver (radix)
namespace PePadding
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev code (s : Str) : List Nat := (Slice.val s).map UScalar.val

/-- The number that a word spells: `0x` hexadecimal, `0b` binary, `0o` or a leading zero octal, else decimal.
There must be a digit, and nothing else. -/
def number (word : List Nat) : Option Nat :=
  let (base,digits) := radix word
  if digits.isEmpty then none else value base 0 digits

private theorem base (bs : List Nat) : 2 ≤ (radix bs).1 ∧ (radix bs).1 ≤ 36 := by
  match bs with
  | [] | [_] => simp [radix]
  | _ :: _ :: _ => simp only [radix]; split_ifs <;> simp

private theorem split (s : Str) (edges : AsciiEdges s) :
    ∃ r d, bald_args_spelling.auto_radix_digits s = ok (r,d) ∧ (r.val,code d) = radix (code s) := by
  match hs : Slice.val s with
  | [] | [_] =>
    refine ⟨10#u32,s,?_,by rw [code,hs]; rfl⟩
    simp [bald_args_spelling.auto_radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs]
  | a :: b :: bs =>
    have atB : (Slice.val s)[1]? = some b := by simp [hs]
    simp [bald_args_spelling.auto_radix_digits,core.str.Str.as_bytes,UScalar.le_equiv,hs,Slice.index_usize,code]
    split
    · have afterA := edges 0 48#u8 (by simp [hs]; rfl) (by decide)
      split
      case h_6 =>
        rename_i h120 h88 h98 h66 h111
        have misses : b.val ≠ 120 ∧ b.val ≠ 88 ∧ b.val ≠ 98 ∧ b.val ≠ 66 ∧ b.val ≠ 111 :=
          ⟨fun h => h120 (UScalar.eq_of_val_eq h),fun h => h88 (UScalar.eq_of_val_eq h),
           fun h => h98 (UScalar.eq_of_val_eq h),fun h => h66 (UScalar.eq_of_val_eq h),
           fun h => h111 (UScalar.eq_of_val_eq h)⟩
        simp [core.str.Str.split_at,afterA,hs,radix,misses]
        rfl
      all_goals
        have afterB := edges 1 _ atB (by decide)
        simp [core.str.Str.split_at,afterB,hs,radix]
        rfl
    · rename_i ne
      have different : a.val ≠ 48 := fun h => ne (UScalar.eq_of_val_eq h)
      simp [radix,different,hs]

/-- Rust alone would take a plus sign after the prefix. -/
private theorem digits (r : Nat) (hr : 2 ≤ r ∧ r ≤ 36) (b : Nat) (bs : List Nat) (n : Std.U64) :
    (b ≠ 43 ∧ unsigned r (b :: bs) = .Ok n) ↔ value r 0 (b :: bs) = some n.val := by
  by_cases plus : b = 43
  · subst b; simp [value,digit,Nat.not_lt_of_ge hr.2]
  · have eq : unsigned r (b :: bs) = accumulate r 0#u64 (b :: bs) := by cases bs <;> simp [unsigned,plus]
    rw [eq]
    simpa [plus] using accumulate_iff r (by omega) 0#u64 n (b :: bs)

theorem reads (s : Str) (edges : AsciiEdges s) (n : Std.U64) :
    ∃ o, bald_args_spelling.numbers.llvm_unsigned s 0#u32 = ok o ∧ (o = some n ↔ number (code s) = some n.val) := by
  obtain ⟨r,d,run,spec⟩ := split s edges
  have within := base (code s)
  rw [← spec] at within
  have plus : core.str.pattern.character '+' = [43#u8] := by decide +kernel
  unfold bald_args_spelling.numbers.llvm_unsigned number
  rw [← spec]
  simp only [ite_true,run,bind_ok,bind_tc_ok]
  cases h : Slice.val d with
  | nil =>
    have empty : core.str.Str.is_empty d = ok true := congrArg (fun l => ok (List.isEmpty l)) h
    exact ⟨none,by simp [empty],by simp [code,h]⟩
  | cons b bs =>
    have empty : core.str.Str.is_empty d = ok false := congrArg (fun l => ok (List.isEmpty l)) h
    have parsed : core.num.U64.from_str_radix d r = ok (unsigned r.val (b.val :: bs.map UScalar.val)) := by
      unfold core.num.U64.from_str_radix
      rw [ite_eq_left within]
      exact congrArg (fun l => ok (unsigned r.val (List.map UScalar.val l))) h
    have key := digits r.val within b.val (bs.map UScalar.val) n
    have lead : core.str.Str.starts_with core.str.pattern.PatternChar d '+' = ok (decide (b.val = 43)) := by
      rw [CliText.startsChar,plus]
      refine (congrArg (fun l => ok (List.isPrefixOf [43#u8] l)) h).trans (congrArg ok ?_)
      rw [List.isPrefixOf,List.isPrefixOf,Bool.and_true,Bool.beq_eq_decide_eq]
      exact decide_eq_decide.mpr ⟨fun e => by rw [← e]; rfl,fun e => (UScalar.eq_of_val_eq e).symm⟩
    have code_ : code d = b.val :: bs.map UScalar.val := by simp [code,h]
    simp only [code_,List.isEmpty_cons,Bool.false_eq_true,ite_false,← key,empty,parsed,lead,bind_ok,bind_tc_ok]
    generalize unsigned r.val (b.val :: bs.map UScalar.val) = u at parsed ⊢
    cases u <;> by_cases p : b.val = 43 <;>
      simp [core.result.Result.ok,core.option.Try.branch,core.option.FromResidual.from_residual,core.bool.Bool.then_some,p,empty,parsed,lead]

/-- A bare or empty option leaves the count to the machine. A number below 2^32 is stored as it is, also the
largest one, and anything else is refused with the old setting in place. -/
theorem padding_exact (slot : bald_args_pe.FunctionPadding) (operand : Option Str) (edges : ∀ s, operand = some s → AsciiEdges s) :
    match operand with
    | none => set_function_padding slot none = ok (.Ok (),.MachineDefault)
    | some word =>
      if word = toStr "" then set_function_padding slot (some word) = ok (.Ok (),.MachineDefault)
      else match (number (code word)).filter (· < 2 ^ 32) with
        | some n => ∃ count : Std.U32, count.val = n ∧ set_function_padding slot (some word) = ok (.Ok (),.Bytes count)
        | none => set_function_padding slot (some word) = ok (.Err word,slot) := by
  cases operand with
  | none => rfl
  | some word =>
    have eq : core.str.traits.PartialEqStr.eq word (toStr "") = ok (decide (word = toStr "")) := rfl
    dsimp only
    split
    · rename_i h
      subst h
      simp [set_function_padding]
    · rename_i filled
      have read := reads word (edges word rfl)
      have small (n : Std.U64) : set_function_padding.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once () n =
          ok (if h : n.val < 2 ^ 32 then some (UScalar.ofNatCore n.val h) else none) := by
        obtain ⟨r,run,small,large⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec n)
        have top : Std.U32.max = 2 ^ 32 - 1 := by rw [U32.max_eq]; rfl
        unfold set_function_padding.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32.call_once
        rw [run]
        split
        · rename_i h
          obtain ⟨x,rfl,v⟩ := small (by omega)
          have : x = (UScalar.ofNatCore n.val h : Std.U32) := UScalar.eq_of_val_eq (by rw [v,UScalar.ofNatCore_val_eq])
          simp [core.result.Result.ok,this]
        · obtain rfl := large (by omega)
          simp [core.result.Result.ok]
      obtain ⟨o,run,_⟩ := read 0#u64
      have is (n : Std.U64) : o = some n ↔ number (code word) = some n.val := by
        obtain ⟨p,again,h⟩ := read n
        rw [run] at again
        obtain rfl : o = p := by simpa using again
        exact h
      have stored : set_function_padding slot (some word) = (do
          let o1 ← core.option.Option.and_then set_function_padding.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU32 o ()
          match o1 with
          | none => ok (.Err word,slot)
          | some n => ok (.Ok (),bald_args_pe.FunctionPadding.Bytes n)) := by
        simp [set_function_padding,filled,run]; rfl
      cases o with
      | none =>
        have no : (number (code word)).filter (· < 2 ^ 32) = none := by
          cases h : number (code word) with
          | none => rfl
          | some n =>
            rw [Option.filter_some,ite_eq_right]
            intro lt
            have lt : n < 2 ^ 32 := by simpa using lt
            have := (is (UScalar.ofNatCore n (lt.trans (by decide)))).mpr (by rw [h,UScalar.ofNatCore_val_eq])
            contradiction
        rw [no]
        simp [stored,core.option.Option.and_then]
      | some n =>
        rw [(is n).mp rfl,Option.filter_some]
        by_cases lt : n.val < 2 ^ 32
        · rw [ite_eq_left (by simpa using lt)]
          exact ⟨UScalar.ofNatCore n.val lt,UScalar.ofNatCore_val_eq _,by
            rw [stored]; simp only [core.option.Option.and_then,small,dite_eq_left lt,bind_ok,bind_tc_ok]⟩
        · rw [ite_eq_right (by simpa using lt)]
          rw [stored]; simp only [core.option.Option.and_then,small,dite_eq_right lt,bind_ok,bind_tc_ok]

/-- `/functionpadmin:0x10` -/
theorem padding_example : ∃ count : Std.U32, count.val = 16 ∧
    set_function_padding .MachineDefault (some (toStr "0x10")) = ok (.Ok (),.Bytes count) := by
  have h := padding_exact .MachineDefault (some (toStr "0x10")) (by rintro _ ⟨⟩; exact ascii_edges _ _)
  have full : toStr "0x10" ≠ toStr "" := by decide +kernel
  have sixteen : (number (code (toStr "0x10"))).filter (· < 2 ^ 32) = some 16 := by decide +kernel
  simpa only [full,ite_false,sixteen] using h

#print axioms padding_exact
#print axioms padding_example
end PePadding
