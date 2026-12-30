import ScriptNumbers

/-! What the theorems of ScriptNumbers say of `0x10+`, `$1K+` and the word `1fh `. -/
open Aeneas Aeneas.Std Result bald_script_number
open ScriptTokens ScriptNumbers
namespace ScriptNumbersExample

local instance : Foreign Unit := ⟨fun _ => ok "",fun _ => ok ""⟩

private def text (n : Std.Usize) (s : List Std.U8) (h : s.length = n.val) : Slice Std.U8 := (Array.make n s h).to_slice

/-- GNU ld reads the longest number at the start of `0x10+`. -/
theorem gnu : ∃ v n, scan_for (text 5#usize [48#u8,120#u8,49#u8,48#u8,43#u8] rfl) .Gnu = ok (.Ok (some (v,n))) ∧
    Longest (fun t w => CToken t w ∨ SuffixToken t w) [48#u8,120#u8,49#u8,48#u8,43#u8] v.val n.val :=
  gnu_exact _ 48#u8 [120#u8,49#u8,48#u8,43#u8] rfl (by decide)

/-- In `$1K+` it reads a number or the name of a symbol. -/
theorem gnu_name : ∃ r, scan_for (text 4#usize [36#u8,49#u8,75#u8,43#u8] rfl) .Gnu = ok (.Ok r) ∧
    match r with
    | some (v,n) => Longest DollarToken [36#u8,49#u8,75#u8,43#u8] v.val n.val ∧ (name_ [36#u8,49#u8,75#u8,43#u8]).length ≤ n.val
    | none => ∀ t w, t <+: [36#u8,49#u8,75#u8,43#u8] → DollarToken t w → t.length < (name_ [36#u8,49#u8,75#u8,43#u8]).length :=
  gnu_dollar _ [49#u8,75#u8,43#u8] rfl

/-- lld reads the word `1fh`. -/
theorem lld : ∃ q, scan_for (text 4#usize [49#u8,102#u8,104#u8,32#u8] rfl) .Lld = ok q ∧
    match q with
    | .Ok (some (v,n)) => n.val = 3 ∧ LldToken [49#u8,102#u8,104#u8] v.val
    | .Ok none => False
    | .Err _ => ∀ v, ¬ LldToken [49#u8,102#u8,104#u8] v :=
  lld_exact ⟨fun _ => ⟨"",rfl⟩,fun _ => ⟨"",rfl⟩⟩ _ 49#u8 [102#u8,104#u8,32#u8] rfl (by decide)

/-- It takes `$1` for a name. -/
theorem lld_name : scan_for (text 2#usize [36#u8,49#u8] rfl) .Lld = ok (.Ok none) := lld_dollar _ [49#u8] rfl

#print axioms gnu
#print axioms gnu_name
#print axioms lld
#print axioms lld_name
end ScriptNumbersExample
