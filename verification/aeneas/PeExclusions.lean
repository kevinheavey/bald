import ArgsParsePe
import NameFields

/-! The names of `--exclude-symbols` and `--exclude-modules-for-implib`: the fields between separators,
without the empty ones. LLD's MinGW driver keeps a colon in a name. -/
open Aeneas Aeneas.Std Result bald_args_parse_pe bald_args_words.list
open core.str.pattern CliText NameFields
namespace PeExclusions
set_option linter.unusedSimpArgs false

/-- Take names until the list ends, at most `n` of them. -/
def names (seps : Slice Char) : Nat → Str → Result (List Str)
  | 0, _ => ok []
  | n + 1, list => do
    let first ← next_name list seps
    match first with
    | none => ok []
    | some (name1,rest) => do
      let more ← names seps n rest
      ok (name1 :: more)

theorem all_names (seps : Slice Char) (sb : List Std.U8) (single : seps.val.map character = sb.map ([·])) (n : Nat) (list : Str)
    (enough : (bytes list).length < n) :
    ∃ found, names seps n list = ok found ∧ found.map bytes = fields sb (bytes list) := by
  induction n generalizing list with
  | zero => omega
  | succ n ih =>
    obtain ⟨r,run,is⟩ := next_field seps sb single list
    have run : next_name list seps = ok r := run
    unfold names
    rw [run,bind_ok]
    match r, is with
    | none, is => exact ⟨[],rfl,is.symm⟩
    | some (a,b), ⟨is,less⟩ =>
      obtain ⟨more,run,same⟩ := ih b (by omega)
      exact ⟨a::more,by simp only [run,bind_ok],by rw [List.map_cons,same,is]⟩

/-- LLD's MinGW driver separates names by commas alone, the other drivers also by colons. -/
def separators (lld : Bool) : List Std.U8 := if lld then [44#u8] else [44#u8,58#u8]

/-- Taking the next name until none is left gives every nonempty field, in order, for lists of any length. -/
theorem names_exact (lld : Bool) (list : Str) :
    ∃ seps found, exclusion_separators lld = ok seps ∧ names seps ((bytes list).length + 1) list = ok found ∧
      found.map bytes = fields (separators lld) (bytes list) := by
  have comma : character ',' = [44#u8] := by decide +kernel
  have colon : character ':' = [58#u8] := by decide +kernel
  cases lld with
  | true =>
    obtain ⟨found,run,is⟩ := all_names (Array.to_slice (Array.make 1#usize [','])) (separators true)
      (by simp [separators,comma,Array.to_slice,Array.make]) _ list (Nat.lt_succ_self _)
    exact ⟨_,found,rfl,run,is⟩
  | false =>
    obtain ⟨found,run,is⟩ := all_names (Array.to_slice (Array.make 2#usize [',',':'])) (separators false)
      (by simp [separators,comma,colon,Array.to_slice,Array.make]) _ list (Nat.lt_succ_self _)
    exact ⟨_,found,rfl,run,is⟩

#print axioms names_exact
end PeExclusions
