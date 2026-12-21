import KindFlags
import CliText

/-! The three possible entry requests have distinct ownership and
selection rules. Check the actual bytes after borrowing back a copy. -/
open Aeneas Aeneas.Std Result kind kind.policy_input link
namespace Wasm.Kind.Link

abbrev Name := Aeneas.Std.alloc.borrow.Cow Str String

def names : Option Str → Bool
  | none => false
  | some s => !(CliText.bytes s).isEmpty

theorem named (o : LinkOptions) : o.names_entry = ok (names o.entry) := by
  cases h : o.entry <;>
    simp [LinkOptions.names_entry,h,names,core.option.Option.is_some_and,
      LinkOptions.names_entry.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool.call_once,
      core.str.Str.is_empty,CliText.bytes]

def gc (o : LinkOptions) (q : Requests) := o.gc.getD (!q.relocatable)

theorem collects (o : LinkOptions) (q : Requests) : o.collects q = ok (gc o q) := by
  cases h : o.gc <;> simp [LinkOptions.collects,h,gc,core.option.Option.unwrap_or]

theorem defaultName (k : OutputKind) :
    k.default_entry = ok (entry (flags (.Ok k))) := by
  cases k <;> rfl

def valid (e : Option Str) := ∀ s, e = some s → s.utf8.IsValidUTF8

inductive Chosen (d : Option Str) : Option Str → Option Name → Prop
  | default : Chosen d none (d.map .Borrowed)
  | disabled (s : Str) (h : CliText.bytes s = []) : Chosen d (some s) none
  | explicit (s : Str) (t : String) (ne : CliText.bytes s ≠ [])
      (view : Aeneas.Std.alloc.string.String.Insts.CoreBorrowBorrowStr.borrow t = ok s) :
      Chosen d (some s) (some (.Owned t))

def select (e d : Option Str) : Result (Option Name) :=
  match e with
  | none => ok (d.map .Borrowed)
  | some s =>
    if (CliText.bytes s).isEmpty then ok none
    else do
      let t ← Str.Insts.AllocBorrowToOwnedString.to_owned s
      ok (some (.Owned t))

theorem spelling (e d : Option Str) (text : valid e) :
    ∃ choice, select e d = ok choice ∧ Chosen d e choice := by
  cases e with
  | none => exact ⟨_,rfl,.default⟩
  | some s =>
    by_cases h : CliText.bytes s = []
    · exact ⟨_,by simp [select,h],.disabled s h⟩
    obtain ⟨t,copy,view⟩ := Str.owned_borrow s (text s rfl)
    exact ⟨_,by simp [select,h,copy],.explicit s t h view⟩

#print axioms named
#print axioms collects
#print axioms defaultName
#print axioms spelling

end Wasm.Kind.Link
