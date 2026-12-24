import ArgsState

/-! LLVM's `/stack` and `/heap`: only the last operand of each is checked. -/
open Aeneas Aeneas.Std Result
namespace bald_args_state
open pe_sizes
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

abbrev Sizes := core.result.Result (Std.U64 × Option Std.U64) anyhow.Error

def set (s : SizeErrors × bald_args_pe.PeArgs) (r : SizeField × Sizes) : Result (SizeErrors × bald_args_pe.PeArgs) :=
  s.1.set_llvm s.2 r.1 r.2

/-- The last operand of a field, if it was invalid. -/
def bad (requests : List (SizeField × Sizes)) (heap : Bool) : Option anyhow.Error :=
  match (requests.filter fun r => (r.1 matches .Heap) == heap).getLast? with
  | some (_,.Err e) => some e
  | _ => none

/-- The error of the last `/stack` comes before that of the last `/heap`, and earlier ones are forgotten. -/
theorem winners (requests : List (SizeField × Sizes)) (pe : bald_args_pe.PeArgs) :
    ∃ s, requests.foldlM set ((⟨none,none⟩ : SizeErrors),pe) = ok s ∧
      SizeErrors.finish s.1 = ok (match (bad requests false).or (bad requests true) with
        | some e => .Err e | none => .Ok (),⟨none,none⟩) := by
  suffices ∃ pe', requests.foldlM set ((⟨none,none⟩ : SizeErrors),pe) = ok (⟨bad requests false,bad requests true⟩,pe') by
    obtain ⟨pe',run⟩ := this
    refine ⟨_,run,?_⟩
    cases bad requests false <;> cases bad requests true <;>
      simp [SizeErrors.finish,core.option.Option.take,core.option.Option.or]
  induction requests using List.reverseRecOn with
  | nil => exact ⟨pe,rfl⟩
  | append_singleton requests r ih =>
    obtain ⟨pe',run⟩ := ih
    obtain ⟨f,v⟩ := r
    rw [List.foldlM_append,run]
    cases f <;> rcases v with ⟨size,commit⟩ | e <;> simp [set,SizeErrors.set_llvm,bad,List.filter_append,lift]

/-- A valid operand sets both of its field's values, committing one page unless it says otherwise. Everything else
stays, and an invalid one changes no value. -/
theorem values (s : SizeErrors) (pe : bald_args_pe.PeArgs) (f : SizeField) (r : Sizes) :
    ∃ s', set (s,pe) (f,r) = ok (s',match r with
      | .Err _ => pe
      | .Ok (reserve,commit) => match f with
        | .Stack => { pe with header := { pe.header with stack_reserve := reserve, stack_commit := commit.getD 4096#u64 } }
        | .Heap => { pe with header := { pe.header with heap_reserve := reserve, heap_commit := commit.getD 4096#u64 } }) := by
  cases f <;> rcases r with ⟨v,_ | c⟩ | e <;> simp [set,SizeErrors.set_llvm,lift,core.option.Option.unwrap_or]

#print axioms winners
#print axioms values
end bald_args_state
