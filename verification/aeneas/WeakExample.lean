import WeakChoice

/-! Three weak definitions, the first with value zero and the second under a strong name, for which the assumptions of `WeakChoice.elected` hold. -/
open Aeneas Aeneas.Std Result bald_pe_incr_weak_frontier
namespace WeakExample
open WeakChoice

def weak (owner value : Std.U32) : source.Candidate where
  owner := owner
  symbol := 5#u32
  target := 6#u32
  fallback := 7#u128
  «public» := true
  source := .Absolute value

def zeroRow : Row := (3#u128,weak 1#u32 0#u32)
def other : Row := (4#u128,weak 2#u32 9#u32)
def rows : Slice Row := .from [other,zeroRow,(5#u128,weak 3#u32 8#u32)] (by scalar_tac)

def second : core.ops.function.FnOnce Unit Unit (Option (Option Row)) := ⟨fun _ _ => ok (some (some other))⟩
def fetch : core.ops.function.FnOnce Unit Std.U128 (Option (Option source.Candidate)) := ⟨fun _ k => ok (some (lookup rows.val k))⟩
def strength : core.ops.function.FnMut Unit Std.U128 (Option Bool) :=
  { FnOnceInst := ⟨fun _ _ => ok (some false)⟩, call_mut := fun _ _ => ok (some false,()) }

/-- **All rows and the indexes elect the same**: the first definition that is not zero. -/
theorem winner : initial_choice_with_policy strength rows .PreferNonzero () = ok (some (some other)) := by
  have all : index .PreferNonzero rows.val = [other,zeroRow,(5#u128,weak 3#u32 8#u32)] := rfl
  have some_ : nonzero (index .PreferNonzero rows.val) = [other,(5#u128,weak 3#u32 8#u32)] := rfl
  refine (WeakChoice.elected second fetch strength .PreferNonzero rows (by decide) (some zeroRow) (some other) () () ()
    ⟨by rw [all]; simp,by rw [all]; simp [zeroRow,other]⟩ ⟨by rw [some_]; simp,by rw [some_]; simp [other]⟩ rfl (fun _ => rfl)).symm.trans ?_
  simp only [Policy.choose,key_run,bind_ok,prefers,uncurry,zero_run]
  have held : lookup rows.val 4#u128 = some (weak 2#u32 9#u32) := rfl
  have zero1 : zero (weak 1#u32 0#u32) = true := rfl
  have zero2 : zero (weak 2#u32 9#u32) = false := rfl
  simp [zeroRow,other,second,fetch,strength,key,held,zero1,zero2,core.option.Try.branch,match_]

#print axioms winner
end WeakExample
