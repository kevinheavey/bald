import DriverDriveRefusalRun

/-! Tests of the *formatted* alternate Display string at locate, not
assertions that the linker must emit a particular diagnostic or that
a surrounding error chain cannot add a suffix. -/
namespace LinkReference.Equivalence.DriverDriveRefusal
open Control_DriveRefusal

private theorem suffixMiss (text : String) (c : Char) (ne : c ≠ 'n') :
    symbol (text.push c) = none := by
  have last : ending.toList.reverse = 'n' :: "` in a script expressio".toList.reverse := by
    decide +kernel
  have miss : ending.toList.isSuffixOf (text.push c).toList = false := by
    simp [List.isSuffixOf,last,List.isPrefixOf,Ne.symm ne]
  unfold symbol
  rw [miss]
  cases quoted (text.push c) before <;> rfl

/-- bald-undefined-references::gnu_reference, ordinal < 5, error
bucket, no appended discarded-definition note. Includes any function
or location prefix produced by gnu_located. -/
theorem gnuUndefined (place name : String) :
    symbol (place ++ ": undefined reference to `" ++ name ++ "'") = none := by
  exact suffixMiss _ '\'' (by decide)

/-- bald-resolve-walk::region::{report,add_places} using lld_definition
and the non-archive tail of lld_place for the second section symbol.
The prefix can contain a prior place, source lines and arbitrary names. -/
theorem duplicate (prior file place : String) :
    symbol (prior ++ file ++ ":(" ++ place ++ ")") = none := by
  exact suffixMiss _ ')' (by decide)

#print axioms gnuUndefined
#print axioms duplicate
end LinkReference.Equivalence.DriverDriveRefusal
