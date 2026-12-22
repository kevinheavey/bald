import LinkIndex
import DynScriptPatterns

/-! File patterns refer to the linker's physical input slots. The identity
of a member is independent of both its symbols and its object bytes. -/
namespace Relr.Dynamic.Script

structure Origin where
  path : String
  member : Option String := none
  deriving Repr

/-- Reserve a blank slot for generated linker data. -/
abbrev Origins := Array (Option Origin)

inductive FilePattern where
  | file (name : Pattern)
  | archive (path name : Pattern)
  deriving Repr

def filePattern (s : String) : Option FilePattern := do
  match (unquote s).splitOn ":" with
  | [name] => return .file (← pattern name)
  | [path,name] =>
    return .archive (← pattern (if path == "" then "*" else path))
      (← pattern (if name == "" then "*" else name))
  | _ => none

def FilePattern.matchesOrigin (x : Origin) : FilePattern → Bool
  | .file (.exact n) => x.path == n || x.member == some n
  | .file p => p.test (x.member.getD x.path)
  | .archive path name => path.test x.path && x.member.any name.test

/-- The synthetic COMMON slot carries its symbol key in the file
coordinate. Only its originating input can satisfy a file rule. -/
def commonIndex : Nat := LinkIndex.inputCommon

structure FileFilter where
  file : FilePattern
  exclude : List FilePattern := []
  owners : List (Nat × Nat) := []
  /-- An inner EXCLUDE_FILE affects just the next section pattern. -/
  localExclusions : List (Nat × List FilePattern) := []
  deriving Repr

def FileFilter.matchesSection (f : FileFilter) (o : Origin) (name : String)
    (p : Nat × Pattern) :=
  p.2.test name && !((f.localExclusions.lookup p.1).getD []).any (FilePattern.matchesOrigin o)

def FileFilter.test (f : FileFilter) (files : Origins) (i : Nat) (name : String)
    (ps : List Pattern) : Bool :=
  (files[i]?.join).any fun o =>
    f.file.matchesOrigin o && !(f.exclude.any (FilePattern.matchesOrigin o)) &&
      ps.indexed.any (f.matchesSection o name)

/-- A file-qualified match has a real origin, passes the outer guard
and has at least one eligible section pattern with its own exclusions. -/
theorem FileFilter.test_iff (f : FileFilter) (files : Origins) (i : Nat) (name : String)
    (ps : List Pattern) :
    f.test files i name ps ↔ ∃ o, files[i]? = some (some o) ∧ f.file.matchesOrigin o ∧
      (∀ p ∈ f.exclude, p.matchesOrigin o = false) ∧
      ∃ pair ∈ ps.indexed, pair.2.test name ∧
        ∀ p ∈ (f.localExclusions.lookup pair.1).getD [], p.matchesOrigin o = false := by
  cases h : files[i]? with
  | none => simp [test,h]
  | some item =>
    cases item <;> simp [test,h,matchesSection,← Bool.not_eq_true,and_assoc]

inductive Scope where
  | files (filter : FileFilter) (paths : Origins)
  | residual (slots : List (Nat × Nat))
  deriving Repr

end Relr.Dynamic.Script
