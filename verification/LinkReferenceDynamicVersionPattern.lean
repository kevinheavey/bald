import CppDemangle
import DynScriptGlob
import LinkReferenceDynamicImports

/-! Linker version maps match ELF name bytes. Use the verified section
glob automaton after parsing the two linkers' distinct class syntax.
One Char represents exactly one byte, including in a UTF-8 spelling. -/
namespace LinkReference.Dynamic
open Relr.Elf Relr.Dynamic.Script

inductive VersionPattern where
  | literal (name : Name)
  | glob (atoms : List Glob.Atom)
  /-- In `extern "C++"`: a pattern for the C++ spelling of a name. -/
  | cppLiteral (name : Name)
  | cppGlob (atoms : List Glob.Atom)
  deriving DecidableEq

namespace VersionPattern

def chars (n : Name) := n.map Char.ofNat

def cpp : VersionPattern → Bool
  | .cppLiteral _ | .cppGlob _ => true
  | _ => false

/-- The C++ spelling of a name. A link with such patterns refuses the names that have none here (`System.spellings`). -/
def spelled (n : Name) : Name := (CppDemangle.spelling n).getD n

/-- Whether a name with this C++ spelling matches. -/
def testWith (n spelled : Name) : VersionPattern → Bool
  | .literal s => s == n
  | .glob atoms => Glob.accept atoms (chars n)
  | .cppLiteral s => s == spelled
  | .cppGlob atoms => Glob.accept atoms (chars spelled)

def test (n : Name) (p : VersionPattern) : Bool := p.testWith n (if p.cpp then spelled n else n)

def Matches (n : Name) : VersionPattern → Prop
  | .literal s => s = n
  | .glob atoms => Glob.Language atoms (chars n)
  | .cppLiteral s => s = spelled n
  | .cppGlob atoms => Glob.Language atoms (chars (spelled n))

theorem test_iff (n : Name) (p : VersionPattern) : test n p ↔ Matches n p := by
  cases p <;> simp [test,testWith,cpp,Matches,Glob.accept_iff]

private def letter (lld : Bool) : List Char → Option (Char × List Char)
  | [] => none
  | '\\'::c::cs => if lld then some ('\\',c::cs) else some (c,cs)
  | '['::'.'::c::'.'::']'::cs =>
    if lld then some ('[','.'::c::'.'::']'::cs) else some (c,cs)
  | c::cs => some (c,cs)

/-- A leading closing bracket belongs to the set. LLVM counts
the negation marker as its first member for this test. GNU ignores
a reversed interval and LLVM diagnoses it. -/
private def intervals (lld : Bool) : Nat → Bool → List Char →
    Option (List (Char × Char) × List Char)
  | 0,_,_ => none
  | _+1,false,']'::cs => some ([],cs)
  | k+1,_,cs => do
    let (low,tail) ← letter lld cs
    let (high,rest) ← match tail with
      | '-'::']'::_ => some (low,tail)
      | '-'::after => letter lld after
      | _ => some (low,tail)
    guard (!lld || low ≤ high)
    let (more,suffix) ← intervals lld k false rest
    return ((low,high)::more,suffix)

def atoms (lld : Bool) : Nat → List Char → Except String (List Glob.Atom)
  | _,[] => pure []
  | 0,_ => throw "version pattern too long"
  | k+1,'*'::cs => do return .star :: (← atoms lld k cs)
  | k+1,'?'::cs => do return .one :: (← atoms lld k cs)
  | k+1,'['::cs => do
    let neg := cs.head? == some '!' || cs.head? == some '^'
    let rest := if neg then cs.tail else cs
    match intervals lld (cs.length+1) (!(lld && neg)) rest with
    | some (ranges,tail) => return .group neg ranges :: (← atoms lld k tail)
    | none =>
      need (!lld) "invalid version pattern class"
      return .literal '[' :: (← atoms lld k cs)
  | _+1,['\\'] => throw "trailing escape in version pattern"
  | k+1,'\\'::c::cs => do return .literal c :: (← atoms lld k cs)
  | k+1,c::cs => do return .literal c :: (← atoms lld k cs)

def parse (lld quoted : Bool) (name : Name) : Except String VersionPattern := do
  need (!name.isEmpty && !name.contains 0) "invalid version pattern"
  let input := chars name
  let wildcard := input.any (fun c => ['*','?','['].contains c)
  if (quoted && !lld) || (!wildcard && (lld || !input.contains '\\')) then
    return .literal name
  return .glob (← atoms lld input.length input)

/-- The same pattern in `extern "C++"`. -/
def foreign : VersionPattern → VersionPattern
  | .literal n => .cppLiteral n
  | .glob atoms => .cppGlob atoms
  | p => p

end VersionPattern
end LinkReference.Dynamic
