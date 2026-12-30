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

/-- The C++ spelling of a name. A link with such patterns refuses the names that have none here (`System.spellings`).
A version behind `@` stays as it is. -/
def spelled (n : Name) : Name :=
  let base := n.takeWhile (· != 64)
  (CppDemangle.spelling base).getD base ++ n.drop base.length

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

/-- The set of an LLVM class. A leading closing bracket belongs to it, and
the negation marker counts as its first member for this test. LLVM diagnoses
a reversed interval, and knows no escapes or names in a class. -/
private def intervals : Nat → Bool → List Char → Option (List (Char × Char) × List Char)
  | 0,_,_ => none
  | _+1,false,']'::cs => some ([],cs)
  | _+1,_,[] => none
  | k+1,_,low::tail => do
    let (high,rest) ← match tail with
      | '-'::']'::_ => some (low,tail)
      | '-'::high::rest => some (high,rest)
      | ['-'] => none
      | _ => some (low,tail)
    guard (low ≤ high)
    let (more,suffix) ← intervals k false rest
    return ((low,high)::more,suffix)

/-! GNU ld leaves its patterns to `fnmatch` of glibc, in the C locale. That
reads a class for one character at a time, up to the member that has it, so a
broken class still has the characters of the members before the break. -/

/-- The characters of a named class. -/
def named (name : List Char) : Option (List (Char × Char)) :=
  match String.ofList name with
  | "alnum" => some [('0','9'),('A','Z'),('a','z')]
  | "alpha" => some [('A','Z'),('a','z')]
  | "blank" => some [('\t','\t'),(' ',' ')]
  | "cntrl" => some [('\x00','\x1f'),('\x7f','\x7f')]
  | "digit" => some [('0','9')]
  | "graph" => some [('!','~')]
  | "lower" => some [('a','z')]
  | "print" => some [(' ','~')]
  | "punct" => some [('!','/'),(':','@'),('[','`'),('{','~')]
  | "space" => some [('\t','\r'),(' ',' ')]
  | "upper" => some [('A','Z')]
  | "xdigit" => some [('0','9'),('A','F'),('a','f')]
  | _ => none

/-- One end of a range. -/
def byte : List Char → Option (Char × List Char)
  | '['::'.'::c::'.'::']'::cs => some (c,cs)
  | '['::'.'::_ => none
  | ['\\'] | [] => none
  | '\\'::c::cs => some (c,cs)
  | c::cs => some (c,cs)

/-- The text after a collating symbol of any name. -/
def collated : List Char → Option (List Char)
  | '['::'.'::cs => go cs
  | _ => none
where go : List Char → Option (List Char)
  | '.'::']'::cs => some cs
  | _::cs => go cs
  | [] => none

/-- What a class says next. -/
inductive Member where
  | range (low high : Char) (rest : List Char)
  /-- The text ends before the end of a range. -/
  | cut (low : Char)
  /-- An unknown name, and the text after it if there is any. -/
  | unknown (rest : Option (List Char))
  /-- The characters of a named class. -/
  | several (set : List (Char × Char)) (rest : List Char)
  deriving DecidableEq

def member (cs : List Char) : Member :=
  let name := (cs.drop 2).takeWhile fun c => 'a' ≤ c && c ≤ 'y'
  let after := cs.drop (2+name.length)
  if cs.take 2 == ['[',':'] && after.take 2 == [':',']'] then
    match named name with
    | some set => .several set (after.drop 2)
    | none => .unknown (some (after.drop 2))
  else match cs with
  | '['::'='::c::'='::']'::rest => .range c c rest
  | _ => match byte cs with
    | none => .unknown (collated cs)
    | some (low,tail) => match tail with
      | '-'::']'::_ => .range low low tail
      | ['-'] => .cut low
      | '-'::more => match byte more with
        | some (high,rest) => .range low high rest
        | none => .unknown (collated more)
      | _ => .range low low tail

def holds (set : List (Char × Char)) (c : Char) : Bool := set.any fun (low,high) => low ≤ c && c ≤ high

/-- No character matches this. -/
def never : Glob.Atom := .group false []

/-- The atom of a class after its first bracket, and the text after it. A
class that nothing closes has no text after it: there its bracket stands for
itself (`none`) or nothing matches. Members after an unknown one don't count. -/
def group (neg : Bool) : Nat → Bool → List (Char × Char) → Bool → List Char → Option (Glob.Atom × List Char)
  | 0,_,_,_,_ => none
  | _+1,_,set,known,[] => if known || holds set '[' then none else some (never,[])
  | k+1,first,set,known,c::cs =>
    if c = ']' && !first then
      some (if known then .group neg set else if neg then never else .group false set,cs)
    else match member (c::cs) with
    | .range low high rest => group neg k false (if known then set ++ [(low,high)] else set) known rest
    | .several more rest => group neg k false (if known then set ++ more else set) known rest
    | .unknown (some rest) => group neg k false set false rest
    | .unknown none => some (never,[])
    | .cut low => if holds set '[' || known && low = '[' then none else some (never,[])

def atoms (lld : Bool) : Nat → List Char → Except String (List Glob.Atom)
  | _,[] => pure []
  | 0,_ => throw "version pattern too long"
  | k+1,'*'::cs => do return .star :: (← atoms lld k cs)
  | k+1,'?'::cs => do return .one :: (← atoms lld k cs)
  | k+1,'['::cs => do
    let neg := cs.head? == some '!' || cs.head? == some '^'
    let rest := if neg then cs.tail else cs
    if lld then
      let some (ranges,tail) := intervals (cs.length+1) (!neg) rest | throw "invalid version pattern class"
      return .group neg ranges :: (← atoms lld k tail)
    match group neg (cs.length+1) true [] true rest with
    | some (atom,tail) => return atom :: (← atoms lld k tail)
    | none => return .literal '[' :: (← atoms lld k cs)
  | _+1,['\\'] => do
    need (!lld) "trailing escape in version pattern"
    return [never]
  | k+1,'\\'::c::cs => do return .literal c :: (← atoms lld k cs)
  | k+1,c::cs => do return .literal c :: (← atoms lld k cs)

/-- The name that GNU ld reads in a pattern whose wildcards are all escaped. It finds this name before any wildcard. -/
def unescape : List Char → Option (List Char)
  | [] => some []
  | ['\\'] => some ['\\']
  | '\\'::c::cs => (c :: ·) <$> unescape cs
  | c::cs => if ['*','?','['].contains c then none else (c :: ·) <$> unescape cs

def parse (lld quoted : Bool) (name : Name) : Except String VersionPattern := do
  need (!name.isEmpty && !name.contains 0) "invalid version pattern"
  let input := chars name
  if (quoted && !lld) || !input.any (fun c => ['*','?','[','\\'].contains c) then return .literal name
  if lld then
    if !input.any (fun c => ['*','?','['].contains c) then return .literal name
  else if let some plain := unescape input then return .literal (plain.map Char.toNat)
  return .glob (← atoms lld input.length input)

/-- The same pattern in `extern "C++"`. -/
def foreign : VersionPattern → VersionPattern
  | .literal n => .cppLiteral n
  | .glob atoms => .cppGlob atoms
  | p => p

end VersionPattern
end LinkReference.Dynamic
