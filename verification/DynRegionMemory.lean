import DynRegionOverlay
import DynScriptParse

/-! Shared MEMORY declarations and cursor state for explicit program
headers, the script image checker and the reference linker. -/
namespace Relr.Dynamic.Region
open Script (Words)

structure Memory where
  name : String
  attrs : String
  bank : Bank
  cur : Nat
  deriving Repr, DecidableEq

def attributes : Words → Option (String × Words)
  | "("::ts => do
    let xs := ts.takeWhile (· != ")")
    let ")"::rest := ts.drop xs.length | none
    let s := String.join xs
    guard ((accepts ⟨false,true,false,true⟩ false s).isSome)
    return (s,rest)
  | ts => some ("",ts)

def declarationsWith (number : String → Option Nat) : Nat → Words → Option (List Memory × Words)
  | _,"}"::ts => some ([],ts)
  | k+1,";"::ts => declarationsWith number k ts
  | k+1,name::ts => do
    guard (!name.isEmpty && name.toList.all Script.ident)
    let (attrs,":"::org::"="::a::","::len::"="::b::rest) ← attributes ts | none
    guard (["origin","org","o"].contains org.toLower && ["length","len","l"].contains len.toLower)
    let start ← number a
    let size ← number b
    let (ms,rest) ← declarationsWith number k rest
    guard (!(ms.any (·.name == name)))
    return (⟨name,attrs,⟨start,size⟩,start⟩::ms,rest)
  | _,_ => none

def suffixBank (ts : Words) : Option String × Words :=
  match ts with
  | ">"::n::rest => (some n,rest)
  | _ => (none,ts)

def choose (ms : List Memory) (name : Option String) (x : Attr) (lld : Bool) :=
  ms.find? fun m => match name with
    | some n => m.name == n
    | none => accepts x lld m.attrs == some true

def assign (ms : List Memory) (name : String) (cur : Nat) :=
  ms.map fun m => if m.name == name then {m with cur := cur} else m

theorem chosen {ms name x lld m} (h : choose ms name x lld = some m) :
    m ∈ ms ∧ match name with
      | some n => m.name = n
      | none => accepts x lld m.attrs = some true ∧
          ∃ before after, ms = before ++ m :: after ∧
            ∀ other ∈ before, accepts x lld other.attrs ≠ some true := by
  have mem := List.mem_of_find?_eq_some h
  cases name with
  | some n => exact ⟨mem,by simpa [choose] using List.find?_some h⟩
  | none => exact ⟨mem,by simpa [choose] using List.find?_eq_some_iff_append.mp h⟩

end Relr.Dynamic.Region
