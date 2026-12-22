import RelrElf

/-! Decode explicitly versioned RV64I architecture strings. Multi-letter
names can contain digits and the letter p. Split their version from the
right so that, for example, zve32x and zic64b keep their entire names. -/
namespace LinkReference.RiscV.Extensions
open Relr.Elf

structure Extension where
  name : String
  major : Nat
  minor : Nat
  deriving DecidableEq, Repr

def key (e : Extension) := e.major * 2^64 + e.minor

private def version (name a b : List Char) : Except String Extension := do
  let some major := (String.ofList a).toNat? | throw "invalid RISC-V major version"
  let some minor := (String.ofList b).toNat? | throw "invalid RISC-V minor version"
  need (major < 2^64 && minor < 2^64) "oversize RISC-V ISA version"
  return ⟨String.ofList name,major,minor⟩

private def single (part : List Char) : Except String (List Extension) := do
  let mut rest := part
  let mut result := []
  for _ in [:part.length] do
    let c::cs := rest | break
    need (c.isLower && !['z','s','x'].contains c) "invalid RISC-V extension name"
    let a := cs.takeWhile Char.isDigit
    let 'p'::ds := cs.drop a.length | throw "expected explicit RISC-V ISA version"
    let b := ds.takeWhile Char.isDigit
    result := (← version [c] a b) :: result
    rest := ds.drop b.length
  return result.reverse

private def multi (part : List Char) : Except String Extension := do
  let text := part.reverse
  let b := text.takeWhile Char.isDigit
  let 'p'::cs := text.drop b.length | throw "expected explicit RISC-V ISA version"
  let a := cs.takeWhile Char.isDigit
  let name := (cs.drop a.length).reverse
  need (1 < name.length && name.all (fun c => c.isLower || c.isDigit)) "invalid RISC-V extension name"
  version name a.reverse b.reverse

def parse (bytes : List Nat) : Except String (List Extension) := do
  let 114::118::54::52::rest := bytes | throw "expected RV64 ISA attribute"
  need (rest.all (· < 128)) "non-ASCII RISC-V ISA"
  let parts := (String.ofList (rest.map Char.ofNat)).splitOn "_"
  let mut result : List Extension := []
  for part in parts do
    let xs := part.toList
    let c::_ := xs | throw "empty RISC-V extension"
    let items ← if ['z','s','x'].contains c then pure [← multi xs] else single xs
    for e in items do
      need (!result.any (·.name == e.name)) "duplicate RISC-V ISA extension"
      need (e.name != "e" && (!result.isEmpty || e.name == "i")) "expected RV64I base"
      result := e :: result
  return result.reverse

private def rank (c : Char) : Nat :=
  let order := "iemafdqlcbkjtpvnh".toList
  if order.contains c then order.idxOf c else order.length + c.toNat

private def group (name : String) : Nat :=
  match name.toList with
  | [c] => rank c
  | 'z'::c::_ => 256 + rank c
  | 's'::_ => 512
  | _ => 1024

def ordered (x y : String) : Bool :=
  group x < group y || (group x == group y && decide (x ≤ y))

/-- The maximum comes from an actual input, including its complete
major/minor pair. Do not combine a newer major with an older minor. -/
def latest (name : String) (xs : List Extension) :=
  xs.foldr (fun e selected =>
    if e.name == name && key selected ≤ key e then e else selected) ⟨name,0,0⟩

def merge (xs : List Extension) :=
  ((xs.map Extension.name).eraseDups.mergeSort ordered).map fun name => latest name xs

def render (xs : List Extension) : List Nat :=
  let words := xs.map fun e => s!"{e.name}{e.major}p{e.minor}"
  ("rv64" ++ String.intercalate "_" words).toList.map Char.toNat

end LinkReference.RiscV.Extensions
