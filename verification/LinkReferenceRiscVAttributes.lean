import LinkReferenceArchTypes
import LinkReferenceRiscVExtensions

/-! Read the psABI file attributes of the selected RV64 objects.
A platform can reserve x3 even when the link defines __global_pointer$. -/
namespace LinkReference.RiscV.Attributes
open LinkObjects Relr.Elf Relr.Elf.Objects

structure ABI where
  stack : Nat := 16
  atomics : Nat := 0
  x3 : Nat := 0
  unaligned : Nat := 0
  privilege : Nat × Nat × Nat := (0,0,0)
  isa : List Extensions.Extension := []
  present : Bool := false
  hasStack : Bool := false
  hasUnaligned : Bool := false
  hasAtomics : Bool := false
  hasX3 : Bool := false
  deriving DecidableEq, Repr

private def integer (b : ByteArray) (start stop : Nat) : ResultOf (Nat × Nat) := do
  let mut value := 0
  for i in [:10] do
    need (start+i < stop) "truncated RISC-V attribute"
    let x := bytes b (start+i)
    value := value + x%128 * 128^i
    if x < 128 then
      need (value < 2^64) "oversize RISC-V attribute"
      return (value,start+i+1)
  throw "oversize RISC-V attribute"

private def tags (b : ByteArray) (start stop : Nat) : ResultOf ABI := do
  let mut pos := start
  let mut info : ABI := {present := true}
  let mut seen : List Nat := []
  for _ in [:stop-start] do
    if pos == stop then break
    let (tag,next) ← integer b pos stop
    if tag%128 < 64 then
      need ([4,5,6,8,10,12,14,16].contains tag) "unknown mandatory RISC-V attribute"
      need (!seen.contains tag) "duplicate RISC-V attribute"
      seen := tag :: seen
    if tag%2 == 1 then
      let some last := terminator b next (stop-next) | throw "unterminated RISC-V attribute"
      if tag == 5 then
        let text ← stringAt b next (last+1)
        info := {info with isa := ← Extensions.parse text}
      pos := last+1
    else
      let (value,endPos) ← integer b next stop
      pos := endPos
      match tag with
      | 4 =>
        need (0 < value && value &&& (value-1) == 0) "invalid RISC-V stack alignment"
        info := {info with stack := value, hasStack := true}
      | 6 =>
        need (value ≤ 1) "invalid RISC-V unaligned access attribute"
        info := {info with unaligned := value, hasUnaligned := true}
      | 8 => info := {info with privilege := (value,info.privilege.2)}
      | 10 => info := {info with privilege := (info.privilege.1,value,info.privilege.2.2)}
      | 12 => info := {info with privilege := (info.privilege.1,info.privilege.2.1,value)}
      | 14 =>
        need (value ≤ 3) "unknown RISC-V atomics ABI"
        info := {info with atomics := value, hasAtomics := true}
      | 16 =>
        need (value ≤ 3 || (1024 ≤ value && value ≤ 2047)) "unknown RISC-V x3 usage"
        info := {info with x3 := value, hasX3 := true}
      | _ => pure ()
  need (pos == stop) "invalid RISC-V attribute extent"
  return info

/-- Each length includes its own header. Skip nonstandard vendors by
their declared extent, without interpreting their attribute numbers. -/
def sectionABI (b : ByteArray) (s : Section) : ResultOf ABI := do
  let stop := s.start+s.size
  need (s.flags == 0 && s.size > 0 && stop ≤ b.size && bytes b s.start == 65)
    "invalid RISC-V attribute section"
  let mut pos := s.start+1
  let mut result := none
  for _ in [:s.size] do
    if pos == stop then break
    need (pos+4 ≤ stop) "truncated RISC-V vendor header"
    let last := pos + number b pos 4
    need (pos+5 ≤ last && last ≤ stop) "invalid RISC-V vendor size"
    let vendor ← stringAt b (pos+4) last
    if vendor == LinkReserved.ascii "riscv" then
      need result.isNone "duplicate RISC-V vendor"
      let start := pos+4+vendor.length+1
      let (scope,p) ← integer b start last
      need (scope == 1 && p+4 ≤ last && start + number b p 4 == last)
        "invalid RISC-V file attributes"
      result := some (← tags b (p+4) last)
    pos := last
  let some info := result | throw "missing RISC-V vendor"
  return info

def read (b : ByteArray) : ResultOf ABI := do
  let f ← readInfoFor 8 1 243 b
  match f.sections.toList.filter (·.kind == 0x70000003) with
  | [] => return {}
  | [s] => sectionABI b s
  | _ => throw "duplicate RISC-V attribute sections"

def same (xs : List Nat) := xs.all (fun x => xs.head? == some x)

/-- Unknown x3 usage can merge with gp or a shadow stack. Other uses
must agree exactly. A6C and A7 cannot coexist even with A6S between. -/
def validate (files : List ABI) : ResultOf Unit := do
  need (same (files.map ABI.stack)) "incompatible RISC-V stack alignment"
  need (!(files.any (·.atomics == 1) && files.any (·.atomics == 3)))
    "incompatible RISC-V atomics ABI"
  need (same (files.map ABI.x3) || files.all (·.x3 ≤ 1) ||
    files.all (fun f => f.x3 == 0 || f.x3 == 2)) "incompatible RISC-V x3 usage"

def allowsGP (files : List ABI) := files.all (·.x3 ≤ 1)

end LinkReference.RiscV.Attributes
