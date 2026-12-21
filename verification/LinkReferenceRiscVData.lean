import LinkReferenceArch

/-! RISC-V composed ELF64 relocations for symbol differences. -/
namespace LinkReference.RiscV
open Arch LinkPlan LinkObjects
open Relr.Elf (need)

def arithmetic (c : Nat) := (33 ≤ c && c ≤ 40) || (52 ≤ c && c ≤ 56)

/-- Only consecutive operations of the same width may compose.
A second initial assignment starts a different relocation. -/
def compose (prev code : Nat) :=
  (arithmetic prev && ((33 ≤ code && code ≤ 40) || code == 52)) ||
  (prev == 60 && code == 61)

def ulebWidth (b : ByteArray) (start room : Nat) : ResultOf Nat := do
  let some i := (List.range (min room 10)).find? (fun n => Relr.Elf.bytes b (start+n) < 128)
    | throw "unterminated RISC-V ULEB128 field"
  return i+1

/-- Preserve the reserved size, including any continuation bytes.
A negative or oversized difference must never silently wrap. -/
def uleb (owner off width : Nat) (x : Int) : ResultOf (List Site) := do
  need (decide (0 ≤ x ∧ x < 2^64 ∧ x < 128^width)) "RISC-V ULEB128 out of range"
  return (List.range width).map fun i =>
    let value := x.toNat / 128^i % 128 + (if i+1 < width then 128 else 0)
    ⟨owner,off+i,.literal,none,value,false⟩

def step (j : Job) (x : Int) (t : Term) (l : Layout := layout j) : Int :=
  let a := t.destination j l
  if t.code == 52 || t.code == 53 then
    let low := if t.code == 52 then x-a else a
    x / 64 * 64 + low % 64
  else if t.code ≥ 54 then a
  else if t.code ≤ 36 then x+a
  else x-a

def data (j : Job) (r : Fixup) (l : Layout := layout j) : ResultOf (List Site) := do
  if r.code == 60 || r.code == 61 then
    let [sub] := r.more | throw "expected SET_ULEB128/SUB_ULEB128 pair"
    need (r.code == 60 && sub.code == 61) "invalid ULEB128 pair"
    return ← uleb r.owner r.offset r.width (r.destination j l - sub.destination j l)
  let value := r.terms.foldl (fun x t => step j x t l) (r.original : Int)
  return (List.range r.width).map fun i =>
    ⟨r.owner,r.offset+i,.literal,none,value / 256^i % 256,false⟩

end LinkReference.RiscV
