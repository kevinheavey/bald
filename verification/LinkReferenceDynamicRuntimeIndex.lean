import LinkReferenceDynamicRuntimeMapping
import RelrObjects
import LinkUnwind

/-! Read the GNU unwind search table through its program header.
Recover the FDE pointer and PC range independently and require the
two PC fields to agree. No section or symbol header is needed. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf Relr.Mapping
open Relr.Dynamic.Mixed (Image)
open LinkObjects.Unwind (Row Before)

structure Directory where
  address : Nat
  frame : Nat
  rows : List Row

def signedAddress (b : ByteArray) (p base : Nat) : Except String Nat := do
  let v := (base : Int) + LinkLayout.Form.signed.extend (number b p 4)
  need (0 ≤ v && v < 2^64) "invalid runtime displacement"
  return v.toNat

def readonly (o : Image) (p n : Nat) : Except String Nat := do
  let some q := mapRange o.dir.ss o.src.bytes.size p n | throw "unmapped runtime table"
  need (Relr.Dynamic.Runtime.permission o p n 2 && !Relr.Dynamic.Runtime.permission o p n 1 &&
    q+n ≤ o.src.bytes.size) "unprotected runtime table"
  return q

def directory (o : Image) : Except String Directory := do
  let b := o.src.bytes
  let [(i,h)] := o.dir.ss.indexed.filter (·.2.kind == 0x6474e550)
    | throw "missing or repeated GNU unwind header"
  let p ← readonly o h.vaddr h.filesz
  need (number b (number b 32 8+56*i+4) 4 == 4 &&
    h.offset == p && h.filesz ≥ 12 && h.memsz == h.filesz &&
    number b p 4 == 0x3b031b01) "unsupported runtime unwind header"
  let count := number b (p+8) 4
  need (h.filesz == 12+8*count) "wrong runtime frame count"
  let frame ← signedAddress b (p+4) (h.vaddr+4)
  let rows ← (List.range count).mapM fun i => do
    let key ← signedAddress b (p+12+8*i) h.vaddr
    let fde ← signedAddress b (p+16+8*i) h.vaddr
    let q ← readonly o fde 16
    let n := number b q 4
    let back := number b (q+4) 4
    let start ← signedAddress b (q+8) (fde+8)
    let size := number b (q+12) 4
    need (n ≥ 16 && n%4 == 0 && back > 0 && frame+back ≤ fde+4 && start == key &&
      0 < size && size < 2^31 && Relr.Dynamic.Runtime.permission o start size 0 &&
      (mapRange o.dir.ss b.size start size).isSome) "invalid runtime frame range"
    let _ ← readonly o fde (n+4)
    return Row.mk ⟨start,size⟩ fde
  need (decide (rows.Pairwise Before)) "unsorted or overlapping runtime frames"
  return ⟨h.vaddr,frame,rows⟩

/-- Read either a static or a dynamic definition. Stripped images can
supply public symbols through the hash-checked dynamic table. -/
def symbols (o : Image) : List Objects.Symbol :=
  let dynamic := o.raw.indexed.map fun (i,s) =>
    Objects.Symbol.mk s.name s.shndx s.info s.visibility s.value (o.size i)
  match Objects.readInfoAs 8 3 o.src.bytes with
  | .ok f => f.symbols.toList ++ dynamic
  | .error _ => dynamic

def frameAddresses (o : Image) (size : Nat) :=
  (directory o).toOption.toList.flatMap fun h =>
    (h.rows.filter (·.span.size == size)).map (·.span.start)

end LinkReference.Dynamic.RuntimeCompare
