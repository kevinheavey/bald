import LinkReferenceArch

/-! Scan the ordinary 16- and 32-bit instructions of a contribution.
A relocation describes a complete field, which can also be a pair
or an alignment reservation. Never decode its bytes as literals. -/
namespace LinkReference.RiscV.Stream
open Arch LinkObjects Relr.Elf

def scan (p : Part) (rs : List Fixup) (start stop : Nat)
    (field : Fixup → Bool) (instruction : Nat → Nat → Bool) : Bool := Id.run do
  if stop > p.size then return false
  if start ≥ stop then return start == stop
  let mut bytes := Array.replicate (stop-start) (0 : UInt8)
  for s in p.block.sites do
    if s.offset < start || s.offset ≥ stop then continue
    if s.kind != .literal then return false
    bytes := bytes.set! (s.offset-start) s.addend.toNat.toUInt8
  let b := ByteArray.mk bytes
  let rows := rs.filter fun r => r.owner == p.block.id && r.offset ≥ start && r.offset < stop && r.width > 0
  let mut pending := rows.mergeSort (fun a b => a.offset ≤ b.offset)
  let mut off := start
  for _ in [start:stop] do
    if off == stop then break
    if let r :: rest := pending then
      if r.offset < off then return false
      if r.offset == off then
        if !field r then return false
        off := off + r.width
        pending := rest
        continue
    if off+2 > stop then return false
    let w := number b (off-start) (min 4 (stop-off))
    if w % 32 == 31 || !instruction off w then return false
    off := off + (if w % 4 == 3 then 4 else 2)
  return pending.isEmpty && off == stop

def all (p : Part) (rs : List Fixup) (start : Nat) :=
  scan p rs start p.size

end LinkReference.RiscV.Stream
