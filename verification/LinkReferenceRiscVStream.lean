import LinkReferenceArch

/-! Scan the ordinary 16- and 32-bit instructions of a contribution.
A relocation describes a complete field, which can also be a pair
or an alignment reservation. Never decode its bytes as literals. -/
namespace LinkReference.RiscV.Stream
open Arch LinkObjects Relr.Elf

def fold {α : Type} (p : Part) (rs : List Fixup) (start stop : Nat)
    (init : α) (field : α → Fixup → Option α)
    (instruction : α → Nat → Nat → Option α) : Option α := do
  guard (start ≤ stop && stop ≤ p.size)
  if start == stop then return init
  let mut state := init
  let mut bytes := Array.replicate (stop-start) (0 : UInt8)
  for s in p.block.sites do
    if s.offset ≥ stop then continue
    if s.kind == .literal then
      if s.offset < start then continue
      bytes := bytes.set! (s.offset-start) s.addend.toNat.toUInt8
    else if s.kind == .abs64 then
      -- A scan can begin or end within a packed group of input bytes.
      if s.offset+8 ≤ start then continue
      guard (s.key.isNone && s.offset+8 ≤ p.size && decide (-(2^63) ≤ s.addend ∧ s.addend < 2^63))
      let bits := Literals.unpack s.addend
      for pc in [max s.offset start:min (s.offset+8) stop] do
        bytes := bytes.set! (pc-start) (bits / 256^(pc-s.offset)).toUInt8
    else
      -- An earlier branch extension writes constant words for
      -- the NOPs and guards. Read all four bytes in ELF order.
      if s.offset+4 ≤ start then continue
      guard (s.kind == .abs32 && s.key.isNone && start ≤ s.offset && s.offset+4 ≤ stop &&
        decide (0 ≤ s.addend ∧ s.addend < 2^32))
      for i in [:4] do
        bytes := bytes.set! (s.offset-start+i) (s.addend.toNat / 256^i).toUInt8
  let b := ByteArray.mk bytes
  let rows := rs.filter fun r => r.owner == p.block.id && r.offset ≥ start && r.offset < stop && r.width > 0
  let mut pending := rows.mergeSort (fun a b => a.offset ≤ b.offset)
  let mut off := start
  for _ in [start:stop] do
    if off == stop then break
    if let r :: rest := pending then
      guard (r.offset ≥ off)
      if r.offset == off then
        state ← field state r
        off := off + r.width
        pending := rest
        continue
    guard (off+2 ≤ stop)
    let w := number b (off-start) (min 4 (stop-off))
    guard (w % 32 != 31)
    state ← instruction state off w
    off := off + (if w % 4 == 3 then 4 else 2)
  guard (pending.isEmpty && off == stop)
  return state

def scan (p : Part) (rs : List Fixup) (start stop : Nat)
    (field : Fixup → Bool) (instruction : Nat → Nat → Bool) :=
  (fold p rs start stop () (fun _ r => guard (field r))
    (fun _ off w => guard (instruction off w))).isSome

def all (p : Part) (rs : List Fixup) (start : Nat) :=
  scan p rs start p.size

end LinkReference.RiscV.Stream
