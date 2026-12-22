import LinkReferenceArchTypes

/-! Carry ordinary input bytes in eight-byte fields. This keeps large
sections affordable even when both short-branch ranges are exhausted.
An instruction with a relocated halfword can still require individual
bytes in its other half, as in PowerPC64 TOC setup. -/
namespace LinkReference.Arch.Literals
open LinkObjects LinkPlan Relr.Elf Relr.Elf.Objects

def gap (rs : List Fixup) (i : Nat) :=
  !rs.any (fun r => decide (r.offset ≤ i ∧ i < r.offset + r.width))

/-- A script BYTE, SHORT, LONG or QUAD is its own input section.
Keep inputs of at most eight bytes in the byte form checked by ScriptData. -/
def whole (size : Nat) (rs : List Fixup) (off : Nat) :=
  decide (8 < size ∧ off+8 ≤ size) && rs.all (fun r =>
    decide (off+8 ≤ r.offset ∨ r.offset + max 4 r.width ≤ off))

def unpack (x : Int) := (x % LinkLayout.modulus).toNat

-- The common ELF writer requires signed RELA addends even for
-- a constant field whose eight input bytes are all set.
def word64 (b : ByteArray) (sec : Section) (id off : Nat) : Site :=
  ⟨id,off,.abs64,none,LinkLayout.signed64 (number b (sec.start+off) 8),false⟩

def group (b : ByteArray) (sec : Section) (id : Nat) (rs : List Fixup) (n : Nat) :=
  let off := 8*n
  if whole sec.size rs off then [word64 b sec id off]
  else
    let offsets := (List.range 8).map (off+·)
    (offsets.filter fun i => decide (i < sec.size) && gap rs i).map (literal b sec id)

def collect (b : ByteArray) (sec : Section) (id : Nat) (rs : List Fixup) :=
  (List.range ((sec.size+7)/8)).flatMap (group b sec id rs)

end LinkReference.Arch.Literals
