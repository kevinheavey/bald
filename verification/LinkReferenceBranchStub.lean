import LinkReferenceArch

/-! Fixed-width tail stubs. The original instruction writes the link
register, if any. Every body ends in a non-linking indirect jump.
These private codes cannot come from an input relocation table. -/
namespace LinkReference.Arch.BranchStub
open LinkObjects LinkPlan Relr.Elf

def body := 65536
def save := 65537
def localCode := 131072

def powerWords (x : Nat) :=
  [0x3d800000 + x/2^48%65536, 0x618c0000 + x/2^32%65536,
   0x798c07c6, 0x658c0000 + x/65536%65536, 0x618c0000 + x%65536,
   0x7d8903a6, 0x4e800420]

def powerTarget (a b c d : Nat) :=
  a%65536 * 2^48 + b%65536 * 2^32 + c%65536 * 65536 + d%65536

/-- LU12I.W, ORI, LU32I.D, LU52I.D, JIRL zero,t8,0. -/
def loongWords (x : Nat) :=
  [0x14000014 + x/4096%1048576*32, 0x03800294 + x%4096*1024,
   0x16000014 + x/2^32%1048576*32, 0x03000294 + x/2^52%4096*1024, 0x4c000280]

def loongTarget (a b c d : Nat) :=
  d/1024%4096 * 2^52 + c/32%1048576 * 2^32 + a/32%1048576 * 4096 + b/1024%4096

def emit (r : Fixup) (dest : Int) (power : Bool) : ResultOf (List Site) := do
  need (dest%4 == 0 && decide (0 ≤ dest ∧ dest < 2^64)) "invalid long branch destination"
  let words := if power then powerWords dest.toNat else loongWords dest.toNat
  let words := if r.code == save then 0xf8410018 :: words else words
  need (r.width == 4*words.length) "invalid branch stub size"
  return words.indexed.map fun (i,w) => word r.owner (r.offset+4*i) w

end LinkReference.Arch.BranchStub
