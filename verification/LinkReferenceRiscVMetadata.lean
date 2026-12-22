import LinkReferenceRiscVAttributes

/-! The output has one file-scope vendor record. Preserve explicit
zero-valued ABI tags and omit unrecognized optional attributes. -/
namespace LinkReference.RiscV.Attributes
open LinkObjects Relr.Elf Relr.Elf.Objects

/-- A6S is compatible with A6C or A7. Validation excludes an A6C/A7
mixture even if a third input uses the common subset. -/
def atomics (files : List ABI) :=
  if files.any (·.atomics == 1) then 1
  else if files.any (·.atomics == 3) then 3
  else if files.any (·.atomics == 2) then 2
  else 0

private def privilege (files : List ABI) :=
  let values := files.map ABI.privilege
  let known := [(1,13,0),(1,12,0),(1,11,0),(1,10,0),(1,9,1)]
  ((known.find? values.contains).or (values.reverse.find? (· != (0,0,0)))).getD (0,0,0)

def merge (files : List ABI) : ABI where
  stack := (files.head?.map ABI.stack).getD 16
  x3 := (files.map ABI.x3).foldr max 0
  atomics := atomics files
  unaligned := if files.any (·.unaligned == 1) then 1 else 0
  privilege := privilege files
  isa := Extensions.merge (files.flatMap ABI.isa)
  present := files.any ABI.present
  hasStack := files.any ABI.hasStack
  hasUnaligned := files.any ABI.hasUnaligned
  hasAtomics := files.any ABI.hasAtomics
  hasX3 := files.any ABI.hasX3

private def uleb (n : Nat) : List Nat :=
  if h : n < 128 then [n] else (n%128 + 128) :: uleb (n/128)
termination_by n
decreasing_by omega

private def field (present : Bool) (tag value : Nat) : List Nat :=
  if present then tag :: uleb value else []

def payload (info : ABI) :=
  let isa := if info.isa.isEmpty then [] else 5 :: Extensions.render info.isa ++ [0]
  let (a,b,c) := info.privilege
  field info.hasStack 4 info.stack ++ isa ++ field info.hasUnaligned 6 info.unaligned ++
    field (a != 0) 8 a ++ field (b != 0) 10 b ++ field (c != 0) 12 c ++
    field info.hasAtomics 14 info.atomics ++ field info.hasX3 16 info.x3

private def u32 (n : Nat) := (List.range 4).map fun i => n / 256^i % 256

def contents (info : ABI) : List Nat :=
  if !info.present then [] else
    let data := payload info
    [65] ++ u32 (data.length+15) ++ LinkReserved.ascii "riscv" ++ [0,1] ++
      u32 (data.length+5) ++ data

def decode (data : List Nat) : ResultOf ABI :=
  if data.isEmpty then pure {} else
    let b := ByteArray.mk (data.map UInt8.ofNat).toArray
    sectionABI b ⟨0,0x70000003,0,0,data.length,0,0,0⟩

/-- Check both inclusive length fields, the vendor, the scope and all
the rendered values through the same decoder as an input object. -/
def output (files : List ABI) : ResultOf (List Nat) := do
  let info := merge files
  let data := contents info
  need (data.length ≤ 2^32) "merged RISC-V attributes too large"
  let actual ← decode data
  need (decide (actual = info)) "invalid merged RISC-V attributes"
  return data

end LinkReference.RiscV.Attributes
