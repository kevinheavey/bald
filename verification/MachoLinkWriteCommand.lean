import MachoLinkTables

/-! The bytes of load commands that name a file or a segment. -/
namespace MachoLink
open CoreLink

namespace Write
open Tables (record nameBytes)

/-- A name in a field of 16 bytes. -/
def fixedName (s : String) : Result (List UInt8) := do
  let b ← nameBytes s
  require (b.length ≤ 16) s!"the name {s} is longer than 16 bytes"
  return b ++ List.replicate (16-b.length) 0

/-- A command from its number and the rest, which includes padding. -/
def command (code : Nat) (rest : List UInt8) : Result (List UInt8) := do
  return (← record [(4,code),(4,8+rest.length)]) ++ rest

/-- A command that ends in a name, after `fields`. -/
def namedCommand (code : Nat) (fields : List (Nat × Nat)) (name : String) : Result (List UInt8) := do
  let fixed ← record fields
  let at_ := 12+fixed.length
  let name ← nameBytes name
  let size := (at_+name.length+1+7)/8*8
  command code ((← record [(4,at_)]) ++ fixed ++ name ++ List.replicate (size-at_-name.length) 0)

/-- The numbers of a segment command. -/
structure SegmentRecord where
  name : String
  address : Nat
  size : Nat
  offset : Nat
  /-- The bytes that the file has for it. -/
  stored : Nat
  maximum : Nat
  protection : Nat
  flags : Nat

/-- The numbers of a section's record behind the command. -/
structure SectionRecord where
  name : String
  segment : String
  address : Nat
  size : Nat
  offset : Nat
  align : Nat
  flags : Nat
  reserved1 : Nat
  reserved2 : Nat

/-- LC_SEGMENT_64 with its sections. -/
def segmentRecords (s : SegmentRecord) (sections : List SectionRecord) : Result (List UInt8) := do
  let head ← record [(8,s.address),(8,s.size),(8,s.offset),(8,s.stored),(4,s.maximum),(4,s.protection),(4,sections.length),(4,s.flags)]
  let rows ← sections.mapM fun t => do
    return (← fixedName t.name) ++ (← fixedName t.segment) ++ (← record [(8,t.address),(8,t.size),(4,t.offset),(4,t.align),
      (4,0),(4,0),(4,t.flags),(4,t.reserved1),(4,t.reserved2),(4,0)])
  command 0x19 ((← fixedName s.name) ++ head ++ rows.flatten)

end Write
end MachoLink
