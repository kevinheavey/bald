import LinkReferenceDynamicPlt

/-! Lookup tables for the requested ELF hash style. Derive the tags
and sections from the same policy. Include the null dynamic symbol in
the SysV count. Only the exported suffix is hashed by GNU. -/
namespace LinkReference.Dynamic.HashStyle
open Relr.Dynamic.HashIndex (gnuHash)

private def sysvChunk (count : Nat) : Chunk :=
  let chain := (List.range count).map fun i => if i+1 == count then 0 else i+2
  ⟨".hash",5,2,4,4,".dynsym",0,words 4 ([1,count+1,if count == 0 then 0 else 1,0] ++ chain)⟩

private def gnuChunk (first : Nat) (names : List Name) : Chunk :=
  let hashes := names.map gnuHash
  let bits := hashes.foldl (fun b h => b ||| (1 <<< (h%64)) ||| (1 <<< ((h >>> 6)%64))) 0
  let chains := hashes.indexed.map fun (i,h) =>
    2*(h/2) + if i+1 == hashes.length then 1 else 0
  let bucket := if hashes.isEmpty then 0 else first
  ⟨".gnu.hash",0x6ffffff6,2,8,0,".dynsym",0,
    words 4 [1,first,1,6] ++ [⟨16,8,bits⟩,⟨24,4,bucket⟩] ++
    (words 4 chains).map fun c => {c with pos := c.pos+28}⟩

def tags (style : HashStyle) (m : Map) : List (Nat × Nat) :=
  (if style == .gnu then [] else [(4,addr m ".hash")]) ++
    (if style == .sysv then [] else [(0x6ffffef5,addr m ".gnu.hash")])

def chunks (style : HashStyle) (imports : Nat) (names : List Name) :=
  (if style == .gnu then [] else [sysvChunk (imports+names.length)]) ++
    (if style == .sysv then [] else [gnuChunk (imports+1) names])

def Matches (style : HashStyle) (m : Map) (ts : Relr.Elf.Tags) :=
  ts.lookup 4 = (if style == .gnu then none else some (addr m ".hash")) ∧
  ts.lookup 0x6ffffef5 = (if style == .sysv then none else some (addr m ".gnu.hash"))

instance (style m ts) : Decidable (Matches style m ts) := by
  unfold Matches
  infer_instance

end LinkReference.Dynamic.HashStyle
