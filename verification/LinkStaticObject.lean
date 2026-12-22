import LinkStaticEdit

/-! Encode a generated x86-64 ET_REL in memory. It enters the link as a
regular file, so its relocations, symbols and placement have the same
contracts as those of a compiler's output. -/
namespace LinkReference.StaticObject
open LinkObjects Relr.Elf Relr.Elf.Objects
open StaticEdit (push pad)

structure Reloc where
  offset : Nat
  code : Nat
  symbol : Nat
  addend : Int

/-- Section n of the payload has index n+1 and so does its symbol. -/
structure Payload where
  name : String
  flags : Nat
  alignment : Nat
  data : List Nat
  relocs : List Reloc := []

private structure Header where
  name : List Nat
  kind : Nat
  flags : Nat
  start : Nat
  size : Nat
  link : Nat := 0
  info : Nat := 0
  alignment : Nat := 1
  stride : Nat := 0

/-- `globals` follow the null row and one row for each payload section. -/
def encode (props : LinkProperty.Rows) (xs : List Payload) (globals : List Symbol) : ResultOf ByteArray := do
  let note := LinkProperty.encode props
  let relocated := (xs.zipIdx 1).filter fun (x,_) => !x.relocs.isEmpty
  let table := 1 + xs.length + relocated.length + (!note.isEmpty).toNat
  need (table + 2 < 0xff00) "too many generated sections"
  let mut out := push ByteArray.empty 64 0
  let mut hs : List Header := [⟨[],0,0,0,0,0,0,0,0⟩]
  for x in xs do
    out := pad out
    hs := hs ++ [⟨LinkReserved.ascii x.name,1,x.flags,out.size,x.data.length,0,0,x.alignment,0⟩]
    for v in x.data do out := out.push v.toUInt8
  for (x,i) in relocated do
    out := pad out
    hs := hs ++ [⟨LinkReserved.ascii (".rela" ++ x.name),4,0x40,out.size,24*x.relocs.length,table,i,8,24⟩]
    for r in x.relocs do
      out := push (push (push (push out 8 r.offset) 4 r.code) 4 r.symbol) 8 (r.addend % 2^64).toNat
  if !note.isEmpty then
    out := pad out
    hs := hs ++ [⟨LinkProperty.name,7,2,out.size,note.length,0,0,8,0⟩]
    for v in note do out := out.push v.toUInt8
  let mut names := push ByteArray.empty 1 0
  let locals : List Symbol := ⟨[],0,0,0,0,0⟩ :: (List.range xs.length).map fun i => ⟨[],i+1,3,0,0,0⟩
  out := pad out
  hs := hs ++ [⟨LinkReserved.ascii ".symtab",2,0,out.size,24*(locals.length+globals.length),table+1,locals.length,8,24⟩]
  for s in locals ++ globals do
    if s.name.isEmpty then out := push out 4 0 else
      out := push out 4 names.size
      for x in s.name do names := names.push x.toUInt8
      names := names.push 0
    out := push (push (push (push (push out 1 s.info) 1 s.other) 2 s.sect) 8 s.value) 8 s.size
  let mut offsets : List Nat := []
  for n in hs.map Header.name ++ [LinkReserved.ascii ".strtab"] do
    if n.isEmpty then offsets := offsets ++ [0] else
      offsets := offsets ++ [names.size]
      for x in n do names := names.push x.toUInt8
      names := names.push 0
  hs := hs ++ [⟨LinkReserved.ascii ".strtab",3,0,out.size,names.size,0,0,1,0⟩]
  out := pad (out ++ names)
  let shoff := out.size
  for (h,n) in hs.zip offsets do
    out := push (push (push out 4 n) 4 h.kind) 8 h.flags
    out := push (push (push out 8 0) 8 h.start) 8 h.size
    out := push (push (push (push out 4 h.link) 4 h.info) 8 h.alignment) 8 h.stride
  let hdr := [(0,8,0x00010102464c457f),(16,2,1),(18,2,62),(20,4,1),(40,8,shoff),(52,2,64),
    (58,2,64),(60,2,hs.length),(62,2,hs.length-1)]
  out := hdr.foldl (fun b (p,n,v) => StaticBytes.put b p n v) out
  let f ← readInfoAs 8 1 out
  need (f.symbols.size == locals.length + globals.length) "invalid generated object"
  return out

end LinkReference.StaticObject
