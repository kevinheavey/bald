import LinkEdit

/-! Replace the non-loaded part of a linked image. Everything the kernel or
the dynamic loader can map lies before `cut`. The rebuilt file keeps those
bytes, except for the header fields that locate the section directory, and
appends the new sections and their headers. -/
namespace LinkFinish
open LinkObjects Relr.Elf LinkEdit

structure Row where
  name : Name
  kind : Nat
  flags : Nat
  addr : Nat
  start : Nat
  size : Nat
  link : Nat
  info : Nat
  align : Nat
  stride : Nat
  deriving Inhabited

def Row.allocated (r : Row) := r.flags &&& 2 != 0
def Row.tls (r : Row) := r.flags &&& 0x400 != 0

structure Program where
  kind : Nat
  flags : Nat
  offset : Nat
  vaddr : Nat
  filesz : Nat
  memsz : Nat
  align : Nat

def readProgram (b : ByteArray) (i : Nat) : Program :=
  let p := number b 32 8 + 56*i
  let u := number b
  ⟨u p 4,u (p+4) 4,u (p+8) 8,u (p+16) 8,u (p+32) 8,u (p+40) 8,u (p+48) 8⟩

def programs (b : ByteArray) : List Program :=
  (List.range (number b 56 2)).map (readProgram b)

structure Image where
  file : ByteArray
  rows : Array Row
  /-- End of the headers, the segments and the sections of the layout. -/
  cut : Nat

/-- Sections of the layout. A script can leave the processor's attributes
outside every segment, and this stage never adds a section of such a kind. -/
def Row.laid (r : Row) := r.allocated || (0x70000000 ≤ r.kind && r.kind < 0x80000000)

def fileEnd (r : Row) := if r.kind == 8 then 0 else r.start+r.size

def Image.read (b : ByteArray) : ResultOf Image := do
  let u := number b
  need (b.size ≥ 64 && u 0 4 == 0x464c457f && u 4 1 == 2 && u 5 1 == 1 && u 54 2 == 56 && u 58 2 == 64)
    "expected a linked little-endian ELF64 image"
  let sh := u 40 8
  let count := Objects.sectionCount b
  need (count > 0 && sh ≥ 64 && sh+64*count ≤ b.size) "invalid output section directory"
  let names := sh+64*Objects.sectionNames b
  let (ns,ne) := (u (names+24) 8,u (names+24) 8+u (names+32) 8)
  let mut rows := #[]
  for i in [:count] do
    let p := sh+64*i
    let name ← if i == 0 then pure .empty else cstring b (ns+u p 4) ne
    rows := rows.push ⟨name,u (p+4) 4,u (p+8) 8,u (p+16) 8,u (p+24) 8,u (p+32) 8,u (p+40) 4,u (p+44) 4,
      u (p+48) 8,u (p+56) 8⟩
  let ends := (programs b).map (fun h => h.offset+h.filesz) ++
    (rows.toList.filter (·.laid)).map fileEnd
  let cut := ends.foldl max (max 64 (u 32 8 + 56*u 56 2))
  need (cut ≤ b.size) "invalid output segment extent"
  return ⟨b,rows,cut⟩

/-- A new section past the loaded part. -/
structure Extra where
  name : Name
  kind : Nat := 1
  flags : Nat := 0
  align : Nat := 1
  stride : Nat := 0
  link : Nat := 0
  info : Nat := 0
  data : ByteArray

/-! ## The loaded part is preserved -/

def word8 (v : Nat) : ByteArray :=
  ⟨#[v.toUInt8,(v/256).toUInt8,(v/65536).toUInt8,(v/2^24).toUInt8,(v/2^32).toUInt8,(v/2^40).toUInt8,
    (v/2^48).toUInt8,(v/2^56).toUInt8]⟩
def word2 (v : Nat) : ByteArray := ⟨#[v.toUInt8,(v/256).toUInt8]⟩

/-- Only e_shoff, e_shnum and e_shstrndx change before the cut. -/
def join (b : ByteArray) (cut shoff count names : Nat) (tail : ByteArray) : ByteArray :=
  b.extract 0 40 ++ (word8 shoff ++ (b.extract 48 60 ++ (word2 count ++ (word2 names ++ (b.extract 64 cut ++ tail)))))

def directoryField (i : Nat) := (40 ≤ i ∧ i < 48) ∨ (60 ≤ i ∧ i < 64)

theorem join_bytes {b tail : ByteArray} {cut shoff count names i : Nat}
    (lo : 64 ≤ cut) (hi : cut ≤ b.size) (here : i < cut) (other : ¬ directoryField i) :
    (join b cut shoff count names tail).data[i]? = b.data[i]? := by
  have size : b.size = b.data.size := rfl
  unfold directoryField at other
  simp only [join,word8,word2,ByteArray.data_append,ByteArray.data_extract,Array.getElem?_append,
    Array.size_extract,Array.getElem?_extract,List.size_toArray,List.length_cons,List.length_nil]
  rw [size] at hi
  repeat' split
  all_goals first | omega | (congr 1; omega)

/-! ## Rebuilding -/

/-- The tables of a linked image which this stage writes again. -/
def Image.tables (x : Image) : List Nat :=
  let own := Objects.sectionNames x.file
  own :: (x.rows.toList.zipIdx.filter fun (r,_) => r.kind == 2 || r.kind == 18).flatMap fun (r,i) =>
    if r.kind == 2 then [i,r.link] else [i]

/-- Rows that stay, with unchanged indices. The producers place all of
them before the tables, so symbols can keep their section numbers. -/
def Image.kept (x : Image) : ResultOf (Array Row) := do
  let ts := x.tables
  let n := x.rows.size-ts.eraseDups.length
  need (ts.all (n ≤ ·)) "output table precedes an ordinary section"
  return x.rows.extract 0 n

def layoutExtra (es : List Extra) (base : Nat) (strings : Strings) : List Header × ByteArray × Strings :=
  let step := fun (hs,(b : ByteArray),strings) (e : Extra) =>
    -- The tail starts at the cut. Align its absolute file position.
    let zeros := (max 1 e.align-(base+b.size)%max 1 e.align)%max 1 e.align
    let b := b ++ ⟨Array.replicate zeros 0⟩
    let (strings,name) := strings.add e.name
    (⟨name,e.kind,e.flags,0,base+b.size,e.data.size,e.link,e.info,e.align,e.stride⟩::hs,b ++ e.data,strings)
  let (hs,b,strings) := es.foldl step ([],ByteArray.empty,strings)
  (hs.reverse,b,strings)

structure Tail where
  shoff : Nat
  count : Nat
  names : Nat
  data : ByteArray

/-- Extra `i` has section index `kept.size+i`, followed by the section
name table. Offsets are absolute, since the tail starts at the cut. -/
def Image.tail (x : Image) (extras : List Extra) : ResultOf Tail := do
  let kept ← x.kept
  need (kept.toList.all fun r => r.kind == 0 || r.kind == 8 || r.start+r.size ≤ x.cut)
    "unloaded section past the loaded image"
  let (headers,known) := kept.toList.foldl (init := ([],({} : Strings))) fun (hs,t) r =>
    let (t,name) := t.add r.name
    (Header.mk name r.kind r.flags r.addr r.start r.size r.link r.info r.align r.stride::hs,t)
  let (hs,body,known) := layoutExtra extras x.cut known
  let (known,own) := known.add (ascii ".shstrtab")
  let start := x.cut+body.size
  let body := body ++ known.data
  let body := body ++ ⟨Array.replicate ((8-(x.cut+body.size)%8)%8) 0⟩
  let shoff := x.cut+body.size
  let names := kept.size+extras.length
  let count := names+1
  need (count < 2^32 && shoff+64*count < 2^63) "output file too large"
  let first : Header :=
    ⟨0,0,0,0,0,if count ≥ 0xff00 then count else 0,if names ≥ 0xff00 then names else 0,0,0,0⟩
  let rows := first::(headers.reverse.drop 1 ++ hs ++ [⟨own,3,0,0,start,known.data.size,0,0,1,0⟩])
  return ⟨shoff,if count ≥ 0xff00 then 0 else count,if names ≥ 0xff00 then 0xffff else names,
    rows.foldl (fun b h => h.write b) body⟩

def Image.rebuild (x : Image) (extras : List Extra) : ResultOf ByteArray := do
  need (decide (64 ≤ x.cut ∧ x.cut ≤ x.file.size)) "invalid output cut"
  let t ← x.tail extras
  return join x.file x.cut t.shoff t.count t.names t.data

/-- The kernel and the dynamic loader read nothing but these bytes. -/
def SameLoaded (old new : ByteArray) (cut : Nat) :=
  ∀ i < cut, ¬ directoryField i → new.data[i]? = old.data[i]?

theorem rebuild_loaded {x : Image} {es : List Extra} {b : ByteArray}
    (ok : x.rebuild es = .ok b) : SameLoaded x.file b x.cut := by
  unfold Image.rebuild at ok
  obtain ⟨_,cut,rest⟩ := bind_read ok
  obtain ⟨t,_,done⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst b
  have bounds := of_decide_eq_true (checked cut)
  exact fun i here other => join_bytes bounds.1 bounds.2 here other

/-! ## Reading a rebuilt image back

`--check` and the comparison modes validate the image which the linker laid
out. Undo this stage on a candidate, keeping every loaded byte as found. -/

def restore (original candidate : ByteArray) (cut : Nat) : ByteArray :=
  join candidate cut (number original 40 8) (number original 60 2) (number original 62 2)
    (original.extract cut original.size)

/-- Undoing keeps the candidate's loaded bytes, so a check of the restored
image is a check of what would be loaded. -/
theorem restore_loaded {original candidate : ByteArray} {cut : Nat}
    (lo : 64 ≤ cut) (hi : cut ≤ candidate.size) :
    SameLoaded candidate (restore original candidate cut) cut :=
  fun _ here other => join_bytes lo hi here other

end LinkFinish
