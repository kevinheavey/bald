import SystemLinkCompareDebugHash
import SystemLinkCompareDebugPlace

/-! The notes that a program shows to other tools, above all its build ID.
The loader reads none of this, apart from the GNU properties, which
`SystemLinkCompare` checks. -/
namespace SystemLink.Debug
open LinkObjects Relr.Elf LinkEdit LinkFinish

/-- What `--build-id` asks for. The names of the hashes only select a
length: Bald computes its own content hash for them. -/
inductive Style where
  | content (size : Nat)
  | sha256
  /-- Any 16 bytes. -/
  | uuid
  | bytes (value : ByteArray)

def Style.read (s : String) : Check (Option Style) :=
  if s == "sha256" then .ok (some .sha256) else do
    return (← given (readBuildId s)).map fun
      | .sha1 => .content 20
      | .md5 => .content 16
      | .fast => .content 8
      | .uuid => .uuid
      | .bytes b => .bytes b

def Style.size : Style → Nat
  | .content n => n
  | .sha256 => 32
  | .uuid => 16
  | .bytes b => b.size

/-- The ID that the style asks for, given the file with zeros in its place. -/
def Style.Names (s : Style) (file id : ByteArray) : Prop :=
  match s with
  | .content n => id = (Hash.content file).extract 0 n
  | .sha256 => id = Hash.tree file
  | .uuid => True
  | .bytes b => id = b

instance (s : Style) (file id) : Decidable (s.Names file id) := by unfold Style.Names; split <;> infer_instance

/-! ## Notes -/

structure Note where
  segment : Program
  start : Nat
  kind : Nat
  name : ByteArray
  /-- The position and size of the contents. -/
  body : Nat
  size : Nat

private def padded (b : ByteArray) (p count n : Nat) : Bool :=
  (List.range count).all fun i => b.get! (p+n+i) == 0

/-- The notes of one segment, which they fill completely. -/
def File.walk (f : File) (s : Program) : Nat → Nat → Check (List Note)
  | 0, _ => wrong "notes" "endless segment"
  | fuel+1, p => do
    let b := f.bytes
    let stop := s.offset+s.filesz
    if p == stop then return []
    must (p+12 ≤ stop) "notes" "truncated note"
    let (n,size) := (number b p 4,number b (p+4) 4)
    let body := CoreLink.Layout.alignUp (p+12+n) s.align
    must (body+size ≤ stop) "notes" "truncated note"
    -- Linkers leave out the padding after the last note.
    let next := min stop (CoreLink.Layout.alignUp (body+size) s.align)
    must (padded b (p+12) (body-(p+12)-n) n && padded b body (next-(body+size)) size) "notes" "nonzero padding"
    return ⟨s,p,number b (p+8) 4,b.extract (p+12) (p+12+n),body,size⟩::(← f.walk s fuel next)

/-- The notes that the program headers lead to. -/
def File.notes (f : File) : Check (List Note) := do
  let mut out := []
  for s in f.programs do
    if s.kind != 4 then continue
    must ((s.align == 4 || s.align == 8) && s.flags == 4 && s.filesz == s.memsz && s.filesz > 0 && s.offset % 4 == 0 &&
      f.offset s.vaddr s.filesz 4 == some s.offset) "notes" "invalid note segment"
    let found ← f.walk s (s.filesz+1) s.offset
    must (found.all fun n => out.all (·.start != n.start)) "notes" "two segments share a note"
    out := out ++ found
  for r in f.rows do
    if r.kind == 7 && r.allocated then
      must (out.any fun n => n.start == r.start && n.segment.align == r.align && n.segment.vaddr+(r.start-n.segment.offset) == r.addr &&
        r.start+r.size ≤ n.segment.offset+n.segment.filesz) "notes" s!"{text r.name} is not in a note segment"
  return out

/-- Notes come from the inputs, in their order, apart from the two that linkers
make. Fields with relocations hold the place of their target. -/
def Context.carries (c : Context) (at_ : Std.HashMap Key Nat) : Check Nat := do
  let f := c.file
  let mut taken : Std.HashMap Name Nat := {}
  let mut count := 0
  for (u,i) in c.units.toList.zipIdx do
    for (s,j) in u.object.sections.toList.zipIdx do
      if s.kind != 7 || !s.allocated || s.size == 0 || c.dead.contains (i,j) ||
        [".note.gnu.property",idName].any (s.name == ascii ·) then continue
      let some row ← f.find? (text s.name) | wrong "notes" s!"missing {text s.name} of {u.name}"
      let from_ := CoreLink.Layout.alignUp (taken.getD s.name 0) (max 1 s.align)
      must (row.kind == 7 && row.allocated && row.align % max 1 s.align == 0 && from_+s.size ≤ row.size) "notes" s!"missing {text s.name} of {u.name}"
      let b := f.data row
      let free := fun q => s.relocs.any fun r => r.offset ≤ q && q < r.offset+8
      must ((List.range s.size).all fun q => free q || b.get! (from_+q) == s.data.get! q) "notes" s!"changed {text s.name} of {u.name}"
      for r in s.relocs do
        let place := row.addr+from_+r.offset
        if r.kind == 0 then continue
        -- The loader fills in addresses of a program that can be anywhere.
        if r.kind == 1 && f.kind == 3 then continue
        let base ← match r.kind with
          | 24 => pure (2^64-place)
          | 1 => pure 0
          | n => unsupported s!"relocation {n} in {text s.name}"
        let some t := c.direct at_ i r | unsupported s!"{text s.name} refers to an unknown place"
        must (r.offset+8 ≤ s.size && number b (from_+r.offset) 8 == (t+r.addend+base)%2^64) "notes" s!"{text s.name} of {u.name} leads elsewhere"
      taken := taken.insert s.name (from_+s.size)
      count := count+1
  for r in f.rows do
    if r.kind == 7 && r.allocated && ![".note.gnu.property",idName].any (r.name == ascii ·) then
      must (taken.getD r.name 0 == r.size) "notes" s!"unexpected contents in {text r.name}"
  return count

/-! ## The build ID -/

/-- The value of the ID is at this place in the file. -/
def File.identity (f : File) (request : Option Style) : Check (Option Nat) := do
  let own := (← f.notes).filter fun n => n.kind == 3 && n.name == "GNU\x00".toUTF8
  let row ← f.find? idName
  let some style := request | do
    must (own.isEmpty && row.isNone) "build ID" "none was asked for"
    return none
  let some r := row | wrong "build ID" s!"missing {idName}"
  let [n] := own | wrong "build ID" "expected one note"
  must (r.kind == 7 && r.flags == 2 && r.align == 4 && r.link == 0 && r.info == 0 && r.stride == 0 && r.addr % 4 == 0 &&
    r.start == n.start && (r.size == 16+n.size || r.size == CoreLink.Layout.alignUp (16+n.size) 4)) "build ID" "invalid section"
  must (n.size == style.size) "build ID" "different length"
  return some n.body

/-- `whole` is the file that the linker named, before it moved debug information
to another file. -/
structure Identity (f : File) (whole : ByteArray) where
  style : Style
  at_ : Nat
  value : ByteArray
  here : f.bytes.extract at_ (at_+style.size) = value
  names : style.Names (stamp whole at_ ⟨Array.replicate style.size 0⟩) value

/-- Check the ID. `foreign` stands for a linker with other hashes. -/
def File.identify (f : File) (whole : ByteArray) (request : Option Style) (foreign : Bool) :
    Check (Option (Identity f whole)) := do
  let some p ← f.identity request | return none
  let some style := request | return none
  must (p+style.size ≤ whole.size) "build ID" "outside the file"
  let value := f.bytes.extract p (p+style.size)
  let known := match style with | .content _ | .sha256 => !foreign | _ => true
  if !known then return none
  let names ← mustHold (style.Names (stamp whole p ⟨Array.replicate style.size 0⟩) value) "build ID" "not the one that names this file"
  return some ⟨style,p,value,rfl,names.down⟩

/-- The checked ID is a function of all the other bytes of the file. -/
theorem content_exact {f : File} {whole : ByteArray} (i : Identity f whole) {n : Nat} (style : i.style = .content n) :
    f.bytes.extract i.at_ (i.at_+n) = (Hash.content (stamp whole i.at_ ⟨Array.replicate n 0⟩)).extract 0 n := by
  obtain ⟨_,at_,value,here,names⟩ := i
  subst style
  exact here.trans names

end SystemLink.Debug
