import SystemLinkMeaning

/-! The short description of a correct program follows from the detailed one under some conditions about unwind records, which
[its document](../clanker-docs/short-program.md) lists. Compilers and linkers always meet them, and these functions check that. -/
namespace SystemLink.Meaning.Case
open Std
open Relr
variable (c : Case)

/-- A record names its code by a relocation with the size that its header says. The code is not in a mergeable section. -/
def described (a : Atom) (r : Frames.Record) : Bool := match r.cie with
  | none => true
  | some start => (do
    let encoding ← (Frames.encoding a.data.data start).toOption
    let s ← r.subject.toOption
    let rule ← X86.rule s.code
    return Frames.pointerSize .x86 encoding == some rule.width && 8+2*rule.width ≤ r.size && match c.place (c.link.key a.file s.symbol) with
      | .inside f n _ => !mergeable c.link.source.files[f]!.sections[n]!
      | _ => true).getD false

/-- In the inputs, a section with unwind records is an ordinary one. It only has addresses and distances, one behind the other. -/
def tidy : Bool := c.program.atoms.all fun a => !Frames.named a.data || match Frames.records a.data with
  | .error _ => false
  | .ok rs => a.data.flags &&& 0x15 == 0 && a.data.kind != 8 && a.data.relocs.all (fun r => [1,2,10,24].contains r.code && 0 ≤ r.addend) &&
    ((List.range (a.data.relocs.size-1)).all fun i => a.data.relocs[i]!.offset < a.data.relocs[i+1]!.offset) && rs.all (c.described a)

/-- The record at `at_` is whole and has a header that is written as usual: the code is a distance of 4 or 8 bytes, and the
last byte of the header's data says so. Nothing changes them at startup. -/
def usual (at_ : Nat) : Bool := (do
  let back ← c.number (at_+4) 4
  guard (back != 0 && back ≤ at_+4)
  let first := at_+4-back
  let size := 4+(← c.number first 4)
  let h ← c.near first size
  let byte := fun d => Elf.number c.bytes (h+d) 1
  let letters ← (List.range 8).find? fun i => byte (9+i) == 0
  let data := 13+letters+byte (13+letters)
  let n ← if byte data == 0x1b then some 4 else if byte data == 0x1c then some 8 else none
  let p ← c.near at_ (8+2*n)
  return 14+letters+byte (13+letters) ≤ size && (Frames.encoding c.bytes h).toOption == some (byte data) && c.file.still first size &&
    c.file.still at_ (8+2*n) && back ≤ p+4 && h == p+4-back).getD false

/-- The places of the records from `p` to the end of the list. -/
def chain (stop : Nat) : (fuel p : Nat) → List Nat
  | 0, _ => []
  | fuel+1, p => if stop ≤ p then [] else p :: chain stop fuel (p+4+Elf.number c.bytes p 4)

/-- The addresses at which the startup code of a static program finds unwind records. -/
def lists : List Nat := if !c.options.static then [] else c.present.filterMap fun (i,start) => if Frames.named (c.data i) then some start else none

/-- Nothing changes the records that a program registers, and all of them are usual. -/
def listCalm (start : Nat) : Bool := (do
  let room ← c.view.segments.findSome? fun (s : Mapping.Segment) =>
    if s.kind == 1 && s.vaddr ≤ start && start < s.vaddr+s.filesz then some (s.vaddr+s.filesz-start) else none
  let p ← c.near start room
  let stop ← Unwind.walk .x86 c.bytes room p
  guard (stop ≤ p+room)
  return c.file.still start (stop+4-p) && (c.chain stop room p).all fun u => Elf.number c.bytes (u+4) 4 == 0 || c.usual (start+(u-p))).getD false

/-- The same for the records in the table for a search, and for the table. -/
def tableCalm : Bool := match c.view.unwind c.bytes with
  | none => true
  | some (_,rows) => c.view.segments.all (fun s => s.kind != 0x6474e550 || c.file.still s.vaddr s.filesz) &&
    rows.all fun (_,at_) => c.usual at_

/-- The records of the inputs that an unwinder finds with these rows, and their headers, with their addresses. -/
def shown (rows : Array Unwind.Row) : List ((Nat × Nat) × Nat) := (List.range c.program.atoms.size).flatMap fun i =>
  let a := c.program.atoms[i]!
  if !Frames.named a.data then [] else ((Frames.records a.data).toOption.getD #[]).toList.flatMap fun r => (do
    let start ← r.cie
    let subject ← r.subject.toOption
    let .inside f n off := c.place (c.link.key a.file subject.symbol) | none
    let base ← c.home (f,n) off
    let code := ((base : Int)+subject.addend).toNat
    let size ← (Frames.extent a.data.data (← (Frames.encoding a.data.data start).toOption) (r.start+8)).toOption
    let hit := Unwind.lookup rows code
    guard (size != 0 && rows.size != 0 && hit.1 == code)
    let back ← c.number (hit.2+4) 4
    return [((i,r.start),hit.2),((i,start),hit.2+4-back)] : Option (List ((Nat × Nat) × Nat))).getD []

/-- No unwind record of the inputs is in the file twice. -/
def once : Bool :=
  let all := (match c.view.unwind c.bytes with | some (_,rows) => c.shown rows | none => []) ++
    c.lists.flatMap fun start => ((c.listing start).map c.shown).getD []
  (all.foldl (init := some ({} : HashMap (Nat × Nat) Nat)) fun seen (k,a) => do
    let seen ← seen
    match seen[k]? with
    | some b => if a == b then some seen else none
    | none => some (seen.insert k a)).isSome

/-- The first part of a name, as the short description uses it. -/
def stem (name : String) : List Nat := ((letters name).drop 1).takeWhile (· != 46)

/-- If a linker joins a constant with sections that the program writes, then the name of one of these starts alike. -/
def stems : Bool :=
  let all := c.link.source.files.toList.flatMap fun f => (f.sections.toList.filter fun s => s.alloc && s.writes).map (·.name)
  let names : HashSet String := HashSet.ofList (all.map outputName)
  let stems : HashSet (List Nat) := HashSet.ofList (all.map stem)
  (List.range c.program.atoms.size).all fun i => let d := c.data i; d.writes || !names.contains (outputName d.name) || stems.contains (stem d.name)

/-- The conditions that the file or its inputs break. -/
def unusual : List String :=
  [("tidy",c.tidy),("list",c.lists.all c.listCalm),("table",c.tableCalm),("once",c.once),("joined",c.stems)].filterMap fun (n,ok) => if ok then none else some n

end SystemLink.Meaning.Case
