import MachoLinkReadObject
import MachoLinkResolve

/-! What the linker adds for Objective-C and Swift. Clang can call a method
through `_objc_msgSend$SELECTOR`, which the linker defines, and each object
describes its compiler in `__objc_imageinfo`, where the runtime expects one record
for the image. Both become an object like any other, so that later stages
need no case for them. -/
namespace MachoLink
open CoreLink

/-- The record of 8 bytes that says how a file was compiled. -/
def isInfo (s : Section) : Bool := s.name == "__objc_imageinfo"

namespace Objc

/-- The method that a call through a stub sends. -/
def selector? (name : String) : Option String := (name.dropPrefix? "_objc_msgSend$").map (·.toString)

def dispatcher : String := "_objc_msgSend"

/-- The compilers and flags of all files together. Bits 4 to 6 say what holds for the
whole image: signed class data, a simulator, and class properties in categories. The next
byte is the version of Swift's ABI, which has to be the same in all files with Swift. The upper
half is the version of the language, where the oldest counts. -/
def combine (flags : List Nat) : Result Nat := do
  let abi := (flags.map (·/2^8%2^8)).filter (· != 0)
  let first := abi.headD 0
  require (abi.all (· == first)) s!"files use different versions of Swift's ABI: {", ".intercalate (abi.eraseDups.map toString)}"
  let languages := (flags.map (·/2^16%2^16)).filter (· != 0)
  let every := if flags.isEmpty then 0 else flags.foldl (· &&& ·) 0x70
  return every+2^8*first+2^16*(languages.min?.getD 0)

/-- The flags of a file. -/
def flags (f : ObjectFile) : Result (List Nat) := label f.path do
  (f.sections.toList.filter fun s => isInfo s && s.size != 0).mapM fun s => do
    require (s.size == 8 && s.data.size == 8) s!"{s.segment},{s.name} has {s.size} bytes, not 8"
    require ((← field s.data 0 4) == 0) s!"{s.segment},{s.name} has an unknown version"
    field s.data 4 4

/-- What the files of a link need. -/
structure Needs where
  /-- In the order in which files name them. -/
  selectors : List String := []
  /-- For the image, if its record is needed at all. -/
  info : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

/-- A file that defines a stub itself keeps it. The runtime only looks for
selectors in an image with a record. -/
def needs (files : List ObjectFile) : Result Needs := do
  let every ← files.mapM flags
  let symbols := files.flatMap (·.symbols.toList)
  let defined := Std.HashSet.ofList <| (symbols.filter (·.claim.isSome)).map (·.name)
  let selectors := (symbols.filterMap fun s =>
    if s.location matches .undefined && !defined.contains s.name then selector? s.name else none)
  let selectors := (selectors.foldl (fun (seen,out) s => if seen.contains s then (seen,out) else (seen.insert s,s :: out))
    (({} : Std.HashSet String),([] : List String))).2.reverse
  let all := every.flatten
  if all.isEmpty && selectors.isEmpty then return {}
  return ⟨selectors,some (← combine all)⟩

/-- On arm64 `adrp x1, reference; ldr x1, [x1, reference]`, then a jump to the dispatcher: through its
cell, or as a plain branch for a small stub. x86-64 has only one size:
`movq reference(%rip), %rsi; jmpq *cell(%rip)`. -/
def code (arch : Arch) (small : Bool) : ByteArray :=
  if arch == .x64 then ⟨#[0x48,0x8b,0x35,0,0,0,0,0xff,0x25,0,0,0,0,0xcc,0xcc,0xcc]⟩
  else join <| (if small then [0x90000001,0xf9400021,0x14000000]
    else [0x90000001,0xf9400021,0x90000010,0xf9400210,0xd61f0200,0xd4200020,0xd4200020,0xd4200020]).map (le 4)

/-- Three symbols for each selector: its name, the reference to it, and the stub. -/
def nameOf (i : Nat) : Nat := 3*i
def referenceOf (i : Nat) : Nat := 3*i+1
def stubOf (i : Nat) : Nat := 3*i+2

def object (arch : Arch) (small : Bool) (n : Needs) : Result ObjectFile := do
  require (arch != .arm64e || n.selectors.isEmpty) "selector stubs for this architecture are unsupported"
  let count := n.selectors.length
  let names := n.selectors.map fun s => (plain s).push 0
  let strings := join names
  let starts := (names.foldl (fun (at_,out) b => (at_+b.size,at_ :: out)) (0,[])).2.reverse
  let references := (strings.size+7)/8*8
  let body := code arch small
  let size := body.size
  let align := if arch == .x64 then 16 else if small then 4 else 32
  let stubs := (references+8*count+align-1)/align*align
  let info := stubs+size*count
  -- SIGNED and GOT on x86-64. PAGE21 and PAGEOFF12, then BRANCH26 or the two that load from a cell on arm64.
  let fixups := fun i =>
    let at_ := size*i
    let here := fun (offset code_ : Nat) (pcrel : Bool) (target : Nat) => (⟨at_+offset,⟨code_,4,pcrel,none⟩,.symbol target,0⟩ : Fixup)
    if arch == .x64 then [here 3 1 true (referenceOf i),here 9 4 true (3*count)] else
    [here 0 3 true (referenceOf i),here 4 4 false (referenceOf i)] ++
      if small then [here 8 2 true (3*count)] else [here 8 5 true (3*count),here 12 6 false (3*count)]
  let section_ := fun segment name flags align address (data : ByteArray) fixups =>
    ({ segment, name, flags, align, address, size := data.size, data, fixups, reserved1 := 0, reserved2 := 0 } : Section)
  -- S_ATTR_NO_DEAD_STRIP.
  let record := section_ "__DATA" "__objc_imageinfo" 0x10000000 4 info (le 4 0 ++ le 4 (n.info.getD 0)) #[]
  let sections := if count == 0 then #[record] else #[
    section_ "__TEXT" "__objc_methname" 2 1 0 strings #[],
    section_ "__DATA" "__objc_selrefs" 5 8 references (join (List.replicate count (le 8 0)))
      ((Array.range count).map fun i => ⟨8*i,⟨0,8,false,none⟩,.symbol (nameOf i),0⟩),
    section_ "__TEXT" "__objc_stubs" 0x80000400 align stubs (join (List.replicate count body))
      ((List.range count).flatMap fixups).toArray,
    record]
  let own := fun name index value => ({ name, location := .inside index, value, external := false, hidden := false, desc := 0 } : Symbol)
  let symbols := ((n.selectors.zip starts).zipIdx.flatMap fun ((s,start),i) =>
    [own "l_selector" 0 start,own "l_reference" 1 (references+8*i),
      { own s!"_objc_msgSend${s}" 2 (stubs+size*i) with external := true, hidden := true }])
  let called := if count == 0 then [] else
    [({ name := dispatcher, location := .undefined, value := 0, external := true, hidden := false, desc := 0 } : Symbol)]
  let f : ObjectFile := {
    path := "selector stubs", arch, platforms := [], sections, symbols := (symbols ++ called).toArray
    atoms := true, options := [], dataInCode := #[] }
  if f.WellFormed then return f else throw "inconsistent selector stubs"

/-- Whether -ObjC loads a member of an archive because of its class. Swift's
classes have such symbols too. -/
def hasClass (f : ObjectFile) : Bool :=
  f.symbols.any fun s => s.name.startsWith "_OBJC_CLASS_$_" && s.claim.isSome

/-- Whether -ObjC loads a member of an archive. No name would ask for a category. -/
def forced (f : ObjectFile) : Bool :=
  hasClass f || f.sections.any fun s =>
    s.name == "__objc_catlist" || s.name == "__objc_classlist" || s.segment == "__TEXT" && s.name.startsWith "__swift"

end Objc
end MachoLink
