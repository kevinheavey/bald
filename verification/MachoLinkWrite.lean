import MachoLinkThunks
import MachoLinkTablesChain
import MachoLinkTablesExport
import MachoLinkTablesSign
import MachoLinkTablesUnwind
import MachoLinkRuntimeSha
import CoreLinkPatch

/-! Encode the output. The audit reads the result again, so nothing here
has to be trusted. -/
namespace MachoLink
open CoreLink
open Std

namespace Write
open Tables (record nameBytes uleb)

/-! ### Load commands -/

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

def segmentCommand (s : Segment) (sections : List OutputSection) : Result (List UInt8) := do
  let r := s.region
  let protection := (if r.read then 1 else 0)+(if r.write then 2 else 0)+if r.execute then 4 else 0
  let head ← record [(8,r.address),(8,r.size),(8,r.offset),(8,r.stored),(4,s.maximum),(4,protection),(4,sections.length),(4,s.flags)]
  let rows ← sections.mapM fun t => do
    return (← fixedName t.name) ++ (← fixedName t.segment) ++ (← record [(8,t.address),(8,t.size),(4,t.offset),(4,t.align.log2),
      (4,0),(4,0),(4,t.flags),(4,t.reserved1),(4,t.reserved2),(4,0)])
  command 0x19 ((← fixedName r.name) ++ head ++ rows.flatten)

/-- LC_LOAD_DYLIB and its variants. The first number is a time stamp that nothing reads. -/
def libraryCommand (code stamp : Nat) (d : Dependency) : Result (List UInt8) :=
  namedCommand code [(4,stamp),(4,d.current),(4,d.compatibility)] d.installName

def loadingCode : Loading → Nat
  | .regular => 0xc
  | .weak => 0x80000018
  | .reexport => 0x8000001f
  | .lazy => 0x20
  | .upward => 0x80000023

/-- LC_BUILD_VERSION, or the command that older systems know. -/
def versionCommand (p : Platform) : Result (List UInt8) :=
  let old := [(1,0xa0e00,0x24),(2,0xc0000,0x25),(3,0xc0000,0x2f),(4,0x50000,0x30)]
  match old.find? (·.1 == p.id) with
  | some (_,first,code) =>
    if p.minimum < first then do command code (← record [(4,p.minimum),(4,p.sdk)])
    else modern
  | none => modern
where modern := do command 0x32 (← record [(4,p.id),(4,p.minimum),(4,p.sdk),(4,0)])

/-- Where the tables in `__LINKEDIT` are: offset and size. -/
structure Tables_ where
  chains : Nat × Nat := (0,0)
  rebase : Nat × Nat := (0,0)
  bind : Nat × Nat := (0,0)
  weak : Nat × Nat := (0,0)
  exports : Nat × Nat := (0,0)
  starts : Nat × Nat := (0,0)
  data : Nat × Nat := (0,0)
  symbols : Nat × Nat := (0,0)
  indirect : Nat × Nat := (0,0)
  names : Nat × Nat := (0,0)
  signature : Nat × Nat := (0,0)
  deriving Repr, Inhabited

def install (x : Output) : Option Dependency :=
  let o := x.job.options
  if o.kind == .library then some ⟨named (o.install.getD o.output),.regular,o.current,o.compatibility⟩ else none

def linkedit (code : Nat) (t : Nat × Nat) : Result (List UInt8) := do command code (← record [(4,t.1),(4,t.2)])

/-- Every load command. The numbers do not change the sizes. -/
def commands (x : Output) (segments : List Segment) (t : Tables_) (uuid : List UInt8) (counts : Nat × Nat × Nat)
    (entry : Option Entry) : Result (List (List UInt8)) := do
  let sections := x.layout.sections.toList
  let segments ← segments.mapM fun s => segmentCommand s (sections.filter (·.segment == s.region.name))
  let own ← (install x).toList.mapM (libraryCommand 0xd 1)
  let fixups ← if x.plan.chained then
      pure [← linkedit 0x80000034 t.chains,← linkedit 0x80000033 t.exports]
    else
      pure [← command 0x80000022 (← record ([t.rebase,t.bind,t.weak,(0,0),t.exports].flatMap fun (a,n) => [(4,a),(4,n)]))]
  let (locals,externals,imports) := counts
  let symtab ← command 0x2 (← record [(4,t.symbols.1),(4,t.symbols.2/16),(4,t.names.1),(4,t.names.2)])
  let groups := [0,locals,locals,externals,locals+externals,imports,0,0,0,0,0,0,t.indirect.1,t.indirect.2/4,0,0,0,0]
  let dysymtab ← command 0xb (← record (groups.map (4,·)))
  let program := x.job.options.kind == .program
  let loader ← if program then pure [← namedCommand 0xe [] "/usr/lib/dyld"] else pure []
  let main ← match entry with
    | some (.main a stack) => pure [← command 0x80000028 (← record [(8,a-x.layout.base),(8,stack)])]
    | _ => pure []
  let libraries ← x.plan.dependencies.toList.mapM fun d => libraryCommand (loadingCode d.loading) 2 d
  let runpaths ← x.job.options.runpaths.mapM (namedCommand 0x8000001c [] <| named ·)
  return segments ++ own ++ fixups ++ [symtab,dysymtab] ++ loader ++ [← command 0x1b uuid,← versionCommand x.job.platform,
      ← command 0x2a (← record [(8,0)])] ++ main ++ libraries ++ runpaths ++
    [← linkedit 0x26 t.starts,← linkedit 0x29 t.data] ++ (← (if x.job.signed then [t.signature] else []).mapM (linkedit 0x1d))

/-- MH_* flags. -/
def flags (x : Output) (externals : List OutputSymbol) (pointers : List Pointer) : Nat :=
  let o := x.job.options
  let bit := fun (test : Bool) (value : Nat) => if test then value else 0
  bit (!o.lookup && o.dynamic.isEmpty) 1+4+0x80+
    bit (externals.any (·.desc &&& 0x80 != 0) || x.reexports.any (·.weak) || !x.replacing.isEmpty) 0x8000+
    bit (pointers.any fun p => p.word matches .bind .weak ..) 0x10000+
    bit (o.kind == .library && x.plan.dependencies.all (·.loading != .reexport)) 0x100000+
    bit (o.kind == .program) 0x200000+bit o.strippable 0x400000+
    bit (x.layout.sections.any (·.flags%256 == 0x13)) 0x800000

/-- CPU_TYPE_* and CPU_SUBTYPE_*. Intel programs for macOS have CPU_SUBTYPE_LIB64. -/
def machine (x : Output) : Nat × Nat :=
  match x.job.arch with
  | .x64 => (0x01000007,if x.job.options.kind == .program && x.job.platform.id == 1 then 0x80000003 else 3)
  | .arm64 => (0x0100000c,0)
  | .arm64e => (0x0100000c,2)

/-- MH_MAGIC_64. -/
def header (x : Output) (flags : Nat) (commands : List (List UInt8)) : Result (List UInt8) := do
  return (← record [(4,0xfeedfacf),(4,(machine x).1),(4,(machine x).2),(4,x.job.options.kind.code),(4,commands.length),
    (4,commands.flatten.length),(4,flags),(4,0)]) ++ commands.flatten

/-- Room for the header, its commands and what `install_name_tool` may add. -/
def headerSize (x : Output) : Result Nat := do
  let entry := if x.job.options.kind == .program then some (Entry.main x.layout.base 0) else none
  let link := Layout.segment "__LINKEDIT" 0 0 0 0
  let all ← commands x (x.layout.segments.toList ++ [link]) {} (List.replicate 16 0) (0,0,0) entry
  let libraries := x.plan.dependencies.size+(install x).toList.length
  let room := max x.job.options.padding (if x.job.options.longNames then 1024*libraries else 0)
  return 32+all.flatten.length+room

/-! ### The streams that dyld read before chained fixups -/

/-- REBASE_OPCODE_SET_SEGMENT_AND_OFFSET_ULEB, which BIND_OPCODE has too with another number. -/
def seek (x : Output) (opcode address : Nat) : Result (List UInt8) := do
  let some k := x.layout.segments.findIdx? fun s => s.region.address ≤ address && address < s.region.address+s.region.size
    | throw s!"the pointer at {address} is outside every segment"
  require (k < 16) "too many segments"
  return UInt8.ofNat (opcode+k) :: uleb (address-x.layout.segments[k]!.region.address)

def rebases (x : Output) (pointers : List Pointer) : Result (List UInt8) := do
  let steps ← (pointers.filter (·.word matches .rebase _)).mapM fun p => do
    return (← seek x 0x20 p.address) ++ [0x51]
  return if steps.isEmpty then [] else 0x11 :: steps.flatten ++ [0]

/-- The library to look in. The special ones are negative numbers in four bits. -/
def library : Origin → List UInt8
  | .library k => if k+1 < 16 then [UInt8.ofNat (0x10+k+1)] else 0x20 :: uleb (k+1)
  | .self | .weak => [0x10]
  | .main => [0x3f]
  | .flat => [0x3e]

def bindings (x : Output) (weak : Bool) (pointers : List Pointer) (strong : List String) : Result (List UInt8) := do
  -- dyld merges the weak names of all images in alphabetical order.
  let strong ← (strong.mergeSort (· ≤ ·)).mapM fun name => do return (name,0x48 :: (← nameBytes name) ++ [0])
  let steps ← pointers.filterMapM fun p => do
    let .bind origin name addend optional := p.word | return none
    let start := if weak then [] else library origin
    return some (name,start ++ (if optional then 0x41 else 0x40) :: (← nameBytes name) ++ 0 :: 0x51 ::
      0x60 :: (CoreLink.putSigned addend).data.toList ++ (← seek x 0x70 p.address) ++ [0x90])
  let all := strong ++ steps
  let all := if weak then all.mergeSort fun a b => a.1 ≤ b.1 else all
  return if all.isEmpty then [] else (all.flatMap (·.2)) ++ [0]

/-! ### Symbols -/

def symbolRow (s : OutputSymbol) (name : Nat) : Result (List UInt8) := do
  let external := if s.external then 1 else 0
  let (type,number,value) ← match s.place with
    | .undefined .. => pure (external,0,0)
    | .absolute v => pure (2+external,0,v)
    | .inside k a => pure (0xe+external,k+1,a)
    | .indirect n => throw s!"unexpected alias of {n}"
  record [(4,name),(1,type),(1,number),(2,s.desc),(8,value)]

/-- The rows and the names, which start after an empty one. -/
def symbolTable (rows : List OutputSymbol) : Result (ByteArray × ByteArray) := do
  let mut out := ByteArray.empty
  let mut names := ByteArray.empty.push 0
  for s in rows do
    out := out ++ Tables.file (← symbolRow s names.size)
    names := names ++ Tables.file (← nameBytes s.name) |>.push 0
  return (out,names)

/-! ### The file -/

def functionStarts (base : Nat) (starts : List Nat) : List UInt8 :=
  let rec go (last : Nat) : List Nat → List UInt8
    | [] => []
    | a::r => uleb (a-last) ++ go a r
  if starts.isEmpty then [] else go base starts ++ [0]

def unwindTable (x : Output) : Result (List UInt8) := do
  let (rows,finish) ← x.unwindRows
  -- The unwinder takes the personality and exception table from the record in `__eh_frame`, if there is
  -- one. Leaving them out here leaves more of the three numbers for other personalities.
  let rows := rows.map fun r => if r.program.isSome then { r.row with personality := none, lsda := none } else r.row
  if rows.isEmpty then return [] else Tables.writeUnwind x.layout.base ⟨rows,finish⟩

def aligned (n : Nat) (b : ByteArray) : ByteArray := b ++ ⟨Array.replicate ((n-b.size%n)%n) 0⟩

/-- A position in the file, for an address with stored contents. -/
def position (x : Output) (address : Nat) : Result Nat := do
  let some s := x.layout.segments.find? fun s => s.region.address ≤ address && address < s.region.address+s.region.stored
    | throw s!"nothing in the file is loaded at {address}"
  return s.region.offset+(address-s.region.address)

/-- The size of the signature that `Tables.sign` will make. -/
def signatureSize (identifier : String) (limit : Nat) : Nat :=
  20+88+(plain identifier).size+1+32*Tables.pageCount limit 4096

def identifier (x : Output) : String := named (Inputs.leaf x.job.options.output)

/-- The ad-hoc signature of an image, whose flags are CS_ADHOC and CS_LINKER_SIGNED. -/
def sign (x : Output) (b : ByteArray) : Result ByteArray :=
  let text := (x.layout.segments.find? (·.region.name == "__TEXT")).elim 0 (·.region.stored)
  -- CS_EXECSEG_MAIN_BINARY.
  Tables.sign b (identifier x) 0x20002 0 text (if x.job.options.kind == .program then 1 else 0)

def emit (x : Output) : Result ByteArray := do
  let l := x.layout
  let (locals,externals,imports) := x.symbols
  let effects ← x.effects
  -- Pointers for the same place are in the order of their stages.
  let pointers := Pointer.sorted (effects.flatMap (·.pointers))
  let stored := effects.flatMap (·.stored)
  let start := pointers.filter (·.stage == .start)
  let regions := l.segments.toList.map (·.region) ++ [⟨"__LINKEDIT",l.address,x.job.arch.page,l.offset,0,true,false,false⟩]
  let (chains,words) ← if x.plan.chained then Tables.writeFixups ⟨x.job.arch,l.base,regions⟩ start else pure ([],[])
  let old := !x.plan.chained
  let rebase ← if old then rebases x start else pure []
  let bind ← if old then bindings x false start [] else pure []
  let weak ← if old then bindings x true (pointers.filter (·.stage == .shared)) x.replacing else pure []
  let exports ← x.exports
  let trie ← if exports.isEmpty then pure .empty else Tables.writeExports l.base exports
  let ranges ← x.dataInCode.mapM fun d => record [(4,d.address),(2,d.length),(2,d.kind)]
  let (rows,names) ← symbolTable (locals ++ externals ++ imports)
  let indirect ← record (x.indirect.map fun
    | .symbol k => (4,k)
    | .unnamed => (4,0x80000000))
  -- The tables, in the order that Apple's tools expect.
  let mut link := ByteArray.empty
  let mut spans := #[]
  for b in [Tables.file chains,Tables.file rebase,Tables.file bind,Tables.file weak,trie,
      Tables.file (functionStarts l.base x.functionStarts),Tables.file ranges.flatten,rows,Tables.file indirect,names] do
    let b := aligned 8 b
    spans := spans.push (if b.size == 0 then (0,0) else (l.offset+link.size,b.size))
    link := link ++ b
  link := aligned 16 link
  let limit := l.offset+link.size
  let size := if x.job.signed then signatureSize (identifier x) limit else 0
  let t : Tables_ := {
    chains := spans[0]!, rebase := spans[1]!, bind := spans[2]!, weak := spans[3]!, exports := spans[4]!, starts := spans[5]!
    data := (spans[6]!.1,8*x.dataInCode.length), symbols := spans[7]!
    indirect := (spans[8]!.1,4*x.indirect.length), names := spans[9]!, signature := (limit,size) }
  let last := link.size+size
  let segments := l.segments.toList ++ [Layout.segment "__LINKEDIT" l.address (Layout.alignUp last x.job.arch.page) l.offset last]
  let head := fun uuid => do
    header x (flags x externals pointers) (← commands x segments t uuid (locals.length,externals.length,imports.length) (← x.entry))
  let blank ← head (List.replicate 16 0)
  require (blank.length ≤ l.headers) "the load commands do not fit"
  let mut b : ByteArray := ⟨Array.replicate limit 0⟩
  for p in x.plan.pieces.all, a in l.places do
    if let some a := a then
      if p.data.size != 0 then b ← Patch.put b (← position x a) p.data
  let stubs := x.plan.stubs.all.toList
  if let some s := l.find? "__TEXT" "__stubs" then
    let cells ← stubs.mapM fun r => match x.slot r with
      | some a => .ok a
      | none => .error "a stub has no cell"
    b ← Patch.put b (← position x s.address) (Tables.file (← Tables.writeStubs x.job.arch s.address cells))
  for (r,a) in x.thunks do
    let some target := x.landing r | throw "a thunk has no target"
    b ← Patch.put b (← position x a) (← Thunks.write a target)
  if let some s := l.find? "__TEXT" "__unwind_info" then
    let table ← unwindTable x
    require (table.length == s.size) "the unwind table changed its size"
    b ← Patch.put b (← position x s.address) (Tables.file table)
  for (a,width,value) in stored do b ← Patch.put b (← position x a) (CoreLink.le width value)
  if old then
    for p in start do
      if let .rebase t := p.word then b ← Patch.put b (← position x p.address) (CoreLink.le 8 (t+2^56*p.high))
  b := Tables.putAll b words
  b ← Patch.put b l.offset link
  b ← Patch.put b 0 (Tables.file blank)
  -- The version and variant bits make it a valid name-based UUID.
  let digest := (Sha.sha256 b).extract 0 16
  let uuid := (digest.set! 6 (digest.get! 6 &&& 0x0f ||| 0x50)).set! 8 (digest.get! 8 &&& 0x3f ||| 0x80)
  b ← Patch.put b 0 (Tables.file (← head uuid.data.toList))
  if !x.job.signed then return b
  let signature ← sign x b
  require (signature.size == size) "the signature has another size"
  return b ++ signature

/-- Lay the image out. The header's size depends on the sections, and that of the
unwind table on nothing but the rows, so each is found with a layout that has a wrong one. -/
def arrange (plan : Plan) : Result Output := do
  let place := fun (unwind : Nat) => do
    let parts ← Layout.arrange plan unwind
    let headers ← headerSize ⟨plan,Layout.make plan parts 0⟩
    let parts ← Thunks.add ⟨plan,Layout.make plan parts headers⟩
    return (⟨plan,Layout.make plan parts headers⟩ : Output)
  if plan.functions.isEmpty then place 0
  else place (← unwindTable (← place 4)).length

end Write
end MachoLink
