import MachoLinkWrite
import MachoLinkObjcAudit
import MachoLinkImage
import MachoLinkRuntime

/-! The linker reads each finished image again, with the checkers for any
Mach-O file, and compares what they find with what the inputs ask for. It
delivers only images that pass. -/
namespace MachoLink
open CoreLink

/-- A little-endian number that the file stores at an address. -/
def View.number (v : View) (b : ByteArray) (address width : Nat) : Option Nat :=
  (v.position address width).map fun p => Relr.Elf.number b p width

namespace Output
variable (x : Output)

/-- The memory of the pieces and thunks, in order. -/
def spans : List (Nat × Nat) :=
  (((List.range x.plan.pieces.all.size).filterMap fun i =>
    (x.layout.places[i]?).join.map fun a => (a,x.plan.pieces.all[i]!.size)).filter (·.2 != 0) ++
      x.thunks.map fun t => (t.2,Layout.thunkSize)).mergeSort fun s t => s.1 ≤ t.1

/-- Whether an x86-64 load of a cell became `leaq`, because there is no cell. -/
def computes (p : Piece) (f : Fixup) : Bool :=
  x.job.arch == .x64 && match p.file, f.target with
    | some file, .symbol i =>
      let r := x.job.resolved.referent file i
      f.kind.code == 3 && (x.slot r).isNone || f.kind.code == 9 && (x.thread r).isNone
    | _, _ => false

/-- The bytes of a piece that the linker changes, by their offsets: the fields,
and the opcodes that become `leaq`. -/
def covered (p : Piece) : List (Nat × Nat) :=
  p.fixups.toList.flatMap fun f => (f.offset,f.kind.width) :: if x.computes p f then [(f.offset-2,1)] else []

/-- The memory that an effect fills in. -/
def Effect.spans (e : Effect) : List (Nat × Nat) :=
  (e.pointers.take 1).map (fun p => (p.address,8)) ++ e.stored.map fun s => (s.1,s.2.1)

/-- Those of all effects, in order. -/
def filled (es : List Effect) : List (Nat × Nat) := (es.flatMap Effect.spans).mergeSort fun s t => s.1 ≤ t.1

deriving instance DecidableEq for Segment

/-- A row of the unwind table. The upper bits of a stored encoding only say
where to find the personality function and the exception table. -/
def seen (r : Runtime.Compact.Row) : Rule :=
  ⟨{ r.view with encoding := r.found.encoding%2^28 },r.stop,r.found.program⟩

/-- What a file and the checkers' view of it have to do with the inputs. -/
structure Facts (b : ByteArray) (v : View) (c : Runtime.Contents) (es : List Effect) (rows : List Rule × Nat) : Prop where
  arch : v.arch = x.job.arch
  kind : v.kind = x.job.options.kind.code
  platforms : v.platforms = [x.job.platform]
  loader : v.loader = if x.job.options.kind = .program then some "/usr/lib/dyld" else none
  install : v.install = Write.install x
  entry : (x.entry).toOption = some v.entry
  dependencies : v.dependencies.toList = x.plan.dependencies.toList
  runpaths : v.runpaths = x.job.options.runpaths.map CoreLink.named
  sections : v.sections.toList = x.layout.sections.toList
  segments : v.segments.toList.dropLast = x.layout.segments.toList
  /-- The tables for dyld can only be read. -/
  last : (v.segments.toList.getLast?.map fun s => (s.region.read,s.region.write,s.region.execute,s.maximum)) = some (true,false,false,1)
  flags : v.flags = Write.flags x x.symbols.2.1 (es.flatMap (·.pointers))
  /-- Newer systems refuse images without a UUID. -/
  uuid : v.uuid.isSome = true
  /-- Each definition that the resolver chose is one, and has that name. -/
  honest : ∀ g ∈ x.job.resolved.table.globals.toList, x.job.resolved.Honest g
  follows : ∀ g ∈ x.job.resolved.table.globals.toList, x.job.resolved.Follows g
  /-- Exactly the pieces that something needs are in the image. -/
  live : x.plan.live = (x.job.live x.plan.pieces).toArray
  placed : ∀ i ∈ List.range x.plan.pieces.all.size, (x.layout.places[i]?).join.isSome = x.plan.live[i]!
  /-- Different pieces and thunks never share memory. -/
  apart : CoreLink.Layout.separate 0 x.spans = true
  /-- Each piece has its alignment, and is in the section for it. -/
  inside : ∀ i ∈ List.range x.plan.pieces.all.size, ∀ a ∈ (x.layout.places[i]?).join,
    let p := x.plan.pieces.all[i]!
    a%max p.align 1 = p.start%max p.align 1 ∧ ∃ s ∈ x.layout.sections.toList,
      (s.segment,s.name) = Layout.target (Options.protects x.job.platform) p ∧ s.address ≤ a ∧ a+p.size ≤ s.address+s.size
  /-- The bytes between the fields are copied, and other storage is zero. -/
  copied : ∀ i ∈ List.range x.plan.pieces.all.size, ∀ a ∈ (x.layout.places[i]?).join,
    let p := x.plan.pieces.all[i]!
    (p.size = 0 ∧ p.data.size = 0) ∨ (p.data.size = p.size ∧ ∃ at_ ∈ v.position a p.size,
        (Patch.wipe (b.extract at_ (at_+p.size)) (x.covered p)).data = (Patch.wipe p.data (x.covered p)).data) ∨
      (p.data.size = 0 ∧ ((∃ s ∈ v.sections.toList, s.zero = true ∧ s.address ≤ a ∧ a+p.size ≤ s.address+s.size) ∨
        ∃ at_ ∈ v.position a p.size, zeros b at_ p.size = true))
  /-- dyld fills in exactly the pointers that the fields and cells ask for. -/
  pointers : Pointer.sorted v.pointers.toList = Pointer.sorted (es.flatMap (·.pointers))
  /-- The other fields hold their numbers. -/
  stored : ∀ e ∈ es, ∀ s ∈ e.stored, v.number b s.1 s.2.1 = some s.2.2
  /-- No two fields or cells share a byte. -/
  separate : CoreLink.Layout.separate 0 (filled es) = true
  /-- Each stub jumps through the cell of its symbol. -/
  stubs : ∀ r ∈ x.plan.stubs.all.toList, ∃ a ∈ x.stub r, ∃ s ∈ x.slot r,
    (∃ n ∈ x.plan.slots.index[r]?, x.plan.slots.all[n]? = some r) ∧ ∃ at_ ∈ v.position a (Tables.stubSize x.job.arch), stubSlot b x.job.arch a at_ = some (s,none)
  /-- Each thunk is in a section of code, and jumps to its symbol or the symbol's stub. -/
  thunks : ∀ t ∈ x.thunks, (∃ s ∈ v.sections.toList, s.flags &&& 0x80000400 ≠ 0 ∧ s.address ≤ t.2 ∧
      t.2+Layout.thunkSize ≤ s.address+s.size) ∧
    ∃ a ∈ x.landing t.1, ∃ at_ ∈ v.position t.2 Layout.thunkSize, Thunks.target b t.2 at_ = some a
  symbols : v.symbols.toList = x.symbols.1 ++ x.symbols.2.1 ++ x.symbols.2.2
  exports : x.exports.toOption = some (v.exports.toList.mergeSort fun a b => a.name ≤ b.name)
  /-- dyld learns which definitions here replace a library's weak ones. -/
  strong : v.strong = (if x.plan.chained then [] else x.replacing.mergeSort (· ≤ ·)) ∧
    (x.replacing ≠ [] → Image.bit v.flags 15 = true)
  /-- The unwinder finds the record of each function, up to its end, with its own unwind program. -/
  unwind : c.unwind.map seen = rows.1
  starts : c.starts = x.functionStarts
  signed : c.signature.isSome = x.job.signed

/-- The meaning of a successful link. -/
def Sound (b : ByteArray) : Prop :=
  ∃ v c es rows, Image.read b = .ok v ∧ MachoLink.Facts b v ∧
    Runtime.Contents.Valid c b (v.pointers.toList.filter (·.stage == .start)) ∧
    x.effects = .ok es ∧ x.unwindRows = .ok rows ∧ x.Facts b v c es rows ∧ x.Messages b v

private def need (p : Prop) [Decidable p] (what : String) : Result (PLift p) :=
  CoreLink.need p s!"internal error: the output fails its {what} check"

instance (g : Global Claim) : Decidable (x.job.resolved.Honest g) := by
  unfold Resolved.Honest; split <;> infer_instance

def audit (b : ByteArray) : Result (PLift (x.Sound b)) :=
  match read : check b with
  | .error e => .error s!"internal error: the output is not a valid image: {e}"
  | .ok v =>
  match Runtime.check b (v.pointers.toList.filter (·.stage == .start)) with
  | .error e => .error s!"internal error: the output has a wrong table: {e}"
  | .ok ⟨c,valid⟩ =>
  match effects : x.effects, unwindRows : x.unwindRows with
  | .error e, _ | _, .error e => .error e
  | .ok es, .ok rows => do
    let arch ← need _ "architecture"
    let kind ← need _ "file type"
    let platforms ← need _ "platform"
    let loader ← need _ "loader"
    let install ← need _ "install name"
    let entry ← need _ "entry point"
    let dependencies ← need _ "library list"
    let runpaths ← need _ "run path"
    let sections ← need _ "section"
    let segments ← need _ "segment"
    let last ← need _ "__LINKEDIT"
    let flags ← need _ "flag"
    let uuid ← need _ "UUID"
    let honest ← need _ "definition"
    let follows ← need _ "alias"
    let live ← need _ "live code"
    let placed ← need _ "placement"
    let apart ← need _ "overlap"
    let inside ← need _ "alignment"
    let copied ← need _ "contents"
    let pointers ← need _ "pointer"
    let stored ← need _ "relocation"
    let separate ← need _ "field overlap"
    let stubs ← need _ "stub"
    let thunks ← need _ "thunk"
    let symbols ← need _ "symbol table"
    let exports ← need _ "export"
    let strong ← need _ "weak definition"
    let unwind ← need _ "unwind table"
    let starts ← need _ "function start"
    let signed ← need _ "signature"
    let messages ← x.auditMessages b v
    return ⟨v,c,es,rows,(check_sound read).1,(check_sound read).2,valid,effects,unwindRows,
      { arch := arch.down, kind := kind.down, platforms := platforms.down, loader := loader.down, install := install.down
        entry := entry.down, dependencies := dependencies.down, runpaths := runpaths.down, sections := sections.down
        segments := segments.down, last := last.down, flags := flags.down, uuid := uuid.down, honest := honest.down, follows := follows.down
        live := live.down, placed := placed.down, apart := apart.down, inside := inside.down
        copied := copied.down, pointers := pointers.down, stored := stored.down, separate := separate.down
        stubs := stubs.down, thunks := thunks.down, symbols := symbols.down, exports := exports.down, strong := strong.down
        unwind := unwind.down, starts := starts.down, signed := signed.down },messages.down⟩

end Output

/-- Link, and deliver the image only if it passes. -/
def Output.link (x : Output) : Result ByteArray := do
  let b ← Write.emit x
  let _ ← x.audit b
  return b

end MachoLink
