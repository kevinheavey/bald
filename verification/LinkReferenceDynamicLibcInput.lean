import LinkReferenceDynamicCxx
import LinkReferenceTls

/-! Linux x86-64 glibc startup. Pack one PIE object's code after a
synthetic entry point. Its local-exec fields and PC-relative references
use the same section identities and field writer as the static linker. -/
namespace LinkReference.Dynamic.Libc
open Relr.Elf Relr.Elf.Objects LinkPlan LinkLayout
open Relr.Dynamic.PltX86 (disp)
open LinkObjects (Part key)

def soname := ascii "libc.so.6"

def function (name version : String) : Import :=
  ⟨ascii name,2,soname,some (ascii version)⟩

def start := function "__libc_start_main" "GLIBC_2.34"

/-- The external ABI is explicit. No simulated definition or guessed
address for either glibc or the interpreter is added to the input. -/
def functions :=
  ["pthread_create","pthread_join"].map (function · "GLIBC_2.34") ++
  ["puts","printf","getenv","getpid","backtrace","write","exit","abort"].map
    (function · "GLIBC_2.2.5")

/-- Pass the interpreter's finalizer in r9. Pop argc and pass argv,
align the stack and push the seventh argument (stack_end). Glibc 2.34+
takes null init/fini. The last instruction here starts lea main(%rip),%rdi. -/
def prologue : List Nat :=
  [0x31,0xed, 0x49,0x89,0xd1, 0x5e, 0x48,0x89,0xe2, 0x48,0x83,0xe4,0xf0,
    0x50,0x54, 0x45,0x31,0xc0, 0x31,0xc9, 0x48,0x8d,0x3d]

def mainPC := prologue.length + 4
def call : Reference := ⟨mainPC+1,1,true,2^64-4⟩

def stub (entry : Nat) :=
  prologue ++ Relr.serialize 4 false [disp entry mainPC] ++ [0xe8,0,0,0,0,0xf4]

def family (p : Part) :=
  if LinkObjects.isTls p.flags then (if p.zeroFill then ".tbss" else ".tdata")
  else if p.flags &&& 4 != 0 then ".text"
  else if p.flags &&& 1 != 0 then ".data"
  else if isExceptionTable p.name then ".gcc_except_table"
  else ".rodata"

structure Group where
  piece : Piece
  slots : List Packing.Piece

def pack (b : ByteArray) (f : FileInfo) (parts : List Part) (label : String) :
    Except String Group := do
  let ps := parts.filter fun p => family p == label
  let first :: _ := ps | throw "empty startup section"
  let a := ps.foldl (fun n p => max n p.alignment) 1
  let off := if label == ".text" then (stub 0).length else 0
  let slots := Packing.place off ps []
  let size := Packing.finish off ps []
  let some s := f.sections[first.block.id]? | throw "missing startup section"
  let sec := {s with flags := s.flags &&& 0x407, size := size}
  let mut data := []
  if !first.zeroFill then
    let writes ← slots.mapM fun x => do
      let some src := f.sections[x.part.block.id]? | throw "missing startup input"
      pure (Relr.Store.Write.mk x.addr (Relr.Store.read (bytes b) src.start src.size))
    data := Relr.Store.read (Relr.Store.queue (fun _ => 0) writes) 0 size
  return ⟨⟨label,sec,a,data⟩,slots⟩

def Group.bases (m : Map) (g : Group) : LinkPlan.Layout :=
  g.slots.map fun x =>
    let pos := addr m g.piece.label + x.addr
    ⟨x.part.block.id,pos,pos⟩

structure Input where
  initial : Job
  groups : List Group
  entry : Nat
  internal : List Site
  resolve : Resolve
  exceptions : Option Cxx.Input

def read (loader : Name) (b : ByteArray) (now : Bool := false) : Except String Input := do
  need (loader.head? == some 47 && !loader.contains 0 && loader.length < 4096) "invalid interpreter"
  let f ← readInfoAs 8 1 b
  let (u,exceptions) ← Cxx.read b f
  need (u.absolute.isEmpty && u.object.defs.all (·.common.isNone))
    "unsupported absolute or COMMON definition"
  let (eh,parts) := u.parts.partition (·.block.unwind)
  let frames := (← eh.mapM (Frames.read [b])).flatten
  need (parts.all fun p => p.block.markers.isEmpty &&
    page % max 1 p.alignment == 0 && (!p.zeroFill || LinkObjects.isTls p.flags))
    "unsupported marker, alignment or ordinary BSS"
  let globals := f.symbols.toList.filter fun s => s.binding != 0
  need (decide (globals.map Objects.Symbol.name).Nodup && globals.all fun s =>
    (s.binding == 1 && s.other == 0 && s.name != ascii "_start" && s.name != start.name) ||
      (exceptions.isSome && s.name == Cxx.reference))
    "expected unique strong names without startup definitions"
  let some main := globals.find? (·.name == ascii "main") | throw "missing main"
  let groups ← (parts.map family).eraseDups.mapM (pack b f parts)
  let some text := groups.find? (·.piece.label == ".text") | throw "missing code"
  let some owner := text.slots.find? (·.part.block.id == main.sect) | throw "main outside code"
  need (main.kind == 2 && main.value < owner.part.size) "invalid main function"
  let entry := owner.addr + main.value
  let exported := {main with sect := text.piece.sec.index, value := entry}
  let undefs := globals.filter fun s => s.sect == 0 && s.name != ascii "_GLOBAL_OFFSET_TABLE_"
  let scope := if exceptions.isSome then functions ++ Cxx.functions else functions
  let resolved ← undefs.mapM (resolveImport (scope.map fun i => ⟨i,false⟩))
  let keys := undefs.map fun s => key s.name
  let resolve : Resolve := fun k => u.object.defs.find? (·.key == k)
  let mut refs := [call]
  let mut internal := []
  for g in groups do
    for x in g.slots do
      for r in x.part.block.sites do
        if r.kind == .literal then continue
        let some k := r.key | throw "missing PIE target"
        if exceptions.any (·.slot == x.part.block.id) then
          let idx := keys.idxOf k
          need (k == key Cxx.personality && idx < keys.length && r.kind == .abs64 &&
            r.offset == 0 && r.addend == 0) "invalid C++ personality pointer"
          refs := ⟨x.addr,idx+2,false,0⟩ :: refs
          continue
        need (g.piece.label == ".text") "expected text relocations"
        if let some d := resolve k then
          need ((if d.kind == 6 then r.kind == .signed32 || r.kind == .abs64 else
            r.kind == .pc32 || r.kind == .pc64 || r.kind == .plt32) &&
            parts.any (·.block.id == d.sectionId)) "non-PIC or missing local definition"
          internal := r :: internal
        else
          let offset := x.addr+r.offset
          let idx := keys.idxOf k
          need (idx < keys.length && r.kind == .plt32 && r.addend == -4 && r.offset > 0 &&
            [0xe8,0xe9].contains (text.piece.content.getD (offset-1) 0)) "expected libc PLT32 branch"
          refs := ⟨offset,idx+2,true,2^64-4⟩ :: refs
  let (imports,assigned) ← importSlots (start::resolved) refs.reverse
  let (calls,pointers) := assigned.partition Reference.call
  let j : Job :=
    {soname := ascii "<main>", pieces := groups.map Group.piece,
     exports := [⟨exported,none⟩], imports, calls, pointers, startup := some (loader,0),
     needed := (imports.map Import.provider).eraseDups, now}
  let placement := fun m => groups.flatMap (Group.bases m)
  let j ← match exceptions with
    | some x => Cxx.attach x j placement
    | none => FrameIndex.attach plan j frames placement
  return ⟨j,groups,entry,internal,resolve,exceptions⟩

end LinkReference.Dynamic.Libc
