import LinkReferenceDynamicExceptions
import LinkReferenceTls
import LinkReferenceDynamicRuntimeLabels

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

/-- GCC and Clang can turn the same fortified call into different
checked entry points, including a va_list wrapper in Clang. -/
def fortified := ["__memcpy_chk","__memmove_chk","__memset_chk","__printf_chk","__vprintf_chk",
  "__snprintf_chk","__vsnprintf_chk"]

def checks := function "__stack_chk_fail" "GLIBC_2.4" ::
  fortified.map (function · "GLIBC_2.3.4")

/-- The external ABI is explicit. No simulated definition or guessed
address for either glibc or the interpreter is added to the input. -/
def functions :=
  ["pthread_create","pthread_join","dlopen","dlclose","dlsym","dlerror","pthread_key_create",
    "pthread_key_delete","pthread_setspecific"].map (function · "GLIBC_2.34") ++
  ["puts","printf","snprintf","vsnprintf","getenv","getpid","backtrace","write","exit","_Exit","abort",
    "__cxa_atexit",
    "dl_iterate_phdr","free","__errno_location","writev","readlink","strlen","memset","getcwd",
    "close","read","calloc","syscall","mmap64","malloc","bcmp","realloc","munmap","open64",
    "memmove","lseek64","posix_memalign"].map (function · "GLIBC_2.2.5") ++
  [function "realpath" "GLIBC_2.3", function "__xpg_strerror_r" "GLIBC_2.3.4",
    function "memcpy" "GLIBC_2.14", function "__cxa_thread_atexit_impl" "GLIBC_2.18",
    function "statx" "GLIBC_2.28", function "gettid" "GLIBC_2.30",
    function "stat64" "GLIBC_2.33", function "fstat64" "GLIBC_2.33"] ++ checks

def unwind (name version : String) : Import :=
  ⟨ascii ("_Unwind_" ++ name),2,Cxx.resume.provider,some (ascii version)⟩

def unwindFunctions :=
  ["GetRegionStart","GetTextRelBase","RaiseException","GetLanguageSpecificData","GetIP",
    "GetDataRelBase","SetGR","SetIP","DeleteException","Resume"].map (unwind · "GCC_3.0") ++
  [unwind "Backtrace" "GCC_3.3",unwind "GetIPInfo" "GCC_4.2.0"]

def system (rust : Option RustStd.Library) (n : Name) :=
  n == soname || Cxx.functions.any (·.provider == n) || rust.any (·.soname == n)

/-- Pass the interpreter's finalizer in r9. Pop argc and pass argv,
align the stack and push the seventh argument (stack_end). Glibc 2.34+
takes null init/fini. The last instruction here starts lea main(%rip),%rdi. -/
def prologue : List Nat :=
  [0x31,0xed, 0x49,0x89,0xd1, 0x5e, 0x48,0x89,0xe2, 0x48,0x83,0xe4,0xf0,
    0x50,0x54, 0x45,0x31,0xc0, 0x31,0xc9, 0x48,0x8d,0x3d]

def mainPC := prologue.length + 4
def call : Reference := ⟨mainPC+1,1,".text",2^64-4⟩

def stub (entry : Nat) :=
  prologue ++ Relr.serialize 4 false [disp entry mainPC] ++ [0xe8,0,0,0,0,0xf4]

def family (p : Part) :=
  if LinkObjects.isTls p.flags then (if p.zeroFill then ".tbss" else ".tdata")
  else if p.flags &&& 4 != 0 then ".text"
  else if p.flags &&& 1 != 0 then dataLabel p.name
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

/-- A packed vtable or source location holds an absolute pointer to a
local code or data byte. The addend is relative to the start of the
destination output section. -/
private def localPointer (groups : List Group) (x : Packing.Piece) (r : Site)
    (d : LinkResolve.Defn) : Except String LocalPointer := do
  let some g := groups.find? (fun g => g.slots.any (·.part.block.id == d.sectionId))
    | throw "missing Rust pointer target"
  let some t := g.slots.find? (·.part.block.id == d.sectionId) | throw "missing Rust content"
  let offset := x.addr+r.offset
  let delta := (d.value : Int) + r.addend
  need (r.kind == .abs64 && d.kind ≤ 3 && !LinkObjects.external d.key &&
    !LinkObjects.isTls t.part.flags && delta ≥ 0 && delta.toNat < t.part.size &&
    (ascii ".data.rel.ro.").isPrefixOf x.part.name && x.part.alignment ≥ 8 &&
    offset%8 == 0) "invalid Rust local pointer"
  return ⟨family x.part,offset,g.piece.label,t.addr+delta.toNat⟩

private def indirect (text : Group) (keys : List Nat) (u : RustStd.Use) :
    Except String Reference := do
  let some x := text.slots.find? (·.part.block.id == u.owner) | throw "unplaced GOT call"
  let idx := keys.idxOf (key u.name)
  need (idx < keys.length) "missing GOT import"
  return ⟨x.addr+u.offset,idx+2,".text",0⟩

structure Input where
  initial : Job
  groups : List Group
  entry : Nat
  internal : List Site
  resolve : Resolve
  exceptions : Option Exceptions.Input
  fixups : Fixups
  labels : List RuntimeLabel

/-- Keep compact local-exec requests in the same form as the
multi-object reader. Installed checks these against the original
LinkPlan fields, including the lowered signed addend. -/
def Input.localTls (x : Input) : Except String (List ExecTls.Use) := do
  let mut uses := []
  for r in x.internal do
    let some d := r.key.bind x.resolve | continue
    if d.kind != 6 then continue
    let some text := x.groups.find? (·.piece.label == ".text") | throw "missing local-exec code"
    let some src := text.slots.find? (·.part.block.id == r.owner) | throw "missing local-exec owner"
    let some g := x.groups.find? (fun g => g.slots.any (·.part.block.id == d.sectionId))
      | throw "missing local-exec TLS group"
    let some target := g.slots.find? (·.part.block.id == d.sectionId) | throw "missing TLS target"
    let anchor := Anchor.mk g.piece.label (target.addr+d.value)
    uses := ExecTls.Use.direct ⟨".text",src.addr+r.offset,anchor,r.addend,r.kind == .abs64,.plain⟩ :: uses
  return uses

def read (loader : Name) (b : ByteArray) (now : Bool := false)
    (rust : Option RustStd.Library := none) (runpath : Option Name := none)
    (libs runtime : List ByteArray := []) (output : OutputOptions := {}) : Except String Input := do
  checkPath runpath
  need (loader.head? == some 47 && !loader.contains 0 && loader.length < 4096) "invalid interpreter"
  let f ← readInfoAs 8 1 b
  let lang : Exceptions.Language := (rust.map fun lib => .rust lib.soname).getD .cxx
  let (u,exceptions) ← Exceptions.read lang b f
  need (u.absolute.isEmpty && u.object.defs.all (·.common.isNone))
    "unsupported absolute or COMMON definition"
  let (eh,parts) := u.parts.partition (·.block.unwind)
  let frames := (← eh.mapM (Frames.read [b])).flatten
  need (parts.all fun p => p.block.markers.isEmpty &&
    page % max 1 p.alignment == 0 && (!p.zeroFill || LinkObjects.isTls p.flags))
    "unsupported marker, alignment or ordinary BSS"
  let slots := exceptions.toList.flatMap Exceptions.Input.slots
  let globals := f.symbols.toList.filter fun s => s.binding != 0
  need (decide (globals.map Objects.Symbol.name).Nodup && globals.all fun s =>
    (s.binding == 1 && s.name != ascii "_start" && s.name != start.name &&
      (s.other == 0 || (lang.rustStd && s.other == 2 && s.kind == 2 && s.name != ascii "main" &&
        parts.any (fun p => p.block.id == s.sect && p.flags == 6 && s.value < p.size)))) ||
      slots.any (·.reference == s.name))
    "expected unique strong names without startup definitions"
  let some main := globals.find? (·.name == ascii "main") | throw "missing main"
  let groups ← (parts.map family).eraseDups.mapM (pack b f parts)
  let some text := groups.find? (·.piece.label == ".text") | throw "missing code"
  let some owner := text.slots.find? (·.part.block.id == main.sect) | throw "main outside code"
  need (main.kind == 2 && main.value < owner.part.size) "invalid main function"
  let entry := owner.addr + main.value
  let exported := {main with sect := text.piece.sec.index, value := entry}
  let undefs := globals.filter fun s => s.sect == 0 && s.name != ascii "_GLOBAL_OFFSET_TABLE_"
  let scope := match rust with
    | some lib => functions ++ (Cxx.resume :: lib.exports)
    | none => if exceptions.isSome then functions ++ Cxx.imports else functions
  let sources := snapshots libs runtime
  let providers ← (sources.take libs.length).mapM readLibrary
  let available := (scope.map fun i => Offer.mk i false) ++ providers.flatMap offers
  let resolved ← undefs.mapM (resolveImport available)
  need (resolved.all fun i => i.kind == 2 ||
    (Cxx.types.contains i && slots.any (·.target == i.name))) "expected function or checked RTTI"
  let keys := undefs.map fun s => key s.name
  let resolve : Resolve := fun k => u.object.defs.find? (·.key == k)
  -- Keep the personality first in .rela.dyn. A type pointer can
  -- serve several separate handlers or functions.
  let mut refs := [call]
  for slot in slots do
    let some data := groups.find? (·.piece.label == ".data") | throw "missing exception data"
    let some target := data.slots.find? (·.part.block.id == slot.id)
      | throw "unplaced exception reference"
    let idx := keys.idxOf (key slot.target)
    need (idx < keys.length) "missing exception runtime symbol"
    refs := ⟨target.addr,idx+2,".data",0⟩ :: refs
  let mut internal := []
  let mut locals := []
  for g in groups do
    for x in g.slots do
      for r in x.part.block.sites do
        if r.kind == .literal then continue
        let some k := r.key | throw "missing PIE target"
        if slots.any (·.id == x.part.block.id) then continue
        if g.piece.label == ".gcc_except_table" then
          need (r.kind == .pc32 && r.addend == 0 && slots.any (fun s => key s.reference == k))
            "expected RTTI displacement"
          internal := r :: internal
          continue
        if rust.isSome && g.piece.label == ".data.rel.ro" then
          let some d := resolve k | throw "missing local Rust pointer target"
          locals := (← localPointer groups x r d) :: locals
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
          need (resolved[idx]?.any (·.kind == 2) && r.kind == .plt32 && r.addend == -4 && r.offset > 0 &&
            [0xe8,0xe9].contains (text.piece.content.getD (offset-1) 0)) "expected libc PLT32 branch"
          refs := ⟨offset,idx+2,".text",2^64-4⟩ :: refs
  need (decide (locals.map LocalPointer.offset).Nodup) "duplicate Rust pointer"
  let uses := exceptions.toList.flatMap Exceptions.Input.uses
  let more ← uses.mapM (indirect text keys)
  let (imports,assigned) ← importSlots (start::resolved) (refs.reverse ++ more)
  let (calls,pointers) := (assigned.take refs.length).partition Reference.call
  let accesses := (uses.zip (assigned.drop refs.length)).map fun (u,r) =>
    Access.mk r.offset r.sym u.operand
  need (accesses.length == uses.length) "missing GOT references"
  let fixups : Fixups := ⟨accesses,locals.reverse,[]⟩
  let external := (imports.map Import.provider).filter (system rust)
  let j : Job :=
    {soname := ascii "<main>", pieces := groups.map Group.piece ++ fixups.got, fixups,
     properties := Properties.merge [u.object] true,
     exports := [⟨exported,none,false⟩], imports, calls, pointers, startup := some (loader,0),
     libraries := sources, needed := external.eraseDups ++ providers.map (·.dir.soname),
     now, runpath, output}
  let placement := fun m => groups.flatMap (Group.bases m)
  let j ← match exceptions with
    | some x => Exceptions.attach fixups.layout [x] j placement
    | none => FrameIndex.attach plan j frames placement
  let labels := runtimeLabels [f] (groups.map fun g => (g.piece.label,g.slots))
  return ⟨j,groups,entry,internal,resolve,exceptions,fixups,labels⟩

end LinkReference.Dynamic.Libc
