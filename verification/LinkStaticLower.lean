import LinkStaticIfunc
import LinkStaticTls
import LinkCfiStream
import LinkReferenceInput

/-! Choose and prepare the inputs of a fixed executable that uses IFUNC,
undefined weak TLS or general unwind records. Archive selection, versions,
relocation encodings and TLS accesses have already been resolved. -/
namespace LinkReference.StaticLower
open LinkObjects LinkResolve Relr.Elf Relr.Elf.Objects

/-- The older planners copy one exact GNU as frame pattern. -/
def generalFrames (b : ByteArray) (f : FileInfo) : Bool :=
  match f.sections[sectionNames b]? with
  | none => false
  | some names => f.sections.any fun s =>
    (s.kind == 1 || s.kind == Cfi.x86Unwind) && s.flags == 2 &&
    (nameAt b names (number b (number b 40 8 + 64*s.index) 4)).toOption.any isUnwind &&
    (s.size > 0 || f.symbols.any fun x => x.sect == s.index && !x.name.isEmpty) &&
    !(Cfi.valid b f s (rowOffsets f s) || Cfi.terminator b s (tablesFor f s))

/-- The planners for TLS or LLVM unwind sections have no table end. -/
def endsRuntime (rows : List (ByteArray × FileInfo)) : Bool :=
  (rows.any fun (_,f) => f.sections.any fun s => s.flags &&& 2 != 0 && (isTls s.flags || s.kind == Cfi.x86Unwind)) &&
    rows.any fun (b,f) => f.sections.any fun s => Cfi.terminator b s (tablesFor f s) &&
      ((nameAt b (f.sections[sectionNames b]?.getD s) (number b (number b 40 8 + 64*s.index) 4)).toOption.any isUnwind)

/-- The other planners handle everything else that a fixed link accepts.
They can index a table with an end, which this one cannot. -/
def needed (files : List ByteArray) (indexed : Bool) : Bool :=
  files.all (fun b => number b 18 2 == 62) && match files.mapM fun b => (readInfoAs 8 1 b).map (b,·) with
  | .error _ => false
  | .ok rows => rows.any (fun (b,f) => StaticIfunc.needed f || generalFrames b f) ||
      StaticTls.needed (rows.map Prod.snd) || (!indexed && endsRuntime rows)

structure Lowered where
  files : List ByteArray
  stubs : List StaticIfunc.Stub

def lower (opt : LinkOptions) (files : List ByteArray) : ResultOf Lowered := do
  let rows ← files.mapM fun b => do return (b,← readInfoAs 8 1 b)
  -- The generated object has section names that inputs must not use.
  let rules := Packing.ScriptLayout.rules opt
  let _ ← rows.mapM fun (b,f) => inspectSections b f rules (exceptions := true)
  let units ← files.zipIdx.mapM fun (b,n) => indexUnit n b .runtime
  let i := unitInput files.length opt .runtime units
  let index := winners i
  let files ← StaticTls.lower index.find rows
  let rows ← files.mapM fun b => do return (b,← readInfoAs 8 1 b)
  let (files,stubs) ← StaticIfunc.lower i index.find rows
  return ⟨files,stubs⟩

end LinkReference.StaticLower
