import SystemLinkCompareThread
import LinkReferenceDynamicTlsScope

/-! The libraries of a planned image. The loader reads them breadth first, and every import of the
program or of a library finds the first definition. `LinkReferenceDynamicTlsScope` follows that search
for any program, so this only says what a plan has: its imports, and which libraries belong to the system. -/
namespace SystemLink.Thread
open LinkReference.Dynamic (Import snapshots)
open Relr.Elf (need)
open LinkReference.Dynamic.TlsUse.Dependencies (Program Scope check Object)
open Relr.Dynamic (Source)

/-- The name that stands for the program itself. -/
def self : List Nat := LinkReference.Dynamic.ascii "<main>"

/-- An import of the plan, without those that the program defines itself, such as copies. -/
def importOf (x : Image) (k : Key) : Option Import :=
  match x.plan.place k with
  | .shared l i =>
    let lib := x.plan.link.source.libraries[l]!
    let s := lib.symbols[i]!
    if (x.wantedSymbol k).defined then none else some ⟨letters s.name,s.kind,letters lib.soname,s.version.map letters⟩
  | _ => none

/-- The row of an import in a file. Every linker numbers its symbols in its own way. -/
def rowIn (o : Object) (i : Import) : Option (Nat × Import) := do
  let (_,row) ← o.raw.zipIdx.find? fun (s,row) =>
    row != 0 && s.shndx == 0 && s.name == i.name && ((o.ver.entries[row]?).join.map (·.name)) == i.version
  return (row,i)

/-- Where each module's block could be. The loader decides, and no theorem depends on this choice. -/
private def modules (libs : List (List Nat × ByteArray)) : Except String (List Relr.Dynamic.Tls.Module) := do
  let mut out := []
  let mut pos := 0
  for ((_,b),i) in libs.zipIdx do
    let d ← Relr.Dynamic.readDir b
    let some (s,n) := d.ss.zipIdx.find? (·.1.kind == 7) | throw "expected a thread-local segment"
    let align := max 1 (Relr.Elf.number b (Relr.Elf.number b 32 8+56*n+48) 8)
    pos := (pos+s.memsz+align-1)/align*align
    out := (← LinkReference.Dynamic.TlsUse.Dso.read b (i+2) pos).mod :: out
  return out.reverse

/-- What a library needs from libraries that are not among these. -/
def services (known : List (List Nat)) (o : Object) : List Import :=
  o.raw.zipIdx.filterMap fun (s,i) => do
    let some v ← o.ver.entries[i]? | none
    let provider ← v.provider
    if s.shndx == 0 && !known.contains provider then return ⟨s.name,s.info%16,provider,some v.name⟩ else none

/-- The program that a plan describes, as this file has it. `libs` are its libraries and theirs. The others belong to the system. -/
def program (x : Image) (root : Object) (libs : List ByteArray) : Except String Program := do
  let named ← libs.mapM fun b => return ((← Relr.Dynamic.readDir b).soname,b)
  let threaded := fun (b : ByteArray) => (Relr.Dynamic.readDir b).toOption.any fun d => d.ss.any (·.kind == 7)
  let known := named.map (·.1)
  let own := x.plan.link.source.libraries.toList.map fun l => letters l.soname
  let direct := own.filter known.contains
  let (tls,plain) := named.partition (threaded ·.2)
  need (tls.all fun l => direct.contains l.1) "unsupported thread-local storage in an indirect library"
  let imports := x.tables.rowOf.toList.filterMap fun (k,_) => (importOf x k).bind (rowIn root)
  let read ← libs.mapM fun b => Relr.Dynamic.Mixed.image ⟨b,0,none⟩
  return {
    soname := (x.plan.options.soname.map letters).getD self, direct, libraries := snapshots (plain.map (·.2)) []
    -- The check expects modules in the order of the direct libraries.
    modules := ← modules (direct.filterMap fun n => tls.find? (·.1 == n)), imports
    abi := (imports.map (·.2)).filter (fun i => !known.contains i.provider) ++ read.flatMap (services known)
    outside := (own ++ read.flatMap (·.dir.needed)).eraseDups.filter fun n => !known.contains n}

/-- Follow the search of a finished file and its libraries. -/
def follow (x : Image) (b : ByteArray) (libs : List ByteArray) : Except String ((p : Program) × (o : Object) × Scope p o) := do
  let root ← Relr.Dynamic.Mixed.image ⟨b,0,some ((x.plan.options.soname.map letters).getD self)⟩
  let p ← program x root libs
  return ⟨p,root,← check p root⟩

end SystemLink.Thread
