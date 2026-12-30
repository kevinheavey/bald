import ShortExportAgree
import ShortConditions

/-! Whether both descriptions read the same sections of the inputs, and what else the addresses of a file with a loader rest on: a test for one link. -/
namespace Short.Agree
open SystemLink (ObjectFile Contribution)
open SystemLink.Meaning
open CoreLink (letters)

/-- One section, as both read it. -/
def piece (b : ByteArray) (i : Nat) (s : Section) (c : Contribution) : Bool :=
  c.index == i && letters c.name == s.name && c.kind == s.kind && c.size == s.size && c.link == s.link && c.stride == s.entry && c.align == max 1 s.align &&
    c.alloc == s.loaded && (!s.loaded || c.flags == s.flags && (s.kind == 8 || c.data == b.extract s.offset (s.offset+s.size) && (s.kind == 0 || s.offset+s.size ≤ b.size)))

def pieces (o : Object) (f : ObjectFile) : Bool :=
  o.groups == f.comdats.map (fun g => (letters g.signature,g.members)) && f.sections.size == o.sections.size &&
    (List.range o.sections.size).all fun n => let s := o.sections[n]!
      piece o.bytes n s f.sections[n]! && (!s.loaded || o.relocs[n]! == f.sections[n]!.relocs.toList.map fun r => ⟨s.source r.offset,r.code,r.symbol,r.addend⟩)

/-- The detailed description has the section as the input has it. An old list of constructors stands in the other order there, which this leaves out. -/
def carried (y : Inputs) (c : Case) (i : Nat) : Bool :=
  let a := c.program.atoms[i]!
  let q := (a.file,a.data.index)
  let s := y.at_ q
  let d := c.data i
  let e := c.link.source.files[q.1]!.sections[q.2]!
  q.1 < y.size && q.2 < y[q.1]!.sections.size && s.loaded && s.kind != 0 && !s.backwards &&
    d.name == e.name && d.kind == e.kind && d.flags == e.flags && d.size == e.size && d.align == e.align && d.stride == e.stride && d.data == e.data &&
    d.relocs.map (fun r => (r.offset,r.code,r.symbol,r.addend)) == e.relocs.map (fun r => (r.offset,r.code,r.symbol,r.addend)) &&
    letters a.data.name == s.name && a.data.kind == s.kind && a.data.flags == s.flags && a.data.size == s.size

/-- The detailed description has storage of the right size for a COMMON name. -/
def stored_ (y : Inputs) (c : Case) (i : Nat) (n : Name) : Bool :=
  let d := c.data i
  let e := c.link.source.files[c.program.atoms[i]!.file]!.sections[c.program.atoms[i]!.data.index]!
  let size := commonSize y n
  c.program.atoms[i]!.data.name == ".bss" && d.size == size.1 && d.align == max 1 size.2 && d.zero && !d.tls && d.writes && !d.code && Case.whole d && !Case.settled d &&
    SystemLink.outputName d.name == ".bss" && d.relocs.isEmpty && !Case.mergeable e

/-- What `Parts` says, each with what it is about. `y` are the objects of the link, and `drops` says which sections are left out for an earlier group. -/
def sources (y : Inputs) (c : Case) (drops : Nat → Nat → Bool) : List (String × Bool) :=
  let files := c.link.source.files
  let common := storageOf c.link y.size
  -- The file with COMMON storage, if there is any.
  let storage := (files[y.size]?).getD default
  [("sections",(List.range y.size).all fun f => pieces y[f]! files[f]!),
   ("number of objects",y.size ≤ files.size && (List.range files.size).all fun f => f < y.size || files[f]!.path == "<common>"),
   ("sections left out",(List.range y.size).all fun f => let gone := c.link.source.dropped[f]!
      gone.toList.all (drops f) && (List.range y[f]!.sections.size).all (fun n => !drops f n || gone.contains n) && y[f]!.groups.all fun g => g.2.all (· < y[f]!.sections.size)),
   ("sections of the file",(List.range c.program.atoms.size).all fun i => match common (c.program.atoms[i]!.file,c.program.atoms[i]!.data.index) with
      | none => carried y c i && !drops c.program.atoms[i]!.file c.program.atoms[i]!.data.index
      | some n => stored_ y c i n),
   ("names of storage",decide ((List.range storage.symbols.size).filterMap fun n => common (y.size,n)).Nodup &&
      (List.range storage.symbols.size).all fun n => (common (y.size,n)).isNone || !Case.mergeable storage.sections[n]!)]

/-- The conditions of a program without a loader that the addresses of any file rest on. -/
def addresses (y : Inputs) (c : Case) : List (String × Bool) := [("constants",c.flat),("complete",c.complete),("indirect functions",c.entries),("addresses",c.low),
  ("thread-local constants",(List.range c.link.source.files.size).all fun f => c.link.source.files[f]!.sections.all fun s => !s.tls || f < y.size && !Case.mergeable s),
  ("kinds of sections",(List.range y.size).all fun f => y[f]!.sections.all fun s => !s.loaded || !(s.writes || s.threads || s.code) || !s.merges && !s.frames),
  ("the thread-local block",c.view.template.all fun t => t.1 == (template (headers c.bytes)).elim 0 (·.address))]

end Short.Agree
