import PeLinkMeaning

/-! Find where a link put each thing. The search starts where the system enters the
file and reads each relocated field to see where its target must be. Nothing here has to be
right: `PeLinkMeaningCheck` checks the outcome. -/
namespace PeLink.Meaning
open CoreLink PeLink.Link Relr
open Std

structure Search where
  im : Image := {}
  todo : List Thing := []
  /-- The first thing found at two addresses, or that is not where it should be. -/
  conflict : Option String := none
  deriving Inhabited

namespace Find
variable (l : Link) (x : Output)

/-- What to call a thing in a message. -/
def describe : Thing → String
  | .part f n => match l.object? f with
    | some o => s!"{o.path}({((o.sections[n]?).map (·.name)).getD "?"}#{n})"
    | none => s!"section {n} of file {f}"
  | .slot f n => match l.slotOf f n with
    | some (library,source) => s!"the import slot of {library} {repr source}"
    | none => s!"import slot {n} of file {f}"
  | .jump f => match l.slotOf f 0 with
    | some (library,source) => s!"the import thunk of {library} {repr source}"
    | none => s!"import thunk of file {f}"
  | .made name => name

/-- Whether the bytes of a section that relocations leave alone are at an address. -/
def resembles (s : Section) (a : Nat) (free : List (Nat × Nat) := []) : Bool :=
  match x.mapped.region a s.size with
  | none => false
  | some r =>
    let spans := free ++ s.fixups.toList.map fun q => (q.offset,8)
    let same := fun i => spans.any (fun p => p.1 ≤ i && i < p.1+p.2) || Elf.bytes s.data i == x.mapped.byte (a+i)
    (List.range (min s.data.size 64)).all same && a+s.size ≤ r.address+r.size

/-- Whether the place `offset` of a section that seems to be at `a` is no jump that
stands for it. Of a short function, relocations can cover all bytes. -/
def stays (s : Section) (a offset : Nat) (free : List (Nat × Nat) := []) : Bool :=
  resembles x s a free && ((x.hop (a+offset)).isNone || match x.view.machine with
    | .arm64 =>
      let i := Elf.number s.data offset 4
      i &&& 0xfc000000 == 0x14000000 || i &&& 0x9f00001f == 0x90000010
    | _ => Elf.bytes s.data offset == 0xe9)

/-- A reference to the place `offset` in a thing leads to `a+offset`. An incremental
link can leave a jump there to where the function was moved. -/
def put (st : Search) (t : Thing) (a : Int) (by_ : String) (offset : Nat := 0) (whole : Bool := false) : Search :=
  if a+offset < 0 then st else
  let to := (a+offset).toNat
  let moved : Option ((Nat × Nat × Nat) × Int) := match t with
    | .part f n => if !whole && (l.section? f n).any fun s => s.flags &&& 0x20000000 != 0 then (x.hop to).map fun c => ((f,n,offset),(c : Int)-offset) else none
    | _ => none
  let wrong := fun (st : Search) (s : String) => if st.conflict.isSome then st else {st with conflict := some s}
  match st.im.place[t]? with
  | some b =>
    if a == b then st else match moved with
      | some (k,c) => if c == b then {st with im.routes := st.im.routes.insertIfNew k to} else wrong st s!"{describe l t} is at both {b} and {c} (from {by_})"
      | none => wrong st s!"{describe l t} is at both {b} and {a} (from {by_})"
  | none =>
    let place := fun (a : Int) => {st with im.place := st.im.place.insert t a.toNat, todo := t :: st.todo}
    match t with
    | .part f n => match l.section? f n with
      | some s =>
        if 0 ≤ a && (s.size == 0 || (l.pointer? f n).isSome || stays x s a.toNat offset (l.completed f n s)) then place a else
          match moved with
          | some (k,c) => if c < 0 then st else let st := place c; {st with im.routes := st.im.routes.insert k to}
          | none => if a < 0 then st else wrong (place a) s!"{describe l t} is not at {a} (from {by_})"
      | none => st
    | _ => if a < 0 then st else place a

/-- Put what a name stands for at an address. -/
def putName (st : Search) (name : String) (a : Nat) : Search :=
  match l.named name with
  | .ok (.place t offset) => put l x st t ((a : Int)-offset) name offset
  | _ => st

/-- Where offsets into thread-local data in the section `name` count from. Without a directory for it, only its section says so. GNU ld has `.tls.NAME`
in a section of its own. -/
def locals (name : String) : Option Nat :=
  let region := (x.view.regions.find? (·.name == ownName l.options.job name)).map (·.address)
  if ownName l.options.job name == ".tls" then x.view.tls.map (·.start) <|> region else region

/-- S + A as a field gives it. Fields of ARM64 can need another one for that. -/
def solve (start : Option Nat) (a : Nat) (fields : List (Fixup × Reloc.Rule)) (old : Fixup × Reloc.Rule → Int) (q : Fixup × Reloc.Rule) : Option Int := do
  let p := a+q.1.offset
  let w ← x.number? p q.2.field.width
  let v := q.2.field.read w
  let base : Int := x.view.base
  let narrow : Int → Int := fun v => if x.view.machine = .i386 then v % (2^32 : Nat) else v
  let whole := match q.2.field with
    | .bytes n _ => ((w % 2^(8*n) : Nat) : Int)
    | _ => v
  match q.2.formula with
  | .address => some (whole-base)
  | .rva => some whole
  | .offset => some whole
  | .relative n => some (narrow (v+p+n))
  | .page =>
    let low ← fields.find? fun r => r.2.formula = .pageOffset && r.1.target == q.1.target && old r % 4096 == old q % 4096
    let u ← x.number? (a+low.1.offset) 4
    some (((p : Int)/4096+v)*4096+low.2.field.read u)
  -- Programs only need the offsets of thread-local storage.
  | .sectionOffset => start.map fun a => a+whole
  | .sectionLow =>
    let high ← fields.find? fun r => r.2.formula = .sectionHigh && r.1.target == q.1.target
    let u ← x.number? (a+high.1.offset) 4
    start.map fun a => a+high.2.field.read u*4096+v
  | _ => none

/-- Follow the fields of a part. -/
def fields (st : Search) (f n : Nat) : Search := Id.run do
  let some s := l.section? f n | return st
  let some a := st.im.at (.part f n) | return st
  if s.size == 0 then return st
  if let some slot := l.pointer? f n then
    -- The pointer may be the import slot itself.
    if x.imports.contains a then return put l x st slot a "a pointer to imported data"
  let rules := s.fixups.toList.filterMap fun q => ((l.rule? q).toOption.join).map (q,·)
  let old := fun (q : Fixup × Reloc.Rule) => q.2.field.read (Elf.number s.data q.1.offset q.2.field.width)+q.1.addend
  let mut st := st
  for q in rules do
    -- The linker fills these in for itself. `Handled` says what is on the list.
    if l.lists f q.1 then continue
    let name : Option String := match l.referent f q.1.target with
      | .ok (.place (.part g m) _) => ((l.section? g m).map (·.name)).filter (·.startsWith ".tls")
      | _ => none
    if [.sectionOffset,.sectionLow].contains q.2.formula && name.isNone then continue
    let some to := solve x (name.bind (locals l x)) a rules old q | continue
    let to := to-old q
    let source := s!"{describe l (.part f n)}+{q.1.offset}"
    match l.referent f q.1.target with
    | .ok (.place t offset) =>
      -- A branch on ARM64 can go through a jump.
      let there := match st.im.place[t]?, t with
        | some b, _ => (b : Int) == to-offset
        | none, .part g m => 0 ≤ to-offset && (l.section? g m).any fun s => stays x s (to-offset).toNat offset
        | none, _ => false
      let to := if q.2.field == .branch26 && 0 ≤ to && !there then ((x.hop to.toNat).map Int.ofNat).getD to else to
      st := put l x st t (to-offset) source offset (l.whole f q.1.target)
    | .ok (.imported t) => st := put l x st t to source
    | _ => pure ()
  return st

/-- Exception rows by the function that they describe: the file, and the offset of the unwind record's address in its section. -/
def rowsOf : HashMap (Nat × Nat) (List (Nat × Nat × Nat × Nat)) := Id.run do
  let mut out := {}
  if l.options.machine = .i386 then return out
  let size := if l.options.machine = .arm64 then 8 else 12
  for f in List.range l.resolved.files.size do
    let some o := l.object? f | continue
    for n in List.range o.sections.size do
      let some s := o.sections[n]? | continue
      if !isRows l.options.job s.name || l.resolved.discarded f o n then continue
      let mut data : HashMap Nat Fixup := {}
      for q in s.fixups do data := data.insert q.offset q
      for i in List.range (s.data.size/size) do
        let some q := data[size*i]? | continue
        let some u := data[size*(i+1)-4]? | continue
        let .ok (.place (.part g k) start) := l.referent f q.target | continue
        let start := start+Elf.number s.data (size*i) 4
        out := out.insert (g,k) ((f,u.target,Elf.number s.data (size*(i+1)-4) 4,start) :: out.getD (g,k) [])
  return out

/-- Follow the exception rows of a function to their unwind records. -/
def rows (known : HashMap (Nat × Nat) (List (Nat × Nat × Nat × Nat))) (output : HashMap Nat Unwind) (st : Search) (f n : Nat) : Search := Id.run do
  let some a := st.im.at (.part f n) | return st
  let mut st := st
  for (g,target,extra,start) in known.getD (f,n) [] do
    let some u := output[a+start]? | continue
    match l.referent g target with
    | .ok (.place t offset) => st := put l x st t ((u.data : Int)-extra-offset) s!"the exception row of {describe l (.part f n)}" offset
    | _ => pure ()
  return st

/-- Whether memory is zero. -/
def blank (a n : Nat) : Bool := (List.range n).all fun i => x.mapped.byte (a+i) == 0

def full (s : Section) : Bool := s.data.data.any (· != 0) || !s.fixups.isEmpty

/-- Whether section `n` of file `f` seems to be at `a`, with something in each relocated field. -/
def fits (f n : Nat) (s : Section) (a : Nat) : Bool :=
  resembles x s a (l.completed f n s) && s.fixups.all fun q => !blank x (a+q.offset) (min 4 (s.size-q.offset))

/-- Place the members of a table that may be in any order, each at the first free address that fits. -/
def scatter (st : Search) (name : String) (ms : List Member) : Search := Id.run do
  let some first := ms.findSome? fun m => st.im.place[Thing.part m.file m.number]? | return st
  let some r := x.mapped.region first 0 | return st
  let mut used := ms.filterMap fun m => (st.im.place[Thing.part m.file m.number]?).map (·,m.section_.size)
  let mut st := st
  for m in ms do
    let t := Thing.part m.file m.number
    if (st.im.place[t]?).isSome then continue
    let align := l.align m.section_
    let mut a := up align r.address
    while a+m.section_.size ≤ r.address+r.size do
      if !used.any (fun u => a < u.1+u.2 && u.1 < a+m.section_.size) && fits l x m.file m.number m.section_ a then
        st := put l x st t a s!"the table {name}"
        used := (a,m.section_.size) :: used
        break
      a := a+align
  return st

/-- Place a member of a table of which nothing else is known. LLD has a section of its own for those with other attributes. -/
def seek (st : Search) (name : String) (ms : List Member) : Search := Id.run do
  let some m := ms.find? (·.needed) | return st
  let align := l.align m.section_
  for r in x.mapped.regions do
    if !allows (l.flags m.section_) r then continue
    let mut a := up align r.address
    while a+m.section_.size ≤ r.address+r.size do
      if fits l x m.file m.number m.section_ a then return put l x st (.part m.file m.number) a s!"the table {name}"
      a := a+align
  return st

/-- Place what follows a known member of a table, then what comes before one. One that doesn't have to be there is left out if it doesn't fit. -/
def neighbors (st : Search) (name : String) (ms : List Member) : Search := Id.run do
  if l.loose name then return scatter l x st name ms
  let ms := (ms.mergeSort fun p q => l.sorted p q || !l.sorted q p).toArray
  let mut st := st
  let mut last : Option Nat := none
  for m in ms do
    let t := Thing.part m.file m.number
    match st.im.place[t]?, last with
    | some a, _ => last := some (a+m.section_.size)
    | none, some b =>
      let mut a := up (l.align m.section_) b
      if l.spaced name && full m.section_ then
        for _ in [0:65536] do
          if !fits l x m.file m.number m.section_ a && blank x a (l.align m.section_) then a := a+l.align m.section_ else break
      if !m.needed && !fits l x m.file m.number m.section_ a then continue
      st := put l x st t a s!"the table {name}"
      last := some (a+m.section_.size)
    | none, none => pure ()
  last := none
  for m in ms.reverse do
    let t := Thing.part m.file m.number
    match st.im.place[t]?, last with
    | some a, _ => last := some a
    | none, some b =>
      let align := l.align m.section_
      let mut a := (b-m.section_.size)/align*align
      if l.spaced name && full m.section_ then
        let tail := min align m.section_.size
        for _ in [0:65536] do
          if !fits l x m.file m.number m.section_ a && a > align && blank x (a+m.section_.size-tail) tail then a := a-align else break
      if !m.needed && !fits l x m.file m.number m.section_ a then continue
      st := put l x st t a s!"the table {name}"
      last := some a
    | none, none => pure ()
  return st

/-- Follow one thing. -/
def step (known : HashMap (Nat × Nat) (List (Nat × Nat × Nat × Nat))) (output : HashMap Nat Unwind) (st : Search) (t : Thing) : Search :=
  match t with
  | .part f n => rows l x known output (fields l x st f n) f n
  | .jump f => match (st.im.at t).bind x.through with
    | some slot => put l x st (.slot f 0) slot (describe l t)
    | none => st
  | .slot _ _ => match (st.im.at t).bind x.late with
    | some (_,helper) => putName l x st l.options.helper helper
    | none => st
  | .made _ => st

def run (known : HashMap (Nat × Nat) (List (Nat × Nat × Nat × Nat))) (output : HashMap Nat Unwind) : Nat → Search → Search
  | 0, st => st
  | fuel+1, st => match st.todo with
    | t :: rest => run known output fuel (step l x known output {st with todo := rest} t)
    | [] =>
      -- GNU ld has executable and discardable sections in tables too, if it keeps them.
      let maybe := fun (t : Thing) => l.options.bfd && match t with
        | .part f n => (l.section? f n).any fun s => s.discardable || s.flags &&& 0x20000000 != 0
        | _ => false
      let next := (l.tablesOf fun t => (st.im.at t).isSome || maybe t).fold (init := st) fun st name ms =>
        if !ms.any fun m => st.im.place.contains (.part m.file m.number) then st else
        (ms.map fun m => l.kind name m.section_).eraseDups.foldl (init := st) fun st kind =>
          let ms := ms.filter fun m => l.kind name m.section_ == kind
          if ms.any fun m => st.im.place.contains (.part m.file m.number) then neighbors l x st name ms else seek l x st name ms
      if next.todo.isEmpty then st else run known output fuel next

end Find

def find (l : Link) (x : Output) : Search :=
  let start := match l.entry, x.view.entry with
    | some name, some a => Find.putName l x {} name a
    | _, _ => {}
  let start := [(9,l.threads),(10,l.config)].foldl (init := start) fun st (i,name) =>
    if (x.view.directory i).1 = 0 then st else Find.putName l x st name (x.view.directory i).1
  let named : HashMap String Export := .ofList (x.view.exports.toList.flatMap fun e => e.names.map (·,e))
  -- GNU ld makes up numbers for the others without a name, in the order of the names that they would have.
  let numbers := l.asked.filterMap (·.ordinal)
  let free := (x.view.exports.toList.filter fun e => e.names.isEmpty && !numbers.contains e.ordinal).mergeSort fun a b => a.ordinal ≤ b.ordinal
  let made := (l.asked.filter fun a => a.nameless && a.ordinal.isNone).mergeSort fun a b => decide (a.name ≤ b.name)
  let unnamed : HashMap String Export := .ofList ((made.map (·.name)).zip free)
  let start := l.asked.foldl (init := start) fun st a =>
    match a.target, (if !a.nameless then named[a.name]? else if a.ordinal.isNone then unnamed[a.name]? else
      x.view.exports.find? fun e => a.ordinal == some e.ordinal) with
    | .inr name, some e => match e.target with
      | .address b => Find.putName l x st name b
      | .forward _ => st
    | _, _ => st
  let things := l.resolved.files.foldl (init := 1000) fun n => fun | .object o => n+o.sections.size | .import _ => n+2
  let output : HashMap Nat Unwind := .ofList (x.view.unwind.toList.map fun u => (u.start,u))
  let st := Find.run l x (Find.rowsOf l) output (2*things) start
  let m := l.options.machine
  match st.im.place[Thing.made (m.decorate listStart)]?, st.im.place[Thing.made (m.decorate listEnd)]? with
  | some a, some b => {st with im.corrections := (x.corrections a b).getD []}
  | _, _ => st

end PeLink.Meaning
