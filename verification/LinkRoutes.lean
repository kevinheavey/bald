import LinkSchedule

/-!
The calls that Bald's ELF driver makes for a fresh static link, and what
they compute together.

`Calls` has one function for each Rust function that does the work of a
stage. `Stage` puts them in the order of the roadmap, where each stage
starts from the finished results of the earlier ones. The driver mixes them:
it marks live sections before it has bound every name, scans relocations
while it places sections, lays the image out several times and lets
several threads write the file. `result` proves that it still gives what the
stages give one after the other.
-/
namespace LinkRoutes

/-- The calls, named after the stage that they belong to where one call does most of it. -/
inductive Call where
  /-- `expand_inputs`: open the files of the command. -/
  | openInputs
  /-- `prepare_raw` or `prepare_loaded`: choose the archive members. -/
  | select
  /-- The parsed objects, in their final order. -/
  | parse
  | comdat
  /-- `resolve_phase1`: the definitions of each name. -/
  | globals
  /-- `bald_gc_pre`: the edges between sections. -/
  | edges
  /-- `resolve_mid`: the winners among the objects. -/
  | winners
  /-- `resolve_finish` and the policies after it. -/
  | bind
  /-- `gc_early` and `gc_drain`: mark before `bind` has finished. -/
  | markEarly | drain
  /-- `gc_finish` completes these marks. `collect_after_resolve` starts from nothing. -/
  | finishMarks | collect
  /-- Without collection, everything that no COMDAT group lost is live. -/
  | keepAll
  | classify
  /-- `bin_core` while names are still bound, which needs no collection. -/
  | binEarly
  /-- `diagnose_live_undefined`. -/
  | undefined
  /-- The layout takes over the result of `binEarly`. -/
  | takeBin
  | bin
  | references
  | scan
  | place
  | shape
  | frames
  | assign
  /-- Lay out again, with what the last round found. -/
  | again
  /-- No further round is needed. -/
  | settled
  | extent
  /-- The threads that write the file. -/
  | contents | dynamic | unwind | tables | headers
  | identify
  deriving DecidableEq, Repr

namespace Call

/-- Some calls supply the same result as another one. -/
def slot : Call → Nat
  | .openInputs => 0 | .select => 1 | .parse => 2 | .comdat => 3 | .globals => 4 | .edges => 5 | .winners => 6
  | .bind => 7 | .markEarly => 8 | .drain => 9 | .finishMarks | .collect | .keepAll => 10 | .classify => 11
  | .binEarly => 12 | .undefined => 13 | .takeBin | .bin => 14 | .references => 15 | .scan => 16 | .place => 17
  | .shape => 18 | .frames => 19 | .assign => 20 | .again => 21 | .settled => 22 | .extent => 23 | .contents => 24
  | .dynamic => 25 | .unwind => 26 | .tables => 27 | .headers => 28 | .identify => 29

/-- The calls whose results this one takes, and any others that have to come
first. `possible` proves that nothing is missing here. -/
def after : Call → List Call
  | .openInputs => []
  | .select => [.openInputs]
  | .parse => [.select]
  | .comdat | .globals | .edges => [.openInputs,.parse]
  | .winners => [.openInputs,.parse,.comdat,.globals]
  | .bind => [.openInputs,.parse,.comdat,.winners]
  | .markEarly => [.openInputs,.parse,.comdat,.winners,.edges]
  | .drain => [.parse,.markEarly]
  | .finishMarks => [.openInputs,.parse,.comdat,.bind,.drain]
  | .collect => [.openInputs,.parse,.comdat,.bind,.edges]
  | .keepAll => [.openInputs,.comdat,.bind]
  | .classify => [.openInputs,.parse,.comdat]
  | .binEarly => [.openInputs,.parse,.comdat,.classify]
  | .undefined => [.openInputs,.parse,.bind,.collect]
  | .takeBin => [.binEarly,.undefined]
  | .bin => [.openInputs,.parse,.classify,.collect,.undefined]
  | .references => [.openInputs,.parse,.bind,.undefined]
  | .scan => [.openInputs,.parse,.bind,.bin,.references]
  | .place => [.openInputs,.parse,.bind,.bin]
  | .shape => [.openInputs,.parse,.bind,.place,.scan]
  | .frames => [.openInputs,.parse,.bind,.shape]
  | .assign => [.openInputs,.parse,.bind,.frames]
  | .again | .settled => [.openInputs,.parse,.bind,.assign]
  | .extent => [.openInputs,.parse,.bind,.frames,.assign,.settled]
  | .contents | .dynamic | .unwind | .tables | .headers => [.openInputs,.parse,.bind,.frames,.assign,.extent]
  | .identify => [.openInputs,.extent,.contents,.dynamic,.unwind,.tables,.headers]

/-- The driver tests a condition before it makes these calls. -/
def tested : List Call := [.edges,.markEarly,.keepAll,.binEarly,.again,.settled]

def set (cs : List Call) : Nat := cs.foldl (fun n c => n ||| 1 <<< c.slot) 0

/-- What a new round of layout replaces. -/
def round : List Call := [.binEarly,.bin,.references,.scan,.place,.shape,.frames,.assign]

def rules : LinkSchedule.Rules Call where
  bit := slot
  needs c := set (after c)
  resets | .again => set round | _ => 0

end Call

/-- The bytes that a thread writes. -/
abbrev Stores := List (Nat × UInt8)

def store (b : ByteArray) (w : Nat × UInt8) : ByteArray := ⟨b.data.setIfInBounds w.1 w.2⟩
def write (b : ByteArray) (ws : Stores) : ByteArray := ws.foldl store b
def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

/-- One thread writes the input sections and also the notes that Bald makes
itself. The claims count these notes to the headers. -/
structure Content where
  inputs : Stores
  notes : Stores

/-- The types of the results that pass between the calls. -/
structure Types where
  (Files Args Settings Inputs Raw Object Dropped Shards Edges Winners Binding Marks Classes Bin References Slots
    Placed Shape Sections Addresses Hints : Type)

variable (T : Types)

/-- The Rust functions. A result of none is an error. The settings hold every option. -/
structure Calls where
  openInputs : T.Files → T.Args → Option (T.Settings × T.Inputs)
  select : T.Files → T.Settings → T.Inputs → Option (List T.Raw)
  parse : T.Raw → Option T.Object
  comdat : T.Settings → List T.Object → Option T.Dropped
  globals : T.Settings → List T.Object → Option T.Shards
  edges : T.Settings → List T.Object → Option T.Edges
  winners : T.Settings → List T.Object → T.Dropped → T.Shards → T.Winners
  bind : T.Settings → List T.Object → T.Dropped → T.Winners → Option T.Binding
  /-- Whether the driver marks while it binds. -/
  overlaps : T.Settings → List T.Object → T.Winners → Bool
  markEarly : T.Settings → List T.Object → T.Dropped → T.Winners → T.Edges → T.Marks
  drain : List T.Object → T.Marks → T.Marks
  finishMarks : T.Settings → List T.Object → T.Dropped → T.Binding → T.Marks → Option (Nat → Nat → Bool)
  collect : T.Settings → List T.Object → T.Dropped → T.Binding → T.Edges → Option (Nat → Nat → Bool)
  /-- `--gc-sections`. -/
  collects : T.Settings → Bool
  kept : T.Dropped → Nat → Nat → Bool
  classify : T.Settings → List T.Object → T.Dropped → Option T.Classes
  undefined : T.Settings → List T.Object → T.Binding → (Nat → Nat → Bool) → Option Unit
  /-- `bin_core`. In a later round it computes the classes again. -/
  bin : T.Settings → List T.Object → T.Classes → (Nat → Nat → Bool) → Option T.Bin
  references : T.Settings → List T.Object → T.Binding → T.Hints → Option T.References
  scan : T.Settings → List T.Object → T.Binding → T.Bin → T.References → T.Hints → Option T.Slots
  place : T.Settings → List T.Object → T.Binding → T.Bin → T.Hints → Option T.Placed
  shape : T.Settings → List T.Object → T.Binding → T.Placed → T.Slots → T.Hints → Option T.Shape
  frames : T.Settings → List T.Object → T.Binding → T.Shape → T.Hints → Option T.Shape
  assign : T.Settings → List T.Object → T.Binding → T.Shape → T.Hints → Option T.Addresses
  first : T.Hints
  /-- What the next round has to know, or none if this one is final. -/
  next : T.Settings → List T.Object → T.Binding → T.Hints → T.Addresses → Option T.Hints
  /-- What the claims say about a layout. -/
  count : T.Slots → Nat
  sizes : T.Shape → List Nat
  sections : T.Shape → T.Sections
  extent : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Nat
  contents : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Content
  dynamic : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Stores
  unwind : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Stores
  tables : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Stores
  headers : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option Stores
  identify : T.Settings → ByteArray → Option ByteArray

variable {T} (c : Calls T)

/-- What the first stages find out. -/
structure Program (T : Types) where
  settings : T.Settings
  files : List T.Object
  binding : T.Binding
  live : Nat → Nat → Bool

/-! ## The stages, one after the other -/
namespace Stage

def bind (x : T.Settings) (us : List T.Object) : Option T.Binding := do
  let d ← c.comdat x us
  let s ← c.globals x us
  c.bind x us d (c.winners x us d s)

def live (x : T.Settings) (us : List T.Object) (b : T.Binding) : Option (Nat → Nat → Bool) := do
  let d ← c.comdat x us
  if c.collects x then c.collect x us d b (← c.edges x us) else return c.kept d

def bin (p : Program T) : Option T.Bin := do
  let d ← c.comdat p.settings p.files
  c.bin p.settings p.files (← c.classify p.settings p.files d) p.live

/-- One round of layout. -/
def slots (p : Program T) (h : T.Hints) : Option T.Slots := do
  let b ← bin c p
  let r ← c.references p.settings p.files p.binding h
  c.scan p.settings p.files p.binding b r h

def placed (p : Program T) (h : T.Hints) : Option T.Placed := do
  c.place p.settings p.files p.binding (← bin c p) h

def shape (p : Program T) (h : T.Hints) : Option T.Shape := do
  let b ← placed c p h
  c.shape p.settings p.files p.binding b (← slots c p h) h

def frames (p : Program T) (h : T.Hints) : Option T.Shape := do
  c.frames p.settings p.files p.binding (← shape c p h) h

def addresses (p : Program T) (h : T.Hints) : Option T.Addresses := do
  c.assign p.settings p.files p.binding (← frames c p h) h

/-- The rounds that the driver goes through. -/
inductive Round (p : Program T) : T.Hints → Prop where
  | first : Round p c.first
  | next {h a k} : Round p h → addresses c p h = some a → c.next p.settings p.files p.binding h a = some k → Round p k

/-- The last round, which succeeds or fails. -/
def Last (p : Program T) (h : T.Hints) : Prop :=
  Round c p h ∧ ∀ a, addresses c p h = some a → c.next p.settings p.files p.binding h a = none

open Classical in
noncomputable def last (p : Program T) : T.Hints := if e : ∃ h, Last c p h then e.choose else c.first

noncomputable def scan (p : Program T) : Option Nat := do
  c.undefined p.settings p.files p.binding p.live
  return c.count (← slots c p (last c p))

noncomputable def unwind (p : Program T) : Option (List Nat) := (frames c p (last c p)).map c.sizes
noncomputable def arrange (p : Program T) : Option T.Sections := (frames c p (last c p)).map c.sections
noncomputable def assign (p : Program T) : Option T.Addresses := addresses c p (last c p)

def extent (p : Program T) (o : T.Sections) (a : T.Addresses) : Option Nat :=
  c.extent p.settings p.files p.binding o a

def apply (p : Program T) (o : T.Sections) (a : T.Addresses) (old : ByteArray) : Option ByteArray := do
  let one ← c.contents p.settings p.files p.binding o a
  let two ← c.dynamic p.settings p.files p.binding o a
  return write (write old one.inputs) two

def rewrite (p : Program T) (o : T.Sections) (a : T.Addresses) (old : ByteArray) : Option ByteArray :=
  (c.unwind p.settings p.files p.binding o a).map (write old)

def headers (p : Program T) (o : T.Sections) (a : T.Addresses) (old : ByteArray) : Option ByteArray := do
  let thread ← c.contents p.settings p.files p.binding o a
  let one ← c.tables p.settings p.files p.binding o a
  let two ← c.headers p.settings p.files p.binding o a
  return write (write (write old thread.notes) one) two

def inputs (files : T.Files) (args : T.Args) : Option (Program T) := do
  let (x,xs) ← c.openInputs files args
  let raw ← c.select files x xs
  let us ← raw.mapM c.parse
  let b ← bind c x us
  let live ← live c x us b
  return ⟨x,us,b,live⟩

/-- The whole link. `BaldDriver` proves that this is `BaldStage.Stages.link`. -/
noncomputable def link (files : T.Files) (args : T.Args) : Option ByteArray := do
  let p ← inputs c files args
  let _ ← scan c p
  let _ ← unwind c p
  let o ← arrange c p
  let a ← assign c p
  let image ← apply c p o a (zeros (← extent c p o a))
  c.identify p.settings (← headers c p o a (← rewrite c p o a image))

end Stage

/-! ## The state of the driver -/

structure State (T : Types) where
  command : Option (T.Settings × T.Inputs) := none
  raw : Option (List T.Raw) := none
  objects : Option (List T.Object) := none
  dropped : Option T.Dropped := none
  shards : Option T.Shards := none
  edges : Option T.Edges := none
  winners : Option T.Winners := none
  binding : Option T.Binding := none
  early : Option T.Marks := none
  marks : Option T.Marks := none
  live : Option (Nat → Nat → Bool) := none
  classes : Option T.Classes := none
  binEarly : Option T.Bin := none
  checked : Option Unit := none
  hints : T.Hints
  bin : Option T.Bin := none
  references : Option T.References := none
  slots : Option T.Slots := none
  placed : Option T.Placed := none
  shape : Option T.Shape := none
  frames : Option T.Shape := none
  addresses : Option T.Addresses := none
  settled : Option Unit := none
  size : Option Nat := none
  contents : Option Content := none
  dynamic : Option Stores := none
  unwind : Option Stores := none
  tables : Option Stores := none
  headers : Option Stores := none
  out : Option ByteArray := none

/-- What one call does. The outer option is none if the driver cannot make
the call: a value that it passes does not exist, or it tests a condition
first that does not hold. The inner one is none if the call fails.
`mix` is the file that the threads leave together. -/
def act (mix : Nat → List Stores → ByteArray) (files : T.Files) (args : T.Args) (s : State T) :
    Call → Option (Option (State T))
  | .openInputs => some do return { s with command := some (← c.openInputs files args) }
  | .select => do
    let (x,xs) ← s.command
    return do return { s with raw := some (← c.select files x xs) }
  | .parse => do
    let raw ← s.raw
    return do return { s with objects := some (← raw.mapM c.parse) }
  | .comdat => do
    let (x,_) ← s.command
    let us ← s.objects
    return do return { s with dropped := some (← c.comdat x us) }
  | .globals => do
    let (x,_) ← s.command
    let us ← s.objects
    return do return { s with shards := some (← c.globals x us) }
  | .edges => do
    let (x,_) ← s.command
    let us ← s.objects
    guard (c.collects x)
    return do return { s with edges := some (← c.edges x us) }
  | .winners => do
    let (x,_) ← s.command
    return some { s with winners := some (c.winners x (← s.objects) (← s.dropped) (← s.shards)) }
  | .bind => do
    let (x,_) ← s.command
    let us ← s.objects
    let d ← s.dropped
    let w ← s.winners
    return do return { s with binding := some (← c.bind x us d w) }
  | .markEarly => do
    let (x,_) ← s.command
    let us ← s.objects
    let w ← s.winners
    guard (c.overlaps x us w)
    return some { s with early := some (c.markEarly x us (← s.dropped) w (← s.edges)) }
  | .drain => do return some { s with marks := some (c.drain (← s.objects) (← s.early)) }
  | .finishMarks => do
    let (x,_) ← s.command
    let us ← s.objects
    let d ← s.dropped
    let b ← s.binding
    let m ← s.marks
    return do return { s with live := some (← c.finishMarks x us d b m) }
  | .collect => do
    let (x,_) ← s.command
    let us ← s.objects
    let d ← s.dropped
    let b ← s.binding
    let e ← s.edges
    return do return { s with live := some (← c.collect x us d b e) }
  | .keepAll => do
    let (x,_) ← s.command
    let _ ← s.binding
    guard (!c.collects x)
    return some { s with live := some (c.kept (← s.dropped)) }
  | .classify => do
    let (x,_) ← s.command
    let us ← s.objects
    let d ← s.dropped
    return do return { s with classes := some (← c.classify x us d) }
  | .binEarly => do
    let (x,_) ← s.command
    let us ← s.objects
    let d ← s.dropped
    let k ← s.classes
    guard (!c.collects x)
    return do return { s with binEarly := some (← c.bin x us k (c.kept d)) }
  | .undefined => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let l ← s.live
    return do return { s with checked := some (← c.undefined x us b l) }
  | .takeBin => do
    let _ ← s.checked
    return some { s with bin := some (← s.binEarly) }
  | .bin => do
    let (x,_) ← s.command
    let us ← s.objects
    let k ← s.classes
    let l ← s.live
    return do return { s with bin := some (← c.bin x us k l) }
  | .references => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    return do return { s with references := some (← c.references x us b s.hints) }
  | .scan => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.bin
    let r ← s.references
    return do return { s with slots := some (← c.scan x us b o r s.hints) }
  | .place => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.bin
    return do return { s with placed := some (← c.place x us b o s.hints) }
  | .shape => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.placed
    let n ← s.slots
    return do return { s with shape := some (← c.shape x us b o n s.hints) }
  | .frames => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.shape
    return do return { s with frames := some (← c.frames x us b o s.hints) }
  | .assign => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    return do return { s with addresses := some (← c.assign x us b o s.hints) }
  | .again => do
    let (x,_) ← s.command
    let h ← c.next x (← s.objects) (← s.binding) s.hints (← s.addresses)
    return some { s with hints := h, binEarly := none, bin := none, references := none, slots := none,
                         placed := none, shape := none, frames := none, addresses := none }
  | .settled => do
    let (x,_) ← s.command
    guard (c.next x (← s.objects) (← s.binding) s.hints (← s.addresses)).isNone
    return some { s with settled := some () }
  | .extent => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.settled
    return do return { s with size := some (← c.extent x us b (c.sections o) a) }
  | .contents => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.size
    return do return { s with contents := some (← c.contents x us b (c.sections o) a) }
  | .dynamic => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.size
    return do return { s with dynamic := some (← c.dynamic x us b (c.sections o) a) }
  | .unwind => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.size
    return do return { s with unwind := some (← c.unwind x us b (c.sections o) a) }
  | .tables => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.size
    return do return { s with tables := some (← c.tables x us b (c.sections o) a) }
  | .headers => do
    let (x,_) ← s.command
    let us ← s.objects
    let b ← s.binding
    let o ← s.frames
    let a ← s.addresses
    let _ ← s.size
    return do return { s with headers := some (← c.headers x us b (c.sections o) a) }
  | .identify => do
    let (x,_) ← s.command
    let n ← s.size
    let one ← s.contents
    let two ← s.dynamic
    let three ← s.unwind
    let four ← s.tables
    let five ← s.headers
    return do return { s with out := some (← c.identify x (mix n [one.inputs ++ one.notes,two,three,four,five])) }


/-- The result of this call exists. -/
def State.holds (s : State T) : Call → Bool
  | .openInputs => s.command.isSome | .select => s.raw.isSome | .parse => s.objects.isSome | .comdat => s.dropped.isSome
  | .globals => s.shards.isSome | .edges => s.edges.isSome | .winners => s.winners.isSome | .bind => s.binding.isSome
  | .markEarly => s.early.isSome | .drain => s.marks.isSome | .finishMarks | .collect | .keepAll => s.live.isSome
  | .classify => s.classes.isSome | .binEarly => s.binEarly.isSome | .undefined => s.checked.isSome
  | .takeBin | .bin => s.bin.isSome | .references => s.references.isSome | .scan => s.slots.isSome | .place => s.placed.isSome
  | .shape => s.shape.isSome | .frames => s.frames.isSome | .assign => s.addresses.isSome | .again => true
  | .settled => s.settled.isSome | .extent => s.size.isSome | .contents => s.contents.isSome | .dynamic => s.dynamic.isSome
  | .unwind => s.unwind.isSome | .tables => s.tables.isSome | .headers => s.headers.isSome | .identify => s.out.isSome

/-- If the needed results exist, only a test can stop the driver from making a call. -/
theorem act_possible {mix : Nat → List Stores → ByteArray} {files : T.Files} {args : T.Args} {s : State T} {call : Call}
    (ready : ∀ d ∈ call.after, s.holds d = true) : (act c mix files args s call).isSome ∨ call ∈ Call.tested := by
  cases call <;> first | (right; decide) | left
  case openInputs => rfl
  all_goals
    revert ready
    simp only [Call.after,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,State.holds,
      Option.isSome_iff_exists,and_imp,forall_exists_index]
    intros
    simp only [act, *, Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.some.injEq,exists_eq']

/-! ## The state holds what the stages compute -/

variable (files : T.Files) (args : T.Args)

/-- The threads write different bytes. -/
def Apart (ws : List Stores) : Prop := ws.Pairwise fun a b => ∀ x ∈ a, ∀ y ∈ b, x.1 ≠ y.1

/-- What the order of the stages needs from the Rust functions. -/
structure Faithful : Prop where
  /-- Where the driver marks early, the names that it binds later change no mark. -/
  overlap : ∀ x xs raw us d s e b, c.openInputs files args = some (x,xs) → c.select files x xs = some raw →
    raw.mapM c.parse = some us → c.comdat x us = some d → c.globals x us = some s → c.edges x us = some e →
    c.overlaps x us (c.winners x us d s) = true → c.bind x us d (c.winners x us d s) = some b →
    c.finishMarks x us d b (c.drain us (c.markEarly x us d (c.winners x us d s) e)) = c.collect x us d b e
  /-- No two of these write one byte of the layout that the driver ends with. Nothing is asked about other addresses, at which two sections
  may well overlap. -/
  apart : ∀ p o a one two three four five, Stage.inputs c files args = some p → Stage.arrange c p = some o → Stage.assign c p = some a →
    c.contents p.settings p.files p.binding o a = some one → c.dynamic p.settings p.files p.binding o a = some two →
    c.unwind p.settings p.files p.binding o a = some three → c.tables p.settings p.files p.binding o a = some four →
    c.headers p.settings p.files p.binding o a = some five → Apart [one.inputs,two,three,one.notes,four,five]

/-- Any way in which threads can write these bytes into a new file. -/
inductive Mixed : List Stores → Stores → Prop where
  | nil : Mixed [] []
  | cons {w ws rest all} : Mixed ws rest → LinkSchedule.Interleave w rest all → Mixed (w :: ws) all

def Threads (mix : Nat → List Stores → ByteArray) : Prop := ∀ n ws, ∃ all, Mixed ws all ∧ mix n ws = write (zeros n) all

theorem write_append (b : ByteArray) (xs ys : Stores) : write b (xs ++ ys) = write (write b xs) ys := List.foldl_append

theorem store_comm (b : ByteArray) {x y : Nat × UInt8} (ne : x.1 ≠ y.1) :
    store (store b x) y = store (store b y) x := by
  unfold store
  congr 1
  exact Array.setIfInBounds_comm _ _ ne

theorem write_store (b : ByteArray) (y : Nat × UInt8) {xs : Stores} (free : ∀ x ∈ xs, x.1 ≠ y.1) :
    write (store b y) xs = store (write b xs) y := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    show write (store (store b y) x) xs = store (write (store b x) xs) y
    rw [store_comm b (free x List.mem_cons_self).symm]
    exact ih _ fun z mem => free z (List.mem_cons_of_mem _ mem)

theorem write_interleave (b : ByteArray) {xs ys zs : Stores} (mix : LinkSchedule.Interleave xs ys zs)
    (free : ∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) : write b zs = write (write b xs) ys := by
  induction mix generalizing b with
  | nil => rfl
  | left _ ih => exact ih _ fun x mem => free x (List.mem_cons_of_mem _ mem)
  | @right y xs ys zs _ ih =>
    show write (store b y) zs = write (store (write b xs) y) ys
    rw [ih _ fun x mem z hz => free x mem z (List.mem_cons_of_mem _ hz),
      write_store b y fun x mem => free x mem y List.mem_cons_self]

theorem write_comm {b : ByteArray} {xs ys : Stores} (free : ∀ x ∈ xs, ∀ y ∈ ys, x.1 ≠ y.1) :
    write (write b ys) xs = write (write b xs) ys := by
  induction ys generalizing b with
  | nil => rfl
  | cons y ys ih =>
    show write (write (store b y) ys) xs = write (store (write b xs) y) ys
    rw [ih fun x hx z hz => free x hx z (List.mem_cons_of_mem _ hz),write_store b y fun x hx => free x hx y List.mem_cons_self]

theorem together {a b two three four five : Stores} (free : Apart [a,two,three,b,four,five]) :
    Apart [a ++ b,two,three,four,five] := by
  simp only [Apart,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq] at free ⊢
  obtain ⟨⟨a2,a3,_,a4,a5⟩,⟨t3,tb,t4,t5⟩,⟨hb,h4,h5⟩,⟨b4,b5⟩,f,_⟩ := free
  have both {c : Stores} (l : ∀ x ∈ a, ∀ y ∈ c, x.1 ≠ y.1) (r : ∀ x ∈ b, ∀ y ∈ c, x.1 ≠ y.1) :
      ∀ x ∈ a ++ b, ∀ y ∈ c, x.1 ≠ y.1 := fun x mem => (List.mem_append.mp mem).elim (l x) (r x)
  exact ⟨⟨both a2 fun x hx y hy => (tb y hy x hx).symm,both a3 fun x hx y hy => (hb y hy x hx).symm,both a4 b4,both a5 b5⟩,
    ⟨t3,t4,t5⟩,⟨h4,h5⟩,f,by simp⟩

theorem mixed_mem {ws : List Stores} {all : Stores} (mix : Mixed ws all) : ∀ x ∈ all, ∃ w ∈ ws, x ∈ w := by
  induction mix with
  | nil => intro x mem; cases mem
  | cons _ inter ih =>
    intro x mem
    rcases (LinkSchedule.interleave_mem inter x).mp mem with h | h
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨w,mw,hw⟩ := ih x h
      exact ⟨w,List.mem_cons_of_mem _ mw,hw⟩

/-- Threads that write different bytes leave the file that they would leave one after the other. -/
theorem threads {ws : List Stores} {all : Stores} (mix : Mixed ws all) (free : Apart ws) (b : ByteArray) :
    write b all = ws.foldl write b := by
  induction mix generalizing b with
  | nil => rfl
  | cons rest inter ih =>
    obtain ⟨here,free⟩ := List.pairwise_cons.mp free
    rw [write_interleave b inter fun x hx y hy => by
      obtain ⟨w,mem,hw⟩ := mixed_mem rest y hy
      exact here w mem x hx y hw]
    exact ih free _

/-! ### The results that the stages compute, at one round of layout -/
namespace Ideal

def command := c.openInputs files args
def raw : Option (List T.Raw) := do let (x,xs) ← command c files args; c.select files x xs
def objects : Option (List T.Object) := do (← raw c files args).mapM c.parse
def dropped : Option T.Dropped := do let (x,_) ← command c files args; c.comdat x (← objects c files args)
def shards : Option T.Shards := do let (x,_) ← command c files args; c.globals x (← objects c files args)
def edges : Option T.Edges := do
  let (x,_) ← command c files args
  let us ← objects c files args
  if c.collects x then c.edges x us else none
def winners : Option T.Winners := do
  let (x,_) ← command c files args
  return c.winners x (← objects c files args) (← dropped c files args) (← shards c files args)
def binding : Option T.Binding := do
  let (x,_) ← command c files args
  c.bind x (← objects c files args) (← dropped c files args) (← winners c files args)
def early : Option T.Marks := do
  let (x,_) ← command c files args
  let us ← objects c files args
  let w ← winners c files args
  if c.overlaps x us w then some (c.markEarly x us (← dropped c files args) w (← edges c files args)) else none
def marks : Option T.Marks := do return c.drain (← objects c files args) (← early c files args)
def live : Option (Nat → Nat → Bool) := do
  let (x,_) ← command c files args
  let us ← objects c files args
  let d ← dropped c files args
  let b ← binding c files args
  if c.collects x then c.collect x us d b (← edges c files args) else some (c.kept d)
def classes : Option T.Classes := do
  let (x,_) ← command c files args
  c.classify x (← objects c files args) (← dropped c files args)
def binEarly : Option T.Bin := do
  let (x,_) ← command c files args
  let us ← objects c files args
  let d ← dropped c files args
  let k ← classes c files args
  if c.collects x then none else c.bin x us k (c.kept d)
def checked : Option Unit := do
  let (x,_) ← command c files args
  c.undefined x (← objects c files args) (← binding c files args) (← live c files args)
def bin : Option T.Bin := do
  let (x,_) ← command c files args
  c.bin x (← objects c files args) (← classes c files args) (← live c files args)

variable (h : T.Hints)
def references : Option T.References := do
  let (x,_) ← command c files args
  c.references x (← objects c files args) (← binding c files args) h
def slots : Option T.Slots := do
  let (x,_) ← command c files args
  c.scan x (← objects c files args) (← binding c files args) (← bin c files args) (← references c files args h) h
def placed : Option T.Placed := do
  let (x,_) ← command c files args
  c.place x (← objects c files args) (← binding c files args) (← bin c files args) h
def shape : Option T.Shape := do
  let (x,_) ← command c files args
  c.shape x (← objects c files args) (← binding c files args) (← placed c files args h) (← slots c files args h) h
def frames : Option T.Shape := do
  let (x,_) ← command c files args
  c.frames x (← objects c files args) (← binding c files args) (← shape c files args h) h
def addresses : Option T.Addresses := do
  let (x,_) ← command c files args
  c.assign x (← objects c files args) (← binding c files args) (← frames c files args h) h
def settled : Option Unit := do
  let (x,_) ← command c files args
  if (c.next x (← objects c files args) (← binding c files args) h (← addresses c files args h)).isNone then some () else none

/-- What a function of the final layout gives. -/
def final {A : Type} (f : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option A) : Option A := do
  let (x,_) ← command c files args
  let us ← objects c files args
  let b ← binding c files args
  let o ← frames c files args h
  f x us b (c.sections o) (← addresses c files args h)
def size : Option Nat := do let _ ← settled c files args h; final c files args h c.extent
def out : Option ByteArray := do
  let (x,_) ← command c files args
  let n ← size c files args h
  let one ← final c files args h c.contents
  let two ← final c files args h c.dynamic
  let three ← final c files args h c.unwind
  let four ← final c files args h c.tables
  let five ← final c files args h c.headers
  c.identify x (write (write (write (write (write (write (zeros n) one.inputs) two) three) one.notes) four) five)

/-- The state in which every call of this round has returned. -/
def state : State T where
  command := command c files args
  raw := raw c files args
  objects := objects c files args
  dropped := dropped c files args
  shards := shards c files args
  edges := edges c files args
  winners := winners c files args
  binding := binding c files args
  early := early c files args
  marks := marks c files args
  live := live c files args
  classes := classes c files args
  binEarly := binEarly c files args
  checked := checked c files args
  hints := h
  bin := bin c files args
  references := references c files args h
  slots := slots c files args h
  placed := placed c files args h
  shape := shape c files args h
  frames := frames c files args h
  addresses := addresses c files args h
  settled := settled c files args h
  size := size c files args h
  contents := final c files args h c.contents
  dynamic := final c files args h c.dynamic
  unwind := final c files args h c.unwind
  tables := final c files args h c.tables
  headers := final c files args h c.headers
  out := out c files args h

end Ideal

def Part {A : Type} (x y : Option A) : Prop := ∀ v, x = some v → y = some v

/-- Every result of one state is also in the other one. -/
structure State.Below (s t : State T) : Prop where
  command : Part s.command t.command
  raw : Part s.raw t.raw
  objects : Part s.objects t.objects
  dropped : Part s.dropped t.dropped
  shards : Part s.shards t.shards
  edges : Part s.edges t.edges
  winners : Part s.winners t.winners
  binding : Part s.binding t.binding
  early : Part s.early t.early
  marks : Part s.marks t.marks
  live : Part s.live t.live
  classes : Part s.classes t.classes
  binEarly : Part s.binEarly t.binEarly
  checked : Part s.checked t.checked
  bin : Part s.bin t.bin
  references : Part s.references t.references
  slots : Part s.slots t.slots
  placed : Part s.placed t.placed
  shape : Part s.shape t.shape
  frames : Part s.frames t.frames
  addresses : Part s.addresses t.addresses
  settled : Part s.settled t.settled
  size : Part s.size t.size
  contents : Part s.contents t.contents
  dynamic : Part s.dynamic t.dynamic
  unwind : Part s.unwind t.unwind
  tables : Part s.tables t.tables
  headers : Part s.headers t.headers
  out : Part s.out t.out

/-- The state holds what the stages compute at its round, and the write has not begun before the last one. -/
structure Agrees (s : State T) : Prop where
  below : s.Below (Ideal.state c files args s.hints)
  round : ∀ p, Stage.inputs c files args = some p → Stage.Round c p s.hints
  begun : s.settled = none → s.size = none ∧ s.contents = none ∧ s.dynamic = none ∧ s.unwind = none ∧ s.tables = none ∧
    s.headers = none ∧ s.out = none

/-- The result of this call, as the stages compute it. -/
def Ideal.fails (h : T.Hints) : Call → Prop
  | .openInputs => command c files args = none
  | .select => raw c files args = none
  | .parse => objects c files args = none
  | .comdat => dropped c files args = none
  | .globals => shards c files args = none
  | .edges => (∃ x xs, command c files args = some (x,xs) ∧ c.collects x = true) ∧ edges c files args = none
  | .bind => binding c files args = none
  | .finishMarks | .collect => live c files args = none
  | .classify => classes c files args = none
  | .binEarly => (∃ x xs, command c files args = some (x,xs) ∧ c.collects x = false) ∧ binEarly c files args = none
  | .undefined => checked c files args = none
  | .bin => bin c files args = none
  | .references => references c files args h = none
  | .scan => slots c files args h = none
  | .place => placed c files args h = none
  | .shape => shape c files args h = none
  | .frames => frames c files args h = none
  | .assign => addresses c files args h = none
  | .extent => settled c files args h = some () ∧ size c files args h = none
  | .contents => settled c files args h = some () ∧ final c files args h c.contents = none
  | .dynamic => settled c files args h = some () ∧ final c files args h c.dynamic = none
  | .unwind => settled c files args h = some () ∧ final c files args h c.unwind = none
  | .tables => settled c files args h = some () ∧ final c files args h c.tables = none
  | .headers => settled c files args h = some () ∧ final c files args h c.headers = none
  | .identify => settled c files args h = some () ∧ out c files args h = none
  | .winners | .markEarly | .drain | .keepAll | .takeBin | .again | .settled => False
section Steps
variable {c files args}
variable {mix : Nat → List Stores → ByteArray} {s s' : State T}

theorem Part.set {A : Type} {x : A} {y : Option A} (h : y = some x) : Part (some x) y := by
  intro v eq
  cases eq
  exact h
theorem Part.none {A : Type} {y : Option A} : Part none y := by intro v eq; cases eq

theorem guard_some {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
  unfold guard
  split <;> simp_all [failure]

theorem never {A : Type} {x : Option A} : (∀ a, ¬x = some a) ↔ x = none :=
  Option.eq_none_iff_forall_ne_some.symm

/-- The hints of the round with this number. -/
def At (c : Calls T) (p : Program T) : Nat → T.Hints → Prop
  | 0, h => h = c.first
  | n+1, k => ∃ h a, At c p n h ∧ Stage.addresses c p h = some a ∧ c.next p.settings p.files p.binding h a = some k

theorem at_round {p : Program T} {h : T.Hints} (round : Stage.Round c p h) : ∃ n, At c p n h := by
  induction round with
  | first => exact ⟨0,rfl⟩
  | next _ some_ more ih =>
    obtain ⟨n,ih⟩ := ih
    exact ⟨n+1,_,_,ih,some_,more⟩

theorem at_unique {p : Program T} {n : Nat} : ∀ {h k : T.Hints}, At c p n h → At c p n k → h = k := by
  induction n with
  | zero =>
    intro h k a b
    exact a.trans b.symm
  | succ n ih =>
    rintro h k ⟨x,a,one,some_,more⟩ ⟨y,b,two,some',more'⟩
    cases ih one two
    rw [some_] at some'
    cases some'
    rw [more] at more'
    cases more'
    rfl

theorem at_last {p : Program T} {h k : T.Hints} {n m : Nat} (last : Stage.Last c p h) (one : At c p n h) (two : At c p m k) :
    m ≤ n := by
  refine Nat.le_of_not_lt fun lt => ?_
  -- The round after the last one does not exist, and so no later one does.
  have none_ : ∀ d k, ¬At c p (n+1+d) k := by
    intro d
    induction d with
    | zero =>
      rintro k ⟨x,a,at_,some_,more⟩
      cases at_unique one at_
      rw [last.2 a some_] at more
      cases more
    | succ d ih =>
      rintro k ⟨x,a,at_,_⟩
      exact ih x at_
  exact none_ (m-(n+1)) k (by rwa [show n+1+(m-(n+1)) = m by omega])

theorem last_unique {p : Program T} {h k : T.Hints} (a : Stage.Last c p h) (b : Stage.Last c p k) : h = k := by
  obtain ⟨n,one⟩ := at_round a.1
  obtain ⟨m,two⟩ := at_round b.1
  cases Nat.le_antisymm (at_last a one two) (at_last b two one)
  exact at_unique one two

theorem last_eq {p : Program T} {h : T.Hints} (a : Stage.Last c p h) : Stage.last c p = h := by
  unfold Stage.last
  have e : ∃ h, Stage.Last c p h := ⟨h,a⟩
  rw [dite_eq_left e]
  exact last_unique e.choose_spec a

theorem edges_on {x xs e} (h0 : Ideal.command c files args = some (x,xs)) (h : Ideal.edges c files args = some e) :
    c.collects x = true := by
  simp only [Ideal.edges,h0,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at h
  obtain ⟨us,_,h⟩ := h
  split at h
  · assumption
  · cases h

theorem same (faith : Faithful c files args) {x xs us d b m} (h0 : Ideal.command c files args = some (x,xs))
    (h1 : Ideal.objects c files args = some us) (h2 : Ideal.dropped c files args = some d)
    (h3 : Ideal.binding c files args = some b) (h4 : Ideal.marks c files args = some m) :
    c.finishMarks x us d b m = Ideal.live c files args := by
  simp only [Ideal.marks,Ideal.early,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,h0,h1,h2,
    Option.bind_some] at h4
  obtain ⟨e,⟨w,hw,h4⟩,rfl⟩ := h4
  split at h4
  case isFalse => cases h4
  case isTrue over =>
    simp only [Option.bind_eq_some_iff,Option.some.injEq] at h4
    obtain ⟨g,hg,rfl⟩ := h4
    have on := edges_on h0 hg
    simp only [Ideal.live,h0,h1,h2,h3,hg,on,Option.bind_eq_bind,Option.bind_some,ite_true]
    simp only [Ideal.winners,h0,h1,h2,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at hw
    obtain ⟨n,hn,rfl⟩ := hw
    have open_ : c.openInputs files args = some (x,xs) := h0
    have two := h1
    simp only [Ideal.objects,Option.bind_eq_bind,Option.bind_eq_some_iff] at two
    obtain ⟨raw,hraw,parsed⟩ := two
    simp only [Ideal.raw,h0,Option.bind_eq_bind,Option.bind_some] at hraw
    simp only [Ideal.binding,Ideal.winners,h0,h1,h2,hn,Option.bind_eq_bind,Option.bind_some,Option.pure_def] at h3
    simp only [Ideal.dropped,Ideal.shards,Ideal.edges,h0,h1,on,Option.bind_eq_bind,Option.bind_some,ite_true] at h2 hn hg
    exact faith.overlap x xs raw us d n g b open_ hraw parsed h2 hn hg over h3

theorem inputs_eq : Stage.inputs c files args = (do
    let (x,_) ← Ideal.command c files args
    let us ← Ideal.objects c files args
    let b ← Ideal.binding c files args
    return ⟨x,us,b,← Ideal.live c files args⟩) := by
  unfold Stage.inputs Stage.bind Stage.live Ideal.live Ideal.binding Ideal.winners Ideal.edges Ideal.shards Ideal.dropped
    Ideal.objects Ideal.raw Ideal.command
  cases c.openInputs files args with
  | none => rfl
  | some v =>
    obtain ⟨x,xs⟩ := v
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    cases c.select files x xs with
    | none => rfl
    | some raw =>
      simp only [Option.bind_some]
      cases raw.mapM c.parse with
      | none => rfl
      | some us =>
        simp only [Option.bind_some]
        cases c.comdat x us with
        | none => rfl
        | some d =>
          simp only [Option.bind_some]
          cases c.globals x us with
          | none => rfl
          | some n =>
            simp only [Option.bind_some]
            cases c.bind x us d (c.winners x us d n) with
            | none => rfl
            | some b =>
              simp only [Option.bind_some]
              cases c.collects x <;> simp

theorem program {x xs us b l} (h0 : Ideal.command c files args = some (x,xs))
    (h1 : Ideal.objects c files args = some us) (h2 : Ideal.binding c files args = some b)
    (h3 : Ideal.live c files args = some l) : Stage.inputs c files args = some ⟨x,us,b,l⟩ := by
  rw [inputs_eq]
  simp [h0,h1,h2,h3]

theorem exists_program {A : Type} {f : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option A} {v : A}
    {h : T.Hints} (some_ : Ideal.final c files args h f = some v) : ∃ p, Stage.inputs c files args = some p := by
  simp only [Ideal.final,Option.bind_eq_bind,Option.bind_eq_some_iff] at some_
  obtain ⟨⟨x,xs⟩,h0,us,h1,b,h2,_,_,a,h3,_⟩ := some_
  simp only [Ideal.addresses,Ideal.frames,Ideal.shape,Ideal.placed,Ideal.bin,Option.bind_eq_bind,Option.bind_eq_some_iff] at h3
  obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,o,⟨_,_,_,_,_,_,l,h4,_⟩,_⟩,_⟩,_⟩,_⟩ := h3
  exact ⟨_,program h0 h1 h2 h4⟩

theorem parts {x xs us b} {p : Program T} (h0 : Ideal.command c files args = some (x,xs))
    (h1 : Ideal.objects c files args = some us) (h2 : Ideal.binding c files args = some b)
    (h : Stage.inputs c files args = some p) : p.settings = x ∧ p.files = us ∧ p.binding = b := by
  rw [inputs_eq] at h
  simp only [h0,h1,h2,Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨rfl,rfl,rfl⟩

/-- The results of a program, in the state in which every call has returned. -/
theorem known {p : Program T} (h : Stage.inputs c files args = some p) :
    (∃ xs, Ideal.command c files args = some (p.settings,xs)) ∧ Ideal.objects c files args = some p.files ∧
      Ideal.binding c files args = some p.binding ∧ Ideal.live c files args = some p.live := by
  rw [inputs_eq] at h
  simp only [Option.bind_eq_bind,Option.pure_def,Option.bind_eq_some_iff,Option.some.injEq] at h
  obtain ⟨⟨x,xs⟩,h0,us,h1,b,h2,l,h3,rfl⟩ := h
  exact ⟨⟨xs,h0⟩,h1,h2,h3⟩

variable {p : Program T} (hp : Stage.inputs c files args = some p) (h : T.Hints)
include hp
theorem bin_eq : Ideal.bin c files args = Stage.bin c p := by
  obtain ⟨⟨xs,h0⟩,h1,_,h3⟩ := known hp
  cases e : c.comdat p.settings p.files <;> simp [Ideal.bin,Ideal.classes,Ideal.dropped,Stage.bin,h0,h1,h3,e]
theorem slots_eq : Ideal.slots c files args h = Stage.slots c p h := by
  obtain ⟨⟨xs,h0⟩,h1,h2,h3⟩ := known hp
  simp [Ideal.slots,bin_eq hp,Ideal.references,Stage.slots,h0,h1,h2]
theorem placed_eq : Ideal.placed c files args h = Stage.placed c p h := by
  obtain ⟨⟨xs,h0⟩,h1,h2,h3⟩ := known hp
  simp [Ideal.placed,bin_eq hp,Stage.placed,h0,h1,h2]
theorem shape_eq : Ideal.shape c files args h = Stage.shape c p h := by
  obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
  simp [Ideal.shape,Stage.shape,h0,h1,h2,slots_eq hp,placed_eq hp]
theorem frames_eq : Ideal.frames c files args h = Stage.frames c p h := by
  obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
  simp [Ideal.frames,Stage.frames,h0,h1,h2,shape_eq hp]
theorem addresses_eq : Ideal.addresses c files args h = Stage.addresses c p h := by
  obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
  simp [Ideal.addresses,Stage.addresses,h0,h1,h2,frames_eq hp]
theorem final_eq {A : Type} (f : T.Settings → List T.Object → T.Binding → T.Sections → T.Addresses → Option A) :
    Ideal.final c files args h f = (do
      let o ← Stage.frames c p h
      f p.settings p.files p.binding (c.sections o) (← Stage.addresses c p h)) := by
  obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
  simp [Ideal.final,h0,h1,h2,frames_eq hp,addresses_eq hp]
omit hp

/-- If the driver has settled on a layout, the stages use it as well. -/
theorem settled_last {h : T.Hints} (e : Ideal.settled c files args h = some ()) :
    (∃ p, Stage.inputs c files args = some p) ∧ ∀ p, Stage.inputs c files args = some p → Stage.Round c p h → Stage.Last c p h := by
  simp only [Ideal.settled,Option.bind_eq_bind,Option.bind_eq_some_iff] at e
  obtain ⟨⟨x,xs⟩,h0,us,h1,b,h2,a,h3,e⟩ := e
  split at e
  case isFalse => cases e
  case isTrue last =>
    constructor
    · simp only [Ideal.addresses,Ideal.frames,Ideal.shape,Ideal.placed,Ideal.bin,Option.bind_eq_bind,Option.bind_eq_some_iff] at h3
      obtain ⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,_,⟨_,_,_,_,_,_,o,⟨_,_,_,_,_,_,l,h4,_⟩,_⟩,_⟩,_⟩,_⟩ := h3
      exact ⟨_,program h0 h1 h2 h4⟩
    · intro p hp round
      obtain ⟨rfl,rfl,rfl⟩ := parts h0 h1 h2 hp
      refine ⟨round,fun a' some_ => ?_⟩
      rw [← addresses_eq hp,h3] at some_
      cases some_
      exact Option.isNone_iff_eq_none.mp last

theorem begun_ {h : T.Hints} {n : Nat} (e : Ideal.size c files args h = some n) : Ideal.settled c files args h = some () := by
  cases k : Ideal.settled c files args h with
  | none => simp [Ideal.size,k] at e
  | some u => rfl

theorem mixed {mix : Nat → List Stores → ByteArray} {h : T.Hints} (faith : Faithful c files args) (threads_ : Threads mix)
    (rounds : ∀ p, Stage.inputs c files args = some p → Stage.Round c p h) (done : Ideal.settled c files args h = some ())
    {one : Content} {two three four five : Stores} {n : Nat}
    (f1 : Ideal.final c files args h c.contents = some one) (f2 : Ideal.final c files args h c.dynamic = some two)
    (f3 : Ideal.final c files args h c.unwind = some three) (f4 : Ideal.final c files args h c.tables = some four)
    (f5 : Ideal.final c files args h c.headers = some five) :
    mix n [one.inputs ++ one.notes,two,three,four,five] =
      write (write (write (write (write (write (zeros n) one.inputs) two) three) one.notes) four) five := by
  obtain ⟨all,mix_,eq⟩ := threads_ n [one.inputs ++ one.notes,two,three,four,five]
  suffices free : Apart [one.inputs,two,three,one.notes,four,five] by
    rw [eq,threads mix_ (together free)]
    simp only [List.foldl_cons,List.foldl_nil,write_append]
    simp only [Apart,List.pairwise_cons] at free
    rw [write_comm (xs := two) (ys := one.notes) (free.2.1 _ (by simp)),write_comm (xs := three) (ys := one.notes) (free.2.2.1 _ (by simp))]
  obtain ⟨p,hp⟩ : ∃ p, Stage.inputs c files args = some p := exists_program f1
  rw [final_eq hp] at f1 f2 f3 f4 f5
  cases o : Stage.frames c p h with
  | none => simp [o] at f1
  | some o' =>
    cases a : Stage.addresses c p h with
    | none => simp [o,a] at f1
    | some a' =>
      simp only [o,a,Option.bind_eq_bind,Option.bind_some] at f1 f2 f3 f4 f5
      have eq : Stage.last c p = h := last_eq ((settled_last done).2 p hp (rounds p hp))
      exact faith.apart p _ _ _ _ _ _ _ hp (by simp [Stage.arrange,eq,o]) (by simp [Stage.assign,eq,a]) f1 f2 f3 f4 f5

theorem taken {u o} (h : Ideal.checked c files args = some u) (k : Ideal.binEarly c files args = some o) :
    Ideal.bin c files args = some o := by
  simp only [Ideal.checked,Ideal.binEarly,Option.bind_eq_bind,Option.bind_eq_some_iff] at h k
  obtain ⟨⟨x,xs⟩,h0,us,h1,b,h2,l,h3,_⟩ := h
  simp only [h0,h1,Option.some.injEq,exists_eq_left'] at k
  obtain ⟨d,h4,q,h5,k⟩ := k
  split at k
  case isTrue => cases k
  case isFalse off =>
    simp only [Ideal.live,h0,h1,h2,h4,off,Option.bind_eq_bind,Option.bind_some,Bool.false_eq_true] at h3
    simp only [ite_false,Option.some.injEq] at h3
    subst h3
    simp [Ideal.bin,Ideal.live,h0,h1,h2,h4,h5,off,k]

open Ideal in
set_option linter.unusedSimpArgs false in
/-- A call that succeeds adds the result that the stages compute. -/
theorem act_agrees (faith : Faithful c files args) (threads_ : Threads mix) (ok : Agrees c files args s) {call : Call}
    (run : act c mix files args s call = some (some s')) : Agrees c files args s' := by
  obtain ⟨b,round,begun⟩ := ok
  cases call <;>
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists,guard_some] at run
  case openInputs =>
    obtain ⟨v,w,h,rfl⟩ := run
    exact ⟨{ b with command := .set h },round,begun⟩
  case edges =>
    obtain ⟨x,xs,h0,us,h1,_,on,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    exact ⟨{ b with edges := .set (by simp [Ideal.state,Ideal.edges,e0,e1,on,h]) },round,begun⟩
  case markEarly =>
    obtain ⟨x,xs,h0,us,h1,w,h2,_,on,d,h3,e,h4,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : winners c files args = some w := b.winners _ h2
    have e3 : dropped c files args = some d := b.dropped _ h3
    have e4 : edges c files args = some e := b.edges _ h4
    exact ⟨{ b with early := .set (by simp [Ideal.state,Ideal.early,e0,e1,e2,e3,e4,on]) },round,begun⟩
  case finishMarks =>
    obtain ⟨x,xs,h0,us,h1,d,h2,g,h3,m,h4,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : binding c files args = some g := b.binding _ h3
    have e4 : marks c files args = some m := b.marks _ h4
    rw [same faith e0 e1 e2 e3 e4] at h
    exact ⟨{ b with live := .set h },round,begun⟩
  case collect =>
    obtain ⟨x,xs,h0,us,h1,d,h2,g,h3,e,h4,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : binding c files args = some g := b.binding _ h3
    have e4 : edges c files args = some e := b.edges _ h4
    exact ⟨{ b with live := .set (by simp [Ideal.state,Ideal.live,e0,e1,e2,e3,e4,edges_on e0 e4,h]) },round,begun⟩
  case keepAll =>
    obtain ⟨x,xs,h0,g,h1,_,off,d,h2,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : binding c files args = some g := b.binding _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have off : c.collects x = false := by simpa using off
    obtain ⟨us,e3⟩ : ∃ us, objects c files args = some us := by
      cases e : objects c files args with
      | none => simp [Ideal.dropped,e0,e] at e2
      | some us => exact ⟨us,rfl⟩
    exact ⟨{ b with live := .set (by simp [Ideal.state,Ideal.live,e0,e1,e2,e3,off]) },round,begun⟩
  case binEarly =>
    obtain ⟨x,xs,h0,us,h1,d,h2,k,h3,_,off,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : classes c files args = some k := b.classes _ h3
    have off : c.collects x = false := by simpa using off
    exact ⟨{ b with binEarly := .set (by simp [Ideal.state,Ideal.binEarly,e0,e1,e2,e3,off,h]) },round,begun⟩
  case takeBin =>
    obtain ⟨_,h0,o,h1,rfl⟩ := run
    exact ⟨{ b with bin := .set (taken (b.checked _ h0) (b.binEarly _ h1)) },round,begun⟩
  case again =>
    obtain ⟨x,xs,h0,us,h1,g,h2,a,h3,h,more,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : binding c files args = some g := b.binding _ h2
    have e3 : addresses c files args s.hints = some a := b.addresses _ h3
    have open_ : s.settled = none := by
      cases e : s.settled with
      | none => rfl
      | some u =>
        have := b.settled _ e
        simp [Ideal.state,Ideal.settled,e0,e1,e2,e3,more] at this
    obtain ⟨n0,n1,n2,n3,n4,n5,n6⟩ := begun open_
    refine ⟨{ b with
      binEarly := .none, bin := .none, references := .none, slots := .none, placed := .none, shape := .none,
      frames := .none, addresses := .none
      settled := open_ ▸ .none, size := n0 ▸ .none, contents := n1 ▸ .none, dynamic := n2 ▸ .none
      unwind := n3 ▸ .none, tables := n4 ▸ .none, headers := n5 ▸ .none, out := n6 ▸ .none },?_,begun⟩
    intro p hp
    obtain ⟨rfl,rfl,rfl⟩ := parts e0 e1 e2 hp
    exact .next (round _ hp) (addresses_eq hp _ ▸ e3) more
  case settled =>
    obtain ⟨x,xs,h0,us,h1,g,h2,a,h3,_,last,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : binding c files args = some g := b.binding _ h2
    have e3 : addresses c files args s.hints = some a := b.addresses _ h3
    exact ⟨{ b with settled := .set (by simp [Ideal.state,Ideal.settled,e0,e1,e2,e3,Option.isNone_iff_eq_none.mp last]) },round,(nomatch ·)⟩
  case extent =>
    obtain ⟨x,xs,h0,us,h1,g,h2,o,h3,a,h4,u,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : binding c files args = some g := b.binding _ h2
    have e3 : frames c files args s.hints = some o := b.frames _ h3
    have e4 : addresses c files args s.hints = some a := b.addresses _ h4
    have e5 : settled c files args s.hints = some u := b.settled _ h5
    refine ⟨{ b with size := .set (by simp [Ideal.state,Ideal.size,Ideal.final,e0,e1,e2,e3,e4,e5,h]) },round,fun none_ => ?_⟩
    rw [show s.settled = none from none_] at h5
    cases h5
  case identify =>
    obtain ⟨x,xs,h0,n,h1,one,w1,two,w2,three,w3,four,w4,five,w5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : size c files args s.hints = some n := b.size _ h1
    have f1 : final c files args s.hints c.contents = some one := b.contents _ w1
    have f2 : final c files args s.hints c.dynamic = some two := b.dynamic _ w2
    have f3 : final c files args s.hints c.unwind = some three := b.unwind _ w3
    have f4 : final c files args s.hints c.tables = some four := b.tables _ w4
    have f5 : final c files args s.hints c.headers = some five := b.headers _ w5
    rw [mixed faith threads_ round (begun_ e1) f1 f2 f3 f4 f5] at h
    refine ⟨{ b with out := .set (by simp [Ideal.state,Ideal.out,e0,e1,f1,f2,f3,f4,f5,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h1
    cases h1
  case select =>
    obtain ⟨x,xs,h0,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    exact ⟨{ b with raw := .set (by simp [Ideal.state,Ideal.raw,e0,h]) },round,begun⟩
  case parse =>
    obtain ⟨v0,h0,v,h,rfl⟩ := run
    have e0 : raw c files args = some v0 := b.raw _ h0
    exact ⟨{ b with objects := .set (by simp [Ideal.state,Ideal.objects,e0,h]) },round,begun⟩
  case comdat =>
    obtain ⟨x,xs,h0,v1,h1,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    exact ⟨{ b with dropped := .set (by simp [Ideal.state,Ideal.dropped,e0,e1,h]) },round,begun⟩
  case globals =>
    obtain ⟨x,xs,h0,v1,h1,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    exact ⟨{ b with shards := .set (by simp [Ideal.state,Ideal.shards,e0,e1,h]) },round,begun⟩
  case winners =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : dropped c files args = some v2 := b.dropped _ h2
    have e3 : shards c files args = some v3 := b.shards _ h3
    exact ⟨{ b with winners := .set (by simp [Ideal.state,Ideal.winners,e0,e1,e2,e3]) },round,begun⟩
  case bind =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : dropped c files args = some v2 := b.dropped _ h2
    have e3 : winners c files args = some v3 := b.winners _ h3
    exact ⟨{ b with binding := .set (by simp [Ideal.state,Ideal.binding,e0,e1,e2,e3,h]) },round,begun⟩
  case drain =>
    obtain ⟨v0,h0,v1,h1,rfl⟩ := run
    have e0 : objects c files args = some v0 := b.objects _ h0
    have e1 : early c files args = some v1 := b.early _ h1
    exact ⟨{ b with marks := .set (by simp [Ideal.state,Ideal.marks,e0,e1]) },round,begun⟩
  case classify =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : dropped c files args = some v2 := b.dropped _ h2
    exact ⟨{ b with classes := .set (by simp [Ideal.state,Ideal.classes,e0,e1,e2,h]) },round,begun⟩
  case undefined =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : live c files args = some v3 := b.live _ h3
    exact ⟨{ b with checked := .set (by simp [Ideal.state,Ideal.checked,e0,e1,e2,e3,h]) },round,begun⟩
  case bin =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : classes c files args = some v2 := b.classes _ h2
    have e3 : live c files args = some v3 := b.live _ h3
    exact ⟨{ b with bin := .set (by simp [Ideal.state,Ideal.bin,e0,e1,e2,e3,h]) },round,begun⟩
  case references =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    exact ⟨{ b with references := .set (by simp [Ideal.state,Ideal.references,e0,e1,e2,h]) },round,begun⟩
  case scan =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : bin c files args = some v3 := b.bin _ h3
    have e4 : references c files args s.hints = some v4 := b.references _ h4
    exact ⟨{ b with slots := .set (by simp [Ideal.state,Ideal.slots,e0,e1,e2,e3,e4,h]) },round,begun⟩
  case place =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : bin c files args = some v3 := b.bin _ h3
    exact ⟨{ b with placed := .set (by simp [Ideal.state,Ideal.placed,e0,e1,e2,e3,h]) },round,begun⟩
  case shape =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : placed c files args s.hints = some v3 := b.placed _ h3
    have e4 : slots c files args s.hints = some v4 := b.slots _ h4
    exact ⟨{ b with shape := .set (by simp [Ideal.state,Ideal.shape,e0,e1,e2,e3,e4,h]) },round,begun⟩
  case frames =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : shape c files args s.hints = some v3 := b.shape _ h3
    exact ⟨{ b with frames := .set (by simp [Ideal.state,Ideal.frames,e0,e1,e2,e3,h]) },round,begun⟩
  case assign =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    exact ⟨{ b with addresses := .set (by simp [Ideal.state,Ideal.addresses,e0,e1,e2,e3,h]) },round,begun⟩
  case contents =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    refine ⟨{ b with contents := .set (by simp [Ideal.state,Ideal.final,e0,e1,e2,e3,e4,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h5
    cases h5
  case dynamic =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    refine ⟨{ b with dynamic := .set (by simp [Ideal.state,Ideal.final,e0,e1,e2,e3,e4,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h5
    cases h5
  case unwind =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    refine ⟨{ b with unwind := .set (by simp [Ideal.state,Ideal.final,e0,e1,e2,e3,e4,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h5
    cases h5
  case tables =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    refine ⟨{ b with tables := .set (by simp [Ideal.state,Ideal.final,e0,e1,e2,e3,e4,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h5
    cases h5
  case headers =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,v,h,rfl⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    refine ⟨{ b with headers := .set (by simp [Ideal.state,Ideal.final,e0,e1,e2,e3,e4,h]) },round,fun none_ => ?_⟩
    rw [(begun none_).1] at h5
    cases h5

open Ideal in
set_option linter.unusedSimpArgs false in
/-- If a call fails, the stages do not have its result either. -/
theorem act_fails (faith : Faithful c files args) (threads_ : Threads mix) (ok : Agrees c files args s) {call : Call}
    (run : act c mix files args s call = some none) : Ideal.fails c files args s.hints call := by
  obtain ⟨b,round,begun⟩ := ok
  cases call <;>
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists,guard_some,
      Option.bind_eq_none_iff,reduceCtorEq,and_false,exists_false,imp_false,never] at run
  case openInputs => exact run
  case edges =>
    obtain ⟨x,xs,h0,us,h1,_,on,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    exact ⟨⟨x,xs,e0,on⟩,by simpa [Ideal.edges,e0,e1,on] using h⟩
  case finishMarks =>
    obtain ⟨x,xs,h0,us,h1,d,h2,g,h3,m,h4,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : binding c files args = some g := b.binding _ h3
    have e4 : marks c files args = some m := b.marks _ h4
    rw [same faith e0 e1 e2 e3 e4] at h
    exact h
  case collect =>
    obtain ⟨x,xs,h0,us,h1,d,h2,g,h3,e,h4,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : binding c files args = some g := b.binding _ h3
    have e4 : edges c files args = some e := b.edges _ h4
    simpa [Ideal.fails,Ideal.live,e0,e1,e2,e3,e4,edges_on e0 e4] using h
  case binEarly =>
    obtain ⟨x,xs,h0,us,h1,d,h2,k,h3,_,off,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : dropped c files args = some d := b.dropped _ h2
    have e3 : classes c files args = some k := b.classes _ h3
    have off : c.collects x = false := by simpa using off
    exact ⟨⟨x,xs,e0,off⟩,by simpa [Ideal.binEarly,e0,e1,e2,e3,off] using h⟩
  case extent =>
    obtain ⟨x,xs,h0,us,h1,g,h2,o,h3,a,h4,u,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some us := b.objects _ h1
    have e2 : binding c files args = some g := b.binding _ h2
    have e3 : frames c files args s.hints = some o := b.frames _ h3
    have e4 : addresses c files args s.hints = some a := b.addresses _ h4
    have e5 : settled c files args s.hints = some u := b.settled _ h5
    exact ⟨e5,by simpa [Ideal.size,Ideal.final,e0,e1,e2,e3,e4,e5] using h⟩
  case identify =>
    obtain ⟨x,xs,h0,n,h1,one,w1,two,w2,three,w3,four,w4,five,w5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : size c files args s.hints = some n := b.size _ h1
    have f1 : final c files args s.hints c.contents = some one := b.contents _ w1
    have f2 : final c files args s.hints c.dynamic = some two := b.dynamic _ w2
    have f3 : final c files args s.hints c.unwind = some three := b.unwind _ w3
    have f4 : final c files args s.hints c.tables = some four := b.tables _ w4
    have f5 : final c files args s.hints c.headers = some five := b.headers _ w5
    rw [mixed faith threads_ round (begun_ e1) f1 f2 f3 f4 f5] at h
    exact ⟨begun_ e1,by simpa [Ideal.out,e0,e1,f1,f2,f3,f4,f5] using h⟩
  case select =>
    obtain ⟨x,xs,h0,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    simpa [Ideal.fails,Ideal.raw,e0] using h
  case parse =>
    obtain ⟨v0,h0,h⟩ := run
    have e0 : raw c files args = some v0 := b.raw _ h0
    simpa [Ideal.fails,Ideal.objects,e0] using h
  case comdat =>
    obtain ⟨x,xs,h0,v1,h1,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    simpa [Ideal.fails,Ideal.dropped,e0,e1] using h
  case globals =>
    obtain ⟨x,xs,h0,v1,h1,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    simpa [Ideal.fails,Ideal.shards,e0,e1] using h
  case bind =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : dropped c files args = some v2 := b.dropped _ h2
    have e3 : winners c files args = some v3 := b.winners _ h3
    simpa [Ideal.fails,Ideal.binding,e0,e1,e2,e3] using h
  case classify =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : dropped c files args = some v2 := b.dropped _ h2
    simpa [Ideal.fails,Ideal.classes,e0,e1,e2] using h
  case undefined =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : live c files args = some v3 := b.live _ h3
    simpa [Ideal.fails,Ideal.checked,e0,e1,e2,e3] using h
  case bin =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : classes c files args = some v2 := b.classes _ h2
    have e3 : live c files args = some v3 := b.live _ h3
    simpa [Ideal.fails,Ideal.bin,e0,e1,e2,e3] using h
  case references =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    simpa [Ideal.fails,Ideal.references,e0,e1,e2] using h
  case scan =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : bin c files args = some v3 := b.bin _ h3
    have e4 : references c files args s.hints = some v4 := b.references _ h4
    simpa [Ideal.fails,Ideal.slots,e0,e1,e2,e3,e4] using h
  case place =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : bin c files args = some v3 := b.bin _ h3
    simpa [Ideal.fails,Ideal.placed,e0,e1,e2,e3] using h
  case shape =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : placed c files args s.hints = some v3 := b.placed _ h3
    have e4 : slots c files args s.hints = some v4 := b.slots _ h4
    simpa [Ideal.fails,Ideal.shape,e0,e1,e2,e3,e4] using h
  case frames =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : shape c files args s.hints = some v3 := b.shape _ h3
    simpa [Ideal.fails,Ideal.frames,e0,e1,e2,e3] using h
  case assign =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    simpa [Ideal.fails,Ideal.addresses,e0,e1,e2,e3] using h
  case contents =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    exact ⟨begun_ e5,by simpa [Ideal.final,e0,e1,e2,e3,e4] using h⟩
  case dynamic =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    exact ⟨begun_ e5,by simpa [Ideal.final,e0,e1,e2,e3,e4] using h⟩
  case unwind =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    exact ⟨begun_ e5,by simpa [Ideal.final,e0,e1,e2,e3,e4] using h⟩
  case tables =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    exact ⟨begun_ e5,by simpa [Ideal.final,e0,e1,e2,e3,e4] using h⟩
  case headers =>
    obtain ⟨x,xs,h0,v1,h1,v2,h2,v3,h3,v4,h4,v5,h5,h⟩ := run
    have e0 : command c files args = some (x,xs) := b.command _ h0
    have e1 : objects c files args = some v1 := b.objects _ h1
    have e2 : binding c files args = some v2 := b.binding _ h2
    have e3 : frames c files args s.hints = some v3 := b.frames _ h3
    have e4 : addresses c files args s.hints = some v4 := b.addresses _ h4
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    have e5 : size c files args s.hints = some v5 := b.size _ h5
    exact ⟨begun_ e5,by simpa [Ideal.final,e0,e1,e2,e3,e4] using h⟩

theorem link_none_inputs (h : Stage.inputs c files args = none) : Stage.link c files args = none := by
  simp [Stage.link,h]

/-- A round that finds no addresses is the last one, and the stages fail there too. -/
theorem link_none_round {p : Program T} {h : T.Hints} (hp : Stage.inputs c files args = some p)
    (round : Stage.Round c p h) (bad : Stage.addresses c p h = none) : Stage.link c files args = none := by
  have eq : Stage.last c p = h := last_eq ⟨round,fun a some_ => by rw [bad] at some_; cases some_⟩
  simp only [Stage.link,hp,Stage.assign,eq,bad,Option.bind_eq_bind,Option.bind_some,Option.bind_none]
  cases Stage.scan c p <;> cases Stage.unwind c p <;> cases Stage.arrange c p <;> rfl

theorem link_last {p : Program T} {h : T.Hints} (hp : Stage.inputs c files args = some p) (last : Stage.Last c p h) :
    Stage.link c files args = (do
      c.undefined p.settings p.files p.binding p.live
      let o ← Stage.frames c p h
      let a ← Stage.addresses c p h
      let n ← c.extent p.settings p.files p.binding (c.sections o) a
      let one ← c.contents p.settings p.files p.binding (c.sections o) a
      let two ← c.dynamic p.settings p.files p.binding (c.sections o) a
      let three ← c.unwind p.settings p.files p.binding (c.sections o) a
      let four ← c.tables p.settings p.files p.binding (c.sections o) a
      let five ← c.headers p.settings p.files p.binding (c.sections o) a
      c.identify p.settings (write (write (write (write (write (write (zeros n) one.inputs) two) three) one.notes) four) five)) := by
  have eq := last_eq last
  cases u : c.undefined p.settings p.files p.binding p.live with
  | none => simp [Stage.link,hp,Stage.scan,u]
  | some _ =>
    cases placed : Stage.frames c p h with
    | none => cases k : Stage.slots c p h <;> simp [Stage.link,hp,Stage.scan,Stage.unwind,eq,u,placed,k]
    | some o =>
      obtain ⟨k,hk⟩ : ∃ k, Stage.slots c p h = some k := by
        cases e : Stage.slots c p h with
        | none =>
          cases b : Stage.placed c p h <;> simp [Stage.frames,Stage.shape,b,e] at placed
        | some k => exact ⟨k,rfl⟩
      simp [Stage.link,hp,Stage.scan,Stage.unwind,Stage.arrange,Stage.assign,Stage.extent,Stage.apply,Stage.rewrite,
        Stage.headers,eq,u,placed,hk,Option.bind_assoc,Option.map_eq_bind,Function.comp_def]
      cases Stage.addresses c p h with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases c.extent p.settings p.files p.binding (c.sections o) a <;>
          cases c.contents p.settings p.files p.binding (c.sections o) a <;>
          cases c.dynamic p.settings p.files p.binding (c.sections o) a <;>
          cases c.unwind p.settings p.files p.binding (c.sections o) a <;> rfl

theorem link_out {h : T.Hints} (round : ∀ p, Stage.inputs c files args = some p → Stage.Round c p h)
    (e : Ideal.settled c files args h = some ()) (checked : ∃ u, Ideal.checked c files args = some u) :
    Stage.link c files args = Ideal.out c files args h := by
  obtain ⟨⟨p,hp⟩,last⟩ := settled_last e
  rw [link_last hp (last p hp (round p hp))]
  obtain ⟨⟨xs,h0⟩,h1,h2,h3⟩ := known hp
  obtain ⟨u,checked⟩ := checked
  simp only [Ideal.checked,h0,h1,h2,h3,Option.bind_eq_bind,Option.bind_some] at checked
  simp only [Ideal.out,Ideal.size,h0,e,final_eq hp,checked,Option.bind_eq_bind,Option.bind_some]
  cases Stage.frames c p h with
  | none => rfl
  | some o => cases Stage.addresses c p h <;> simp

theorem link_unchecked (bad : Ideal.checked c files args = none) : Stage.link c files args = none := by
  cases hp : Stage.inputs c files args with
  | none => exact link_none_inputs hp
  | some p =>
    obtain ⟨⟨xs,h0⟩,h1,h2,h3⟩ := known hp
    simp only [Ideal.checked,h0,h1,h2,h3,Option.bind_eq_bind,Option.bind_some] at bad
    simp [Stage.link,hp,Stage.scan,bad]

/-- If a call fails, the stages fail. -/
theorem fails_link {h : T.Hints} (round : ∀ p, Stage.inputs c files args = some p → Stage.Round c p h) {call : Call}
    (bad : Ideal.fails c files args h call) : Stage.link c files args = none := by
  -- The three ways to fail: before the program is known, in a round, and after the last one.
  have early (no : ∀ p, Stage.inputs c files args ≠ some p) : Stage.link c files args = none :=
    link_none_inputs (Option.eq_none_iff_forall_ne_some.mpr no)
  have middle (no : ∀ p, Stage.inputs c files args = some p → Stage.addresses c p h = none) :
      Stage.link c files args = none := by
    cases hp : Stage.inputs c files args with
    | none => exact link_none_inputs hp
    | some p => exact link_none_round hp (round p hp) (no p hp)
  have late (e : Ideal.settled c files args h = some ()) (none_ : Ideal.out c files args h = none) :
      Stage.link c files args = none := by
    cases k : Ideal.checked c files args with
    | none => exact link_unchecked k
    | some u => rw [link_out round e ⟨u,k⟩]; exact none_
  cases call <;> simp only [Ideal.fails] at bad
  case openInputs =>
    refine early fun p hp => ?_
    obtain ⟨⟨xs,h0⟩,_⟩ := known hp
    rw [bad] at h0
    cases h0
  case select =>
    refine early fun p hp => ?_
    obtain ⟨_,h1,_⟩ := known hp
    simp [Ideal.objects,bad] at h1
  case parse =>
    refine early fun p hp => ?_
    obtain ⟨_,h1,_⟩ := known hp
    rw [bad] at h1
    cases h1
  case comdat =>
    refine early fun p hp => ?_
    obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
    simp [Ideal.binding,h0,h1,bad] at h2
  case globals =>
    refine early fun p hp => ?_
    obtain ⟨⟨xs,h0⟩,h1,h2,_⟩ := known hp
    cases k : Ideal.dropped c files args <;> simp [Ideal.binding,Ideal.winners,h0,h1,bad,k] at h2
  case bind =>
    refine early fun p hp => ?_
    obtain ⟨_,_,h2,_⟩ := known hp
    rw [bad] at h2
    cases h2
  case finishMarks | collect =>
    all_goals
      refine early fun p hp => ?_
      obtain ⟨_,_,_,h3⟩ := known hp
      rw [bad] at h3
      cases h3
  case edges =>
    obtain ⟨⟨x,xs,h,on⟩,bad⟩ := bad
    refine early fun p hp => ?_
    obtain ⟨⟨_,h0⟩,h1,h2,h3⟩ := known hp
    rw [h] at h0
    cases h0
    simp only [Ideal.live,h,h1,h2,on,bad,Option.bind_eq_bind,Option.bind_some,ite_true,Option.bind_none] at h3
    cases k : Ideal.dropped c files args <;> simp [k] at h3
  case undefined => exact link_unchecked bad
  case classify | binEarly | bin =>
    all_goals
      refine middle fun p hp => ?_
      have none_ : Ideal.bin c files args = none := by
        first
        | exact bad
        | (simp only [Ideal.bin,bad]
           cases Ideal.command c files args <;> cases Ideal.objects c files args <;> rfl)
        | (obtain ⟨⟨x,xs,h,off⟩,bad⟩ := bad
           cases k : Ideal.bin c files args with
           | none => rfl
           | some o =>
             exfalso
             obtain ⟨⟨_,h0⟩,h1,h2,h3⟩ := known hp
             rw [h] at h0
             cases h0
             simp only [Ideal.live,h,h1,h2,off,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Bool.false_eq_true] at h3
             obtain ⟨d,h4,h3⟩ := h3
             simp only [ite_false,Option.some.injEq] at h3
             simp only [Ideal.bin,Ideal.live,h,h1,h2,h4,off,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,
               Bool.false_eq_true,ite_false] at k
             obtain ⟨q,h5,k⟩ := k
             simp [Ideal.binEarly,h,h1,h4,h5,off,k] at bad)
      rw [bin_eq hp] at none_
      simp [Stage.addresses,Stage.frames,Stage.shape,Stage.placed,none_]
  case references =>
    refine middle fun p hp => ?_
    obtain ⟨⟨_,h0⟩,h1,h2,_⟩ := known hp
    simp only [Ideal.references,h0,h1,h2,Option.bind_eq_bind,Option.bind_some] at bad
    have none_ : Stage.slots c p h = none := by cases k : Stage.bin c p <;> simp [Stage.slots,k,bad]
    cases k : Stage.placed c p h <;> simp [Stage.addresses,Stage.frames,Stage.shape,none_,k]
  case scan =>
    refine middle fun p hp => ?_
    rw [slots_eq hp] at bad
    cases k : Stage.placed c p h <;> simp [Stage.addresses,Stage.frames,Stage.shape,bad,k]
  case place =>
    refine middle fun p hp => ?_
    rw [placed_eq hp] at bad
    simp [Stage.addresses,Stage.frames,Stage.shape,bad]
  case shape =>
    refine middle fun p hp => ?_
    rw [shape_eq hp] at bad
    simp [Stage.addresses,Stage.frames,bad]
  case frames =>
    refine middle fun p hp => ?_
    rw [frames_eq hp] at bad
    simp [Stage.addresses,bad]
  case assign => exact middle fun p hp => addresses_eq hp h ▸ bad
  case identify => exact late bad.1 bad.2
  case extent | contents | dynamic | unwind | tables | headers =>
    all_goals
      refine late bad.1 ?_
      unfold Ideal.out
      rw [bad.2]
      cases Ideal.command c files args <;> cases Ideal.size c files args h <;>
        cases Ideal.final c files args h c.contents <;> cases Ideal.final c files args h c.dynamic <;>
        cases Ideal.final c files args h c.unwind <;> cases Ideal.final c files args h c.tables <;> rfl

end Steps

/-! ## Whole runs -/

/-- What the calls of a run do to the state. A failed call leaves it as it is. -/
inductive Does (c : Calls T) (mix : Nat → List Stores → ByteArray) (files : T.Files) (args : T.Args) :
    State T → List (LinkSchedule.Atom Call) → State T → Prop where
  | nil {s} : Does c mix files args s [] s
  | returned {s t e call as} : act c mix files args s call = some (some t) → Does c mix files args t as e →
      Does c mix files args s (.call call true :: as) e
  | failed {s e call as} : act c mix files args s call = some none → Does c mix files args s as e →
      Does c mix files args s (.call call false :: as) e
  | foreign {s e as} : Does c mix files args s as e → Does c mix files args s (.foreign :: as) e

section Runs
variable {c files args} {mix : Nat → List Stores → ByteArray}

theorem does_agrees (faith : Faithful c files args) (threads_ : Threads mix) {as : List (LinkSchedule.Atom Call)} {t : State T}
    (run : Does c mix files args s as t) (ok : Agrees c files args s) :
    Agrees c files args t ∧ ((∃ call, .call call false ∈ as) → Stage.link c files args = none) := by
  induction run with
  | nil => exact ⟨ok,by simp⟩
  | returned step _ ih =>
    obtain ⟨last,bad⟩ := ih (act_agrees faith threads_ ok step)
    exact ⟨last,fun ⟨call,mem⟩ => bad ⟨call,by simpa using mem⟩⟩
  | failed step _ ih =>
    exact ⟨(ih ok).1,fun _ => fails_link ok.round (act_fails faith threads_ ok step)⟩
  | foreign _ ih =>
    obtain ⟨last,bad⟩ := ih ok
    exact ⟨last,fun ⟨call,mem⟩ => bad ⟨call,by simpa using mem⟩⟩

def start (c : Calls T) : State T := { hints := c.first }

theorem start_agrees : Agrees c files args (start c) where
  below := by constructor <;> exact .none
  round p _ := .first
  begun _ := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem act_out {s s' : State T} {call : Call} (run : act c mix files args s call = some (some s')) :
    (call = .identify → s'.out.isSome) ∧ (s.out.isSome → s'.out.isSome) := by
  cases call <;>
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists] at run
  all_goals
    simp only [reduceCtorEq,false_implies,true_and,true_implies]
    repeat obtain ⟨_,run⟩ := run
    first | exact id | exact ⟨rfl,fun _ => rfl⟩

theorem does_out {as : List (LinkSchedule.Atom Call)} {s t : State T} (run : Does c mix files args s as t) :
    (.call .identify true ∈ as ∨ s.out.isSome) → t.out.isSome := by
  induction run with
  | nil => exact fun h => h.elim (nomatch ·) id
  | returned step _ ih =>
    obtain ⟨new,old⟩ := act_out step
    refine fun h => ih ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with eq | h
      · cases eq
        exact .inr (new rfl)
      · exact .inl h
    · exact .inr (old h)
  | failed _ _ ih | foreign _ ih =>
    exact fun h => ih (h.imp_left fun h => by simpa using h)

theorem act_checked {s s' : State T} {call : Call} (run : act c mix files args s call = some (some s')) :
    (call = .undefined → s'.checked.isSome) ∧ (s.checked.isSome → s'.checked.isSome) := by
  cases call <;>
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists] at run
  all_goals
    simp only [reduceCtorEq,false_implies,true_and,true_implies]
    repeat obtain ⟨_,run⟩ := run
    first | exact id | exact ⟨rfl,fun _ => rfl⟩

theorem does_checked {as : List (LinkSchedule.Atom Call)} {s t : State T} (run : Does c mix files args s as t) :
    (.call .undefined true ∈ as ∨ s.checked.isSome) → t.checked.isSome := by
  induction run with
  | nil => exact fun h => h.elim (nomatch ·) id
  | returned step _ ih =>
    obtain ⟨new,old⟩ := act_checked step
    refine fun h => ih ?_
    rcases h with h | h
    · rcases List.mem_cons.mp h with eq | h
      · cases eq
        exact .inr (new rfl)
      · exact .inl h
    · exact .inr (old h)
  | failed _ _ ih | foreign _ ih =>
    exact fun h => ih (h.imp_left fun h => by simpa using h)

/-- A call that succeeds leaves its result, and takes away only what a new round replaces. -/
theorem act_holds {s s' : State T} {call : Call} (run : act c mix files args s call = some (some s')) (d : Call)
    (h : d.slot = call.slot ∨ (s.holds d = true ∧ (Call.rules.resets call).testBit d.slot = false)) : s'.holds d = true := by
  cases call <;>
    simp only [act,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.exists] at run
  all_goals
    repeat obtain ⟨_,run⟩ := run
    cases d <;> first
      | rfl
      | exact h.elim (fun e => absurd e (by decide)) And.left
      | exact h.elim (fun e => absurd e (by decide)) fun e => absurd e.2 (by decide)

/-- The results that `follow` counts exist in the state. -/
theorem does_holds {as : List (LinkSchedule.Atom Call)} {s t : State T} (run : Does c mix files args s as t) {a e : Nat}
    (follow : Call.rules.follow a as = some e) (h : ∀ d : Call, a.testBit d.slot = true → s.holds d = true) :
    ∀ d : Call, e.testBit d.slot = true → t.holds d = true := by
  induction run generalizing a with
  | nil => cases follow; exact h
  | @returned s t e' call as step _ ih =>
    simp only [LinkSchedule.Rules.follow] at follow
    split at follow
    case isFalse => cases follow
    case isTrue =>
      refine ih follow fun d on => act_holds step d ?_
      simp only [ite_true,LinkSchedule.add_bit,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at on
      exact on.elim (fun k => .inr ⟨h d k.1,k.2⟩) fun k => .inl k.symm
  | failed _ _ ih =>
    simp only [LinkSchedule.Rules.follow] at follow
    split at follow
    case isFalse => cases follow
    case isTrue => exact ih follow h
  | foreign _ ih => exact ih follow h

theorem set_bit {ds : List Call} {d : Call} (mem : d ∈ ds) : (Call.set ds).testBit d.slot = true := by
  have grow : ∀ (ds : List Call) (n i : Nat), n.testBit i = true → (ds.foldl (fun n c => n ||| 1 <<< c.slot) n).testBit i = true := by
    intro ds
    induction ds with
    | nil => exact fun _ _ h => h
    | cons x xs ih => exact fun n i h => ih _ i (by rw [Nat.testBit_or,h]; rfl)
  have each : ∀ (ds : List Call) (n : Nat), d ∈ ds → (ds.foldl (fun n c => n ||| 1 <<< c.slot) n).testBit d.slot = true := by
    intro ds
    induction ds with
    | nil => exact fun _ h => nomatch h
    | cons x xs ih =>
      intro n h
      rcases List.mem_cons.mp h with rfl | h
      · exact grow xs _ _ (by rw [Nat.testBit_or,Nat.one_shiftLeft,Nat.testBit_two_pow]; simp)
      · exact ih _ h
  exact each ds 0 mem

/-- In a run that follows the rules, every value that the driver passes to a
call exists. Only its own tests decide whether it makes the call. -/
theorem possible {as bs : List (LinkSchedule.Atom Call)} {call : Call} {r : Bool} {s : State T} {e : Nat}
    (follow : Call.rules.follow 0 (as ++ .call call r :: bs) = some e) (run : Does c mix files args (start c) as s) :
    (act c mix files args s call).isSome ∨ call ∈ Call.tested := by
  rw [LinkSchedule.follow_append,Option.bind_eq_some_iff] at follow
  obtain ⟨m,before,rest⟩ := follow
  simp only [LinkSchedule.Rules.follow] at rest
  split at rest
  case isFalse => cases rest
  case isTrue ready =>
    exact act_possible c fun d mem => does_holds run before (by simp) d (LinkSchedule.sub_bits.mp ready _ (set_bit mem))

/-- A result that exists at the end comes from a call that has succeeded. -/
theorem follow_made {as : List (LinkSchedule.Atom Call)} {a e i : Nat} (run : Call.rules.follow a as = some e)
    (on : e.testBit i = true) : a.testBit i = true ∨ ∃ call, call.slot = i ∧ .call call true ∈ as := by
  induction as generalizing a with
  | nil =>
    cases run
    exact .inl on
  | cons x as ih =>
    cases x with
    | call call r =>
      simp only [LinkSchedule.Rules.follow] at run
      split at run
      case isFalse => cases run
      case isTrue =>
        rcases ih run with h | ⟨d,eq,mem⟩
        · cases r with
          | false => exact .inl h
          | true =>
            rw [ite_eq_left rfl,LinkSchedule.add_bit] at h
            simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
            rcases h with h | h
            · exact .inl h.1
            · exact .inr ⟨call,h,List.mem_cons_self⟩
        · exact .inr ⟨d,eq,List.mem_cons_of_mem _ mem⟩
    | foreign =>
      rcases ih run with h | ⟨d,eq,mem⟩
      · exact .inl h
      · exact .inr ⟨d,eq,List.mem_cons_of_mem _ mem⟩

theorem written {call : Call} (h : call.slot = 29) : call = .identify := by
  cases call <;> first | rfl | (exact absurd h (by decide))

theorem reported {call : Call} (h : call.slot = 13) : call = .undefined := by
  cases call <;> first | rfl | (exact absurd h (by decide))

/-- Every run of the driver gives what the stages give in their order,
whichever route it takes and however its threads interleave. The tables say
what the driver can do, and the two checks on them are decidable. -/
theorem result {F : Type} {t : F → List (LinkSchedule.Word Call F)} {k : F → LinkSchedule.Contract} {main : F}
    (order : ∀ f, LinkSchedule.keeps Call.rules t k f = true)
    (complete : (k main).needs = 0 ∧ (k main).gives.testBit 29 = true ∧ (k main).gives.testBit 13 = true)
    (honest : ∀ f, ∀ w ∈ t f, w.honest = true) (faith : Faithful c files args) (threads_ : Threads mix)
    {r : Bool} {as : List (LinkSchedule.Atom Call)} {s : State T} (run : LinkSchedule.Returns t main r as)
    (does : Does c mix files args (start c) as s) :
    (r = true → ∃ b, s.out = some b ∧ Stage.link c files args = some b) ∧
      (r = false → .foreign ∉ as → Stage.link c files args = none) := by
  obtain ⟨ok,bad⟩ := does_agrees faith threads_ does start_agrees
  constructor
  · intro good
    obtain ⟨start_,on⟩ := complete
    obtain ⟨e,follow,some_⟩ := (LinkSchedule.ordered order _ _ _ run).2 0 (start_ ▸ LinkSchedule.sub_refl 0)
    have le := some_ good
    have made : .call .identify true ∈ as := by
      rcases follow_made follow (LinkSchedule.sub_bits.mp le 29 on.1) with h | ⟨call,eq,mem⟩
      · simp at h
      · exact written eq ▸ mem
    have checked : .call .undefined true ∈ as := by
      rcases follow_made follow (LinkSchedule.sub_bits.mp le 13 on.2) with h | ⟨call,eq,mem⟩
      · simp at h
      · exact reported eq ▸ mem
    obtain ⟨b,out⟩ := Option.isSome_iff_exists.mp (does_out does (.inl made))
    refine ⟨b,out,?_⟩
    have here := ok.below.out _ out
    have settled : Ideal.settled c files args s.hints = some () := by
      cases e : Ideal.settled c files args s.hints with
      | some u => rfl
      | none => cases k : Ideal.command c files args <;> simp [Ideal.state,Ideal.out,Ideal.size,e,k] at here
    obtain ⟨u,checked⟩ := Option.isSome_iff_exists.mp (does_checked does (.inl checked))
    exact (link_out ok.round settled ⟨u,ok.below.checked _ checked⟩).trans here
  · intro no pure_
    obtain ⟨x,mem,failed⟩ := (LinkSchedule.faults _ honest run).mp no
    cases x with
    | call call r =>
      cases failed
      exact bad ⟨call,mem⟩
    | foreign => exact absurd mem pure_

#print axioms result
#print axioms possible
end Runs

end LinkRoutes
