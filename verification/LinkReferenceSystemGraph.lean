import LinkDeltaPlanned
import LinkReferenceSystemOrigin
import LinkReferenceUnfold
import SystemLinkPrograms

/-! Compare the links of a whole program and its libraries with our own links of the recorded commands. The commands
come with the providers first. Each command finds the outputs of earlier ones, and there are two sets of these: ours
and those of the other linker. So a library can come from either linker, but no command may find one that is not in the record. -/
namespace LinkReference.System.Graph
open CoreLink (Snapshot Files)
open SystemLink (Image)
open SystemLink.Compare (Programs)
open LinkDelta.Planned (Link)

structure Step where
  args : List String
  output : String
  bytes : ByteArray

/-- A finished output, by our link and by the other linker. -/
structure Pair where
  name : String
  /-- What programs name in DT_NEEDED, for a shared object. -/
  soname : Option String
  needed : List String
  ours : ByteArray
  theirs : ByteArray
  /-- The relocations of the inputs that the loader has to do something for. -/
  uses : Nat

/-- The latest first. -/
abbrev History := List Pair

/-- `./x` is `x`. -/
private def short (path : String) : String := ((path.dropPrefix? "./").map (·.toString)).getD path

/-- The files that a command finds: outputs of earlier commands, or else what is on the disk. -/
def disk (base : Files) (xs : History) (pick : Pair → ByteArray) : Files where
  read path := match xs.find? (·.name == short path) with
    | some p => some (pick p)
    | none => base.read (short path)
  canonical := base.canonical
  known := base.known

/-- The recorded command, as the Lean linker itself reads it. -/
def link (args : List String) : Snapshot (LinkReference.Command.State × Link) := do
  let s ← LinkReference.Command.interpret args
  let (image,stage,_) ← plan s.job.separate
  return (s,⟨image,stage⟩)

/-- The outputs that a program loads, breadth first. -/
def closure (xs : History) : Nat → List String → List String → List Pair
  | 0, _, _ => []
  | _, _, [] => []
  | fuel+1, seen, n::ns =>
    if seen.contains n then closure xs fuel seen ns else
    match xs.find? (·.soname == some n) with
    | some p => p :: closure xs fuel (n::seen) (ns ++ p.needed)
    | none => closure xs fuel (n::seen) ns

def names (x : Image) : List String := x.plan.link.source.libraries.toList.map (·.soname)

def libraries (xs : History) (x : Image) : List Pair :=
  closure xs (1+(names x).length+(xs.map fun p => 1+p.needed.length).sum) [] (names x)

/-- Everything that one comparison establishes. The command is planned twice, once with each set of outputs. -/
structure Checked (base : Files) (xs : History) (s : Step) where
  fresh : s.output ∉ xs.map Pair.name
  state : LinkReference.Command.State
  made : Link
  planned : (link s.args).run (disk base xs Pair.ours) = .ok (state,made)
  state' : LinkReference.Command.State
  other : Link
  replanned : (link s.args).run (disk base xs Pair.theirs) = .ok (state',other)
  named : state.job.output = s.output
  /-- The other linker's libraries lead to the same choice of libraries. -/
  sameNeeded : names made.image = names other.image
  /-- Every library is an output of an earlier command. -/
  provided : ∀ n ∈ names made.image, ∃ p ∈ xs, p.soname = some n
  dynamic : made.image.plan.options.machine = .x86 ∧ made.image.plan.options.alone = false ∧
    made.image.plan.link.sheds made.image.plan.options = false
  ours : ByteArray
  linked : made.fresh = .ok ours
  programs : Programs made.image ours s.bytes state.job.folding ((libraries xs made.image).map Pair.ours) ((libraries xs made.image).map Pair.theirs)
  routines : programs.SameRoutines

private def witness {α : Type} (x : CoreLink.Result α) : CoreLink.Result {a : α // x = .ok a} :=
  match x with
  | .ok a => .ok ⟨a,rfl⟩
  | .error e => .error e

def check (base : Files) (xs : History) (s : Step) : CoreLink.Result (Checked base xs s) := do
  let fresh ← CoreLink.need (s.output ∉ xs.map Pair.name) "an earlier command has the same output"
  let ⟨(state,made),planned⟩ ← witness ((link s.args).run (disk base xs Pair.ours))
  let ⟨(state',other),replanned⟩ ← witness ((link s.args).run (disk base xs Pair.theirs))
  let named ← CoreLink.need (state.job.output = s.output) "the command has another output"
  let same ← CoreLink.need (names made.image = names other.image) "the two sets of libraries lead to different choices of libraries"
  let provided ← CoreLink.need _ "a library does not come from an earlier command"
  let dynamic ← CoreLink.need _ "expected a dynamic link for x86-64 with __tls_get_addr, if any code calls it"
  let ⟨ours,linked⟩ ← witness made.fresh
  let p ← SystemLink.Compare.programs made.image ours s.bytes ⟨state.job.folding,false⟩ ((libraries xs made.image).map Pair.ours)
    ((libraries xs made.image).map Pair.theirs)
  let routines ← p.routines
  return ⟨fresh.down,state,made,planned,state',other,replanned,named.down,same.down,provided.down,dynamic.down,ours,linked,p,routines.down⟩

variable {base : Files} {xs : History} {s : Step}

def Checked.pair (c : Checked base xs s) : Pair where
  name := s.output
  soname := if c.made.image.plan.options.kind == .shared then some (c.made.image.plan.options.soname.getD s.output) else none
  needed := names c.made.image
  ours := c.ours
  theirs := s.bytes
  uses := (c.made.image.plan.actions++c.made.image.plan.jumps).size

/-- Every output has been compared, and each command has only found outputs that had been compared before. -/
inductive Graph (base : Files) : List Step → History → Prop where
  | empty : Graph base [] []
  | next {ss xs s} (past : Graph base ss xs) (current : Checked base xs s) : Graph base (ss++[s]) (current.pair::xs)

def run (base : Files) (ss : List Step) : CoreLink.Result {xs // Graph base ss xs} :=
  go [] [] .empty ss
where
  go (done : List Step) (xs : History) (h : Graph base done xs) : (rest : List Step) → CoreLink.Result {ys // Graph base (done++rest) ys}
    | [] => .ok ⟨xs,by simpa using h⟩
    | s::rest => do
      let next ← CoreLink.label s.output (check base xs s)
      let ⟨ys,trace⟩ ← go (done++[s]) (next.pair::xs) (.next h next) rest
      return ⟨ys,by simpa using trace⟩

/-! ## Results -/

/-- There is one output for each command, all with different names. -/
theorem Graph.outputs {ss : List Step} (g : Graph base ss xs) :
    xs.map Pair.name = (ss.map Step.output).reverse ∧ (xs.map Pair.name).Nodup := by
  induction g with
  | empty => simp
  | next _ c ih => exact ⟨by simp [Checked.pair,ih.1],List.nodup_cons.mpr ⟨c.fresh,ih.2⟩⟩

/-- Each output comes from a checked command, which found the outputs before it. -/
theorem Graph.member {ss : List Step} (g : Graph base ss xs) {p : Pair} (mem : p ∈ xs) :
    ∃ before after prior s, ss = before++s::after ∧ Graph base before prior ∧ ∃ c : Checked base prior s, p = c.pair := by
  induction g with
  | empty => cases mem
  | @next ss xs s past c ih =>
    rcases List.mem_cons.mp mem with eq | earlier
    · exact ⟨ss,[],xs,s,rfl,past,c,eq⟩
    · obtain ⟨bs,ts,ys,t,h,g,w,e⟩ := ih earlier
      exact ⟨bs,ts++[s],ys,t,by simp [h],g,w,e⟩

theorem link_planned {args : List String} {d : Files} {state : LinkReference.Command.State} {l : Link} (ok : (link args).run d = .ok (state,l)) :
    ∃ notes, (plan state.job.separate : Snapshot _).run d = .ok (l.image,l.stage,notes) := by
  unfold link at ok
  obtain ⟨_,_,ok⟩ := snap_ok.mp ok
  obtain ⟨⟨_,_,notes⟩,planned,ok⟩ := snap_ok.mp ok
  cases Except.ok.inj ok
  exact ⟨notes,planned⟩

namespace Checked
variable (c : Checked base xs s)

/-- Each name that the loader looks up, in our file or in the other linker's, is one that a relocation on the disk asks for,
or that of an exported indirect function. -/
theorem asked : ∃ read, Reads c.state.job.separate read ∧ ∀ {v b}, (v,b) = (c.programs.first.view,c.ours) ∨ (v,b) = (c.programs.second.view,s.bytes) →
    ∀ e ∈ v.entries, e.row ≠ 0 → ∃ a, SystemLink.Compare.Requests c.made.image v b e.row a ∧ c.made.image.plan.Cause a ∧
      ∀ {i r rule k}, c.made.image.plan.Uses i r rule k → ∃ q : SystemLink.Reloc, q.Moved r ∧
        Nonempty (Relocation (disk base xs Pair.ours) read q) := by
  obtain ⟨_,planned⟩ := link_planned c.planned
  obtain ⟨traced,o,reads,found⟩ := uses_disk planned rfl c.dynamic.1 c.dynamic.2.1 c.dynamic.2.2
  obtain ⟨left,right⟩ := c.programs.asked traced
  refine ⟨o,reads,fun {v b} which e mem named => ?_⟩
  rcases which with eq | eq <;> cases eq
  · obtain ⟨a,cause,asks⟩ := left e mem named
    exact ⟨a,asks,cause,found⟩
  · obtain ⟨a,cause,asks⟩ := right e mem named
    exact ⟨a,asks,cause,found⟩

end Checked
end LinkReference.System.Graph
