import LinkReferenceMixedGroup
import LinkStaticVersion

/-! Ordered input processing. Before admitting the next group or required
file, close the current lazy search and carry forward exactly the member
bytes it supplied. The final group still goes directly to the linker. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf

inductive Stage where
  | required (files : List Whole.Input)
  | group (archives : List Archive)
  | mixed (items : List (Tree Item))

/-- Recover a physical member by its input slot. An object can occur
more than once or have no externally visible declarations. -/
def member (base : Nat) (files : List α) (o : Object) : ResultOf α := do
  let some n := o.fileSlot | throw "missing file slot"
  need (decide (base ≤ n)) "archive slot before group"
  let some data := files[n-base]? | throw "archive slot after group"
  return data

abbrev Pick (α : Type) := List ByteArray → List Object → ResultOf α

/-- The same selection supplies profile inference, script origins and
the final inputs. All file slots are physical until selection finishes. -/
def mixed (opt : LinkOptions) (reg : List ByteArray) (items : List (Tree Item))
    (mode : ReadMode) (decode : Ar.Reader) (supply : Input → Input) (pick : Pick α) : ResultOf α := do
  let regular ← Mixed.declarations decode mode 0 reg
  let batches ← Mixed.catalogue decode mode reg.length items
  let input := supply ⟨opt.extra mode ++ regular,Mixed.rows batches,opt.archiveMode⟩
  let result := Mixed.finish opt.archiveMode input.regular batches
  pick (Mixed.files batches) (result.live.drop input.regular.length)

def additions (base : Nat) : Pick (List ByteArray) :=
  fun files pulled => pulled.mapM (member base files)

def mixedFiles (opt : LinkOptions) (reg : List ByteArray) (items : List (Tree Item)) (mode : ReadMode) :=
  mixed opt reg items mode indexUnit id (additions reg.length)

def search (opt : LinkOptions) (reg : List ByteArray) (archives : List Archive)
    (mode : ReadMode) (pick : Pick α) : ResultOf α := do
  let files ← archiveGroup reg.length archives mode
  let (i,_,_) ← decodeWith reg files opt mode
  inspectAll (Packing.ScriptLayout.rules opt) (selectedMembers reg.length files i)
  pick files ((select i).drop i.regular.length)

def advance (opt : LinkOptions) (reg : List ByteArray) (archives : List Archive)
    (mode : ReadMode := .reference) : ResultOf (List ByteArray) :=
  search opt reg archives mode fun files picked => do
    let added ← picked.mapM (member reg.length files)
    return reg ++ added

def lower (opt : LinkOptions) (gc : Bool) (reg : List ByteArray) : List Stage →
    optParam ReadMode .reference → ResultOf Request
  | [], _ => pure ⟨reg,[],gc,opt,.code⟩
  | .required xs :: rest, mode => do
    let more ← Whole.expand reg.length xs mode
    lower opt gc (reg ++ more) rest mode
  | .mixed items :: rest, mode => do
    let more ← mixedFiles opt reg items mode
    lower opt gc (reg ++ more) rest mode
  | [.group libs], _ => pure ⟨reg,libs,gc,opt,.code⟩
  | .group libs :: next :: rest, mode => do
    let pulled ← advance opt reg libs mode
    lower opt gc pulled (next :: rest) mode

/-- A selection retains both extraction order and the original file
slot. The latter includes unused library members, for script selectors. -/
structure Profile where
  files : List (ByteArray × Nat) := []
  nextSlot : Nat := 0
  /-- Positions in files of the inputs which the command names itself. -/
  named : List Nat := []

/-- Where the required objects are among the chosen ones. -/
def positions (required chosen : List Object) : List Nat :=
  let named : Std.HashSet Nat := .ofList (required.filterMap Object.fileSlot)
  chosen.zipIdx.filterMap fun ((o : Object),(i : Nat)) => if o.fileSlot.any named.contains then some i else none

def Profile.add (p : Profile) (files : List ByteArray) (chosen : Option (List Object))
    (required : List Object := []) : ResultOf Profile := do
  let rows := files.zipIdx p.nextSlot
  let extra ← match chosen with
    | none => pure rows
    | some xs => xs.mapM (member p.files.length rows)
  let own := (chosen.map (positions required)).getD (List.range extra.length)
  return ⟨p.files ++ extra,p.nextSlot + files.length,p.named ++ own.map (p.files.length + ·)⟩

/-- Read the physical declarations and check every index first.
A default version only supplies extra lookup names during selection. -/
def profileFiles (opt : LinkOptions) (p : Profile) : List Stage → ResultOf Profile
  | [] => return p
  | .required xs :: rest => do
    let more ← Whole.expand p.files.length xs .runtime indexUnit
    profileFiles opt (← p.add more none) rest
  | .mixed items :: rest => do
    let regular ← Mixed.declarations indexUnit .runtime 0 (p.files.map Prod.fst)
    let batches ← Mixed.catalogue indexUnit .runtime p.files.length items
    let aliases := StaticVersion.lookupView opt.flavor
    let live := opt.extra .runtime ++ regular.map aliases
    let result := Mixed.finish opt.archiveMode live
      (Tree.mapAll (fun b => {b with rows := b.rows.map aliases}) batches)
    let p ← p.add (Mixed.files batches) (some (result.live.drop live.length)) (Mixed.mandatory batches)
    profileFiles opt p rest
  | .group libs :: rest => do
    let reg := p.files.map Prod.fst
    let files ← archiveGroup reg.length libs .runtime
    let rows ← (reg ++ files).indexed.mapM fun (n,b) => indexUnit n b .runtime
    let i := unitInput reg.length opt .runtime
      (rows.map fun u => {u with object := StaticVersion.lookupView opt.flavor u.object})
    let p ← p.add files (some ((select i).drop i.regular.length))
    profileFiles opt p rest

end LinkReference.Sequence
