import LinkReferenceMixedGroup

/-! Ordered input processing. Before admitting the next group or required
file, close the current lazy search and carry forward exactly the member
bytes it supplied. The final group still goes directly to the linker. -/
namespace LinkReference.Sequence
open LinkObjects LinkResolve Relr.Elf

inductive Stage where
  | required (files : List Whole.Input)
  | group (archives : List Archive)
  | mixed (items : List Item)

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
def mixed (opt : LinkOptions) (reg : List ByteArray) (items : List Item)
    (mode : ReadMode) (decode : Ar.Reader) (supply : Input → Input) (pick : Pick α) : ResultOf α := do
  let regular ← Mixed.declarations decode mode 0 reg
  let batches ← Mixed.catalogue decode mode reg.length items
  let input := supply ⟨opt.extra mode ++ regular,batches.flatMap Mixed.Batch.rows,opt.archiveMode⟩
  let result := Mixed.finish opt.archiveMode input.regular batches
  pick (batches.flatMap Mixed.Batch.files) (result.live.drop input.regular.length)

def additions (base : Nat) : Pick (List ByteArray) :=
  fun files pulled => pulled.mapM (member base files)

def mixedFiles (opt : LinkOptions) (reg : List ByteArray) (items : List Item) (mode : ReadMode) :=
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

/-- Select from declarations before deciding which input needs TLS or
unwind support. Duplicate occurrences are kept in physical slot order
within each library and materialized in extraction order. -/
def profileFiles (opt : LinkOptions) (reg : List ByteArray) : List Stage →
    ResultOf (List ByteArray)
  | [] => return reg
  | .required xs :: rest => do
    let more ← Whole.expand reg.length xs .runtime indexUnit
    profileFiles opt (reg ++ more) rest
  | .mixed items :: rest => do
    let more ← mixedFiles opt reg items .runtime
    profileFiles opt (reg ++ more) rest
  | .group libs :: rest => do
    let files ← archiveGroup reg.length libs .runtime
    let rows ← (reg ++ files).indexed.mapM fun (n,b) => indexUnit n b .runtime
    let i := unitInput reg.length opt .runtime rows
    let added ← ((select i).drop i.regular.length).mapM (member reg.length files)
    profileFiles opt (reg ++ added) rest

end LinkReference.Sequence
