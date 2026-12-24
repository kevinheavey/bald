import LinkHistoryClientsFailure
import LinkHistoryDynamicInvocation
import LinkHistoryExecution
import LinkHistoryLookupSignature
import LinkReferenceCommand
import SystemLinkPrograms
import SystemLinkRoutes
import SystemLinkTlsProvider
import SystemLinkUnwindBoth

/-! Compare every link of a project with our own link of the same recorded command. Each tree has its own
shared objects, which the linker reads as `lib1.so` and so on. All other files are in the record. -/
namespace LinkHistoryClients.Planned
open LinkDelta.Planned SystemLink SystemLink.Compare
open LinkHistoryDynamic (Project keyOf)
open SystemLink.Unwinding (SameUnwind sameUnwind)
open LinkHistoryDynamic.Mutation (Aliased)
open LinkReference.Dynamic (InputFile)
open LinkReference.Dynamic.Compare.Chain (Program Twin certifyTwin budget exhausted)

/-- What a run has to show. -/
structure Ask where
  status : Option Nat := none
  /-- It loads data. -/
  reads : Bool := false
  /-- It stores to a variable with several names. -/
  writes : Bool := false
  deriving DecidableEq

inductive Role where
  /-- Compare the files and their libraries. -/
  | scope
  /-- Also run the programs, which need no libc. -/
  | run (ask : Ask)
  /-- Also follow each call through functions that only pass it on. -/
  | relay
  | nested (status : Nat)
  deriving DecidableEq

structure Source where
  args : List String
  /-- The files that no link of the project makes. -/
  file : String → Option ByteArray
  role : Role := .scope
  /-- It is for programs with libc, which cannot run here. Programs that are not linked yet can then use a shared
  object, so each search for a name has to go the same way in both files. -/
  hosted : Bool := false

abbrev Client := Recipe Source

/-- Whether programs that are not linked yet can use the output. -/
def Source.offers (s : Source) : Bool := s.hosted && s.args.contains "-shared"

/-- What the linker finds under each name. It cannot ask for a shared object that is not there. -/
def Source.disk (s : Source) (fs : Files) : CoreLink.Files where
  read path := match keyOf path with
    | .ok k => fs k
    | .error _ => s.file path
  known path := match keyOf path with
    | .ok k => (fs k).isSome
    | .error _ => true

/-- The recorded command, as the Lean linker itself reads it. -/
def Source.reads (s : Source) : CoreLink.Snapshot Link := do
  let (image,stage,_) ← LinkReference.System.plan (← LinkReference.Command.interpret s.args).job
  return ⟨image,stage⟩

def Source.link (s : Source) (fs : Files) : Except String Link := s.reads.run (s.disk fs)

structure Inputs where
  direct : List ByteArray
  /-- Libraries of libraries, which the command does not name. -/
  runtime : List ByteArray

def Inputs.all (i : Inputs) := i.direct ++ i.runtime

def Inputs.placed (i : Inputs) : List Relr.Dynamic.Source := InputFile.place (i.all.map InputFile.raw) []

def inputs (c : Client) (fs : Files) : Except String Inputs := do
  return ⟨← c.direct.mapM (readLibraryAt fs),← c.runtime.mapM (readLibraryAt fs)⟩

/-- Both programs ran in the same way, and showed what was asked. -/
structure Execution (x : Image) (l r : Inputs) (a b : ByteArray) (ask : Ask) where
  status : Nat
  fuel : Nat
  run : SameRun x a b none status fuel
  files : run.files = l.placed ∧ run.others = r.placed
  expected : ∀ n ∈ ask.status, status = n
  reads : ask.reads = true → run.twin.trace.any LinkHistoryDynamic.Read.isRead = true
  writes : ask.writes = true → Aliased run.twin.trace

/-- Run both with a growing limit on instructions, until both stop. -/
private def certify {src dst : Relr.Dynamic.Source} {files others : List Relr.Dynamic.Source} [Program src files] [Program dst others]
    (left : LinkReference.Dynamic.Compare.Loaded src files) (right : LinkReference.Dynamic.Compare.Loaded dst others) : Nat → Nat → Result ((status : Nat) × (fuel : Nat) × Twin left right status fuel)
  | 0, _ => throw exhausted
  | attempts+1, k => do
    let result : Result ((status : Nat) × Twin left right status (budget k)) := do
      let (_,status) ← LinkReference.Dynamic.Compare.Chain.observe left (budget k)
      return ⟨status,← certifyTwin left right status (budget k)⟩
    match result with
    | .ok t => return ⟨t.1,_,t.2⟩
    | .error e => if e == exhausted then certify left right attempts (k+1) else throw e

def execute (x : Image) (l r : Inputs) (a b : ByteArray) (ask : Ask) : Result (Execution x l r a b ask) := do
  let first ← Compare.run x a
  let second ← Compare.run x b
  let left ← Relr.Dynamic.Lazy.verify first.source l.placed LinkReference.Dynamic.policy
  let right ← Relr.Dynamic.Lazy.verify second.source r.placed LinkReference.Dynamic.policy
  let ready ← CoreLink.need _ "unbound runtime dependency"
  let same ← CoreLink.need _ "dynamic scope bindings differ"
  let ⟨status,fuel,twin⟩ ← certify left right 12 0
  let expected ← CoreLink.need _ "different exit status than expected"
  let reads ← CoreLink.need _ "expected an executed scalar read"
  let writes ← CoreLink.need _ "expected an executed write through overlapping object names"
  return ⟨status,fuel,⟨first,second,_,_,left,right,⟨ready.down,same.down⟩,twin⟩,⟨rfl,rfl⟩,expected.down,reads.down,writes.down⟩

/-- What the role adds to the comparison. -/
structure Shown (x : Image) (role : Role) (l r : Inputs) (a b : ByteArray) where
  execution : ∀ ask, role = .run ask → Execution x l r a b ask
  routes : role = .relay → SameRoutes x a b none
  nested : ∀ n, role = .nested n → SameNested x a b none n

/-- What a file asks of the loader as a whole: whether to bind everything at the start, which hash tables it
has, and whether it has a part to protect and packed relocations. -/
def settings (o : LinkReference.Dynamic.TlsUse.Dependencies.Object) : Bool × Bool × Bool × Bool × Bool :=
  (Relr.Dynamic.Lazy.eager LinkReference.Dynamic.policy o.dir.ts,(o.dir.ts.lookup 4).isSome,(o.dir.ts.lookup 0x6ffffef5).isSome,
    o.dir.ss.any (·.kind == 0x6474e552),(o.dir.ts.lookup 36).isSome)

/-- Everything that one comparison establishes about our file `a` and the other linker's `b`. -/
structure Checked (x : Image) (s : Source) (l r : Inputs) (a b : ByteArray) extends Shown x s.role l r a b where
  programs : Programs x a b none l.all r.all
  settings : settings programs.left.root = settings programs.right.root
  /-- The functions of an output of its own at startup and exit, as the inputs name them. -/
  start : SameStart x a b
  routines : s.hosted = true → programs.SameRoutines
  /-- If the inputs describe any frames. -/
  unwind : x.layout.has ".eh_frame" = true → SameUnwind x a b none
  supply : x.plan.shared = true ∧ threadExports x ≠ [] → SameSupply x a b none
  interface : s.offers = true → LinkHistoryLookup.Signature a b

/-- Prove what `p` calls for, if it holds. -/
private def when_ (p : Prop) [Decidable p] (f : Result α) : Result (p → α) :=
  if h : p then do let v ← f; return fun _ => v else return fun no => (h no).elim

private def roles (x : Image) (role : Role) (l r : Inputs) (a b : ByteArray) :
    Result (Shown x role l r a b) :=
  match role with
  | .scope => return ⟨(fun _ h => nomatch h),(fun h => nomatch h),(fun _ h => nomatch h)⟩
  | .run ask => do
    let e ← execute x l r a b ask
    return ⟨(fun k h => by cases h; exact e),(fun h => nomatch h),(fun _ h => nomatch h)⟩
  | .relay => do
    let e ← sameRoutes x a b l.placed r.placed {}
    return ⟨(fun _ h => nomatch h),fun _ => e,(fun _ h => nomatch h)⟩
  | .nested n => do
    let e ← sameNested x a b l.placed r.placed {} n
    return ⟨(fun _ h => nomatch h),(fun h => nomatch h),(fun k h => by cases h; exact e)⟩

def check (x : Image) (s : Source) (l r : Inputs) (a b : ByteArray) : Result (Checked x s l r a b) := do
  let programs ← Compare.programs x a b {} l.all r.all
  let same ← CoreLink.need _ "binding, hash, RELRO or RELR settings differ"
  let start ← sameStart programs.first programs.second
  let routines ← CoreLink.need (s.hosted = true → programs.SameRoutines) "the libraries run different functions of their own at startup or exit"
  let unwind ← when_ _ (sameUnwind x a b {})
  let supply ← when_ _ (sameSupply x a b {})
  let interface ← when_ _ (LinkHistoryLookup.sign a b)
  return ⟨← roles x s.role l r a b,programs,same.down,start,routines.down,unwind,supply,interface⟩

def policy : Policy Source where
  prepare c fs := c.job.link fs
  compare c s a b := do
    let l ← inputs c s.reference
    let r ← inputs c s.native
    let k ← c.job.link s.reference
    let _ ← check k.image c.job l r a b
    return ()

end LinkHistoryClients.Planned
