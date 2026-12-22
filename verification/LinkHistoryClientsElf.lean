import LinkHistoryClients
import LinkHistoryLookupSignature
import LinkReferenceDynamicRuntimeHandlers

/-! Client recipes for independent x86-64 glibc and shared-library
layouts. There is no alternate-provider default. Each side must supply
its entire dependency list from its own current directory. -/
namespace LinkHistoryClients.Elf
open LinkReference.Dynamic LinkReference.Dynamic.RuntimeCompare
open LinkDelta.Dynamic
open LinkHistoryDynamic (Project)
open Relr.Elf

inductive Mode where
  | functions
  | library
  | language
  | startup
  deriving DecidableEq

structure Source where
  mode : Mode
  name : LinkReference.Name
  objects : List ByteArray
  now : Bool := false
  runpath : Option LinkReference.Name := none
  output : OutputOptions := {}

abbrev Client := Recipe Source

inductive Task where
  | functions (j : Job)
  | library (x : TlsUse.Image) (labels : List RuntimeLabel)
  | language (x : TlsStartup.Image)
  | startup (x : TlsStartup.Image)

def Task.target : Task → Target
  | .functions j => .ordinary j
  | .library x _ => .consumer x
  | .language x => .language x
  | .startup x => .tlsStartup x

def Task.subject : Task → Option Subject
  | .functions _ => none
  | .library x labels => some (.mixed ⟨x,0,[],[],[],none,labels⟩ true)
  | .language x => some (.mixed x true)
  | .startup x => some (.mixed x false)

structure Inputs where
  direct : List ByteArray
  runtime : List ByteArray

def Inputs.all (i : Inputs) := i.direct ++ i.runtime

def inputs (c : Client) (fs : Files) : Except String Inputs := do
  return ⟨← c.direct.mapM (readLibraryAt fs),← c.runtime.mapM (readLibraryAt fs)⟩

def prepare (s : Source) (i : Inputs) : Except String Task := do
  match s.mode with
  | .functions =>
    need (i.all.isEmpty) "expected a leaf function library"
    let j ← prepareMany s.name none none s.objects [] [] s.now s.runpath {} .ordinary s.output
    return .functions j
  | .library =>
    let (x,src) ← TlsUse.assemble s.name s.objects i.direct s.now s.runpath s.output i.runtime
    return .library x src.labels
  | .language =>
    return .language (← SharedLanguage.prepare s.name s.objects i.direct i.runtime s.now
      s.runpath s.output none)
  | .startup =>
    return .startup (← TlsStartup.prepare s.name s.objects i.direct s.now s.runpath s.output
      none i.runtime)

/-- Direct TLS modules and ordinary DSOs are stored in separate
collections. Keep all their bytes, the direct order by SONAME, and the
exact runtime-only suffix. In particular no suffix can silently default
to the corresponding reference files. -/
def Exact (i : Inputs) (x : TlsUse.Image) :=
  let ordinary := x.job.libraries.take (x.direct.length - x.modules.length)
  (Application.identities i.direct).toOption = some x.direct ∧
  x.direct.length = i.direct.length ∧
  ((x.modules.map (·.file.data)) ++ ordinary.map (·.bytes.data)).Perm (i.direct.map (·.data)) ∧
  (Application.runtimeOnly x).map (·.data) = i.runtime.map (·.data)

instance (i x) : Decidable (Exact i x) := by
  unfold Exact
  infer_instance

structure Runtime (x : Subject) (l r : Inputs) (a b : ByteArray) where
  program : Unwind.Agreement x b
  current : program.reference.data = a.data
  supplied : program.application.inputs.map (·.data) = r.all.map (·.data)
  first : Exact l (Application.original x)
  second : Exact r program.application.other

def runtime (x : Subject) (l r : Inputs) (a b : ByteArray) :
    Except String (Runtime x l r a b) := do
  let z ← Unwind.compare x b r.all
  if h : z.reference.data = a.data ∧ z.application.inputs.map (·.data) = r.all.map (·.data) ∧
      Exact l (Application.original x) ∧ Exact r z.application.other then
    return ⟨z,h.1,h.2.1,h.2.2.1,h.2.2.2⟩
  throw "different executable, direct or runtime-only files"

inductive Checked (l r : Inputs) (a b : ByteArray) : Task → Type where
  | leaf {j} (cert : LinkHistoryDynamic.Agreement j b [] .provider)
      (same : cert.reference.data = a.data) (alone : r.all.isEmpty) :
      Checked l r a b (.functions j)
  | app {t x} (subject : t.subject = some x) (cert : Runtime x l r a b) :
      Checked l r a b t

def inspect (t : Task) (l r : Inputs) (a b : ByteArray) : Except String (Checked l r a b t) := do
  match h : t.subject with
  | some x => return .app h (← runtime x l r a b)
  | none =>
    match k : t with
    | .functions j =>
      let c ← LinkHistoryDynamic.compare j b [] .provider
      if ok : c.reference.data = a.data ∧ r.all.isEmpty then
        return (by rw [k]; exact .leaf c ok.1 ok.2)
      throw "different function library"
    | _ => throw "missing runtime subject"

def expose (s : Source) (a b : ByteArray) :
    Except String (PLift (s.mode ≠ .startup → Nonempty (LinkHistoryLookup.Signature a b))) := do
  if h : s.mode = .startup then return ⟨fun no => (no h).elim⟩
  let cert ← LinkHistoryLookup.sign a b
  return ⟨fun _ => ⟨cert⟩⟩

def policy : Policy Source where
  prepare c fs := do return (← prepare c.job (← inputs c fs)).target
  compare c s a b := do
    let l ← inputs c s.reference
    let r ← inputs c s.native
    let task ← prepare c.job l
    let _ ← inspect task l r a b
    let _ ← expose c.job a b
    return ()

end LinkHistoryClients.Elf
