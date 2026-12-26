import LinkReferenceJob
import LinkReferenceInvocation

/-! The three early .leave guards in DriverPaths.driver and preparing.
This is a guard model by inspection. It assumes the checked GNU command
is passed through, direct input expansion and the cache read see this
snapshot, and successful Rust object reads agree on the section directory.
It does not infer cache freshness from the absence of --incremental. -/
namespace LinkReference.Equivalence.DriverFreshExits
open CoreLink (Files)
open Relr.Elf

inductive UnitKind where
  | object (archiveLength : Nat) (dependent : Bool)
  | ir | member | dso (copyNeeded : Bool)
  deriving DecidableEq

def gcc (name : List Nat) : Bool :=
  [".gnu.lto_",".gnu.offload_lto_.opts"].any fun p => (p.toList.map Char.toNat).isPrefixOf name

/-- parse_object_or_lto and the Probe walk in bald-input-parse-tables.
Use sh_name in the section string table, including non-allocated sections.
A failed read supplies no evidence for the object path. -/
def eager (b : ByteArray) : Option UnitKind := do
  let magic := (List.range 4).map (bytes b)
  if magic == [66,67,192,222] || magic == [222,192,23,11] then return .ir
  let info ← (Objects.readInfoAs 8 1 b).toOption
  let strings ← info.sections[Objects.sectionNames b]?
  guard (strings.kind == 3)
  let names ← info.sections.toList.mapM fun s =>
    (Objects.nameAt b strings (number b (number b 40 8 + 64*s.index) 4)).toOption
  if names.any gcc then return .ir
  return .object 0 (info.sections.any (·.kind == 0x6fff4c04))

def plain (b : ByteArray) := eager b = some (.object 0 false)

/-- The two additions before has_original_ir. The initial storage is new,
so the dependency flag can only come from the expanded objects. Leave
the results of library search and DT_NEEDED copying unconstrained. -/
def population (raw libraries copies : List UnitKind) : List UnitKind :=
  let units := if raw.any (fun | .object _ d => d | _ => false) then raw ++ libraries else raw
  if units.any (fun | .dso d => d | _ => false) then units ++ copies else units

def originalIR (us : List UnitKind) := us.contains .ir

def directRaw (us : List UnitKind) :=
  decide (8192 ≤ us.count .member) && !originalIR us

/-- Plan::open tests both the origin and the extraction view before
opening a session. Even a hit in the derived store cannot bypass this. -/
def retained (us : List UnitKind) (hit : Bool) : Bool :=
  if us.all (fun | .object n _ => n == 0 | _ => false) then false else hit

inductive Repair where
  | lazyPatch | nullLink | patch | replace
  deriving DecidableEq

/-- Overapproximate successful cache proofs, independently at each
fast_relink site. Lazy recovery requires loaded() even with a recovery
record. The null and patch probes require loaded() in fast-relink-cache.
A Full verdict still goes through replace_relink::prepare. -/
structure Probe where
  lazyRecovery : Bool
  lazyOK : Bool
  nullOK : Bool
  patchOK : Bool
  replaceOK : Bool

def repair (loaded incremental : Bool) (p : Probe) : Option Repair :=
  if p.lazyRecovery && loaded && p.lazyOK then some .lazyPatch
  else if loaded && p.nullOK then some .nullLink
  else if loaded && p.patchOK then some .patch
  else if incremental && p.replaceOK then some .replace
  else none

/-- The default in bald-args-incremental, with other eligibility and
debug probes abstracted. Explicit requests have priority over -s. -/
def incremental (j : Command.Job) (request : Option Bool) (eligible : Bool) : Bool :=
  request.getD (eligible && !(j.finish.strip == .all))

inductive Pool where
  | caller | bootstrap | post
  deriving DecidableEq

structure State where
  /-- Resolved cache file, if enabled. Includes the default user cache. -/
  cache : Option String
  decode : ByteArray → Bool
  eligible : Bool
  probes : Pool → Probe
  libraries : List UnitKind
  copies : List UnitKind
  selectionHit : Bool

def loaded (fs : Files) (s : State) :=
  (s.cache.bind fs.read).any s.decode

/-- Fixed command shape, variable object bytes. There is no explicit
incremental request or environment override in this invocation. -/
def argv : List String := ["-static","-s","-z","noexecstack","-o","out","a.o","b.o"]
def driver := Invocation.driver "ld.bfd"

/-- Only used for the literal, response-free words above, where none
of the option values can be mistaken for a switch. -/
def request (words : List String) : Option Bool :=
  words.foldl (fun prev w => match w with
    | "--incremental" | "-incremental" => some true
    | "--no-incremental" | "-no-incremental" => some false
    | _ => prev) none

structure Fresh (fs : Files) (s : State) : Prop where
  missing : s.cache.bind fs.read = none
  output : fs.read "out" = none
  left : ∃ b, fs.read "a.o" = some b ∧ plain b
  right : ∃ b, fs.read "b.o" = some b ∧ plain b

def operand : ScriptSource.Item → Option String
  | .input (.file path flags) => if flags.searched then none else some path
  | _ => none

def inputs (fs : Files) (s : State) (j : Command.Job) : Option (List UnitKind) := do
  let paths ← j.inputs.mapM operand
  let raw ← paths.mapM fun path => (fs.read path).bind eager
  return population raw s.libraries s.copies

structure Guards (fs : Files) (s : State) (j : Command.Job) : Prop where
  disabled : incremental j (request argv) s.eligible = false
  cold : loaded fs s = false
  full : ∀ pool, repair (loaded fs s) (incremental j (request argv) s.eligible) (s.probes pool) = none
  units : ∃ us, inputs fs s j = some us ∧ originalIR us = false ∧
    directRaw us = false ∧ retained us s.selectionHit = false

theorem guards {fs s} {j : Command.Job} (fresh : Fresh fs s) (strip : j.finish.strip = .all)
    (paths : j.inputs.mapM operand = some ["a.o","b.o"]) :
    Guards fs s j := by
  have off : incremental j (request argv) s.eligible = false := by
    rw [show request argv = none from rfl]
    unfold incremental
    rw [strip]
    cases s.eligible <;> rfl
  have cold : loaded fs s = false := by simp [loaded,fresh.missing]
  refine ⟨off,cold,fun pool => ?_,?_⟩
  · simp [repair,cold,off]
  obtain ⟨a,ha,ea⟩ := fresh.left
  obtain ⟨b,hb,eb⟩ := fresh.right
  refine ⟨[.object 0 false,.object 0 false],?_,rfl,rfl,rfl⟩
  unfold plain at ea eb
  unfold inputs
  rw [paths]
  simp [ha,hb,ea,eb]
  rfl

#print axioms guards
end LinkReference.Equivalence.DriverFreshExits
