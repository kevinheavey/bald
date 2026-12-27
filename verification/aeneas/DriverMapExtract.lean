import Control_bald_output_prepare

namespace DriverMapExtract
open Aeneas.Control Aeneas.Control.Data Control_bald_output_prepare
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def exitAt (pc : Nat) : Option Exit := (fn_mapOutput[pc]?.join).map Block.exit

/-!
Regenerate the imported module with scripts/aeneas-control.sh, setting both
CARGO_PROFILE_DEV_OVERFLOW_CHECKS and CARGO_PROFILE_DEV_DEBUG_ASSERTIONS to
true and then false. Use control_environment, frontend --ullbc --dest "$out"
-- --locked --no-default-features --lib -p bald-output-prepare, then run
control_program from the output directory with these two manifest lines:

    output-prepare +mapOutput bald_output_prepare::map_output
    output-prepare +covers map_output*closure#4*

This is a normal-flow projection. Drops do not unwind or modify live
operands. References preserve the observed values. The input class below
specializes the library calls, including the two infallible conversions
on x86_64. No allocator or filesystem result is consumed.
-/

/-- Names of the three numeric inputs to the two comparisons. -/
inductive Word where
  | total | sym | capacity
  deriving DecidableEq, Repr

inductive Predicate where
  | gt (x y : Word)
  | ge (x y : Word)
  deriving DecidableEq, Repr

inductive Decision where
  | reject
  | fresh | grow | usePrepared
  | branch (test : Predicate) (yes no : Decision)
  deriving DecidableEq, Repr

/-- Check the actual FnOnce body, including the dereference, slice length
and order of operands. Capacity denotes the length reported by the slice. -/
def coverage : Option Predicate := do
  guard (fn_covers.toList.map (·.map Block.exit) ==
    [some (.jump 1), some (.jump 2), some .ret, none])
  guard (data_fn_covers.row? 0 == some [
    ⟨"_3", .use (.move "_2.0" .other)⟩, ⟨"_7", .other "&(*_3)"⟩,
    ⟨"_6", .call "memmap2::{impl core::ops::deref::Deref<[u8]> for memmap2::MmapMut}::deref"
      [.move "_7" .other]⟩])
  guard (data_fn_covers.row? 1 == some [
    ⟨"_5", .other "&(*_6) with_metadata(read _6.metadata)"⟩,
    ⟨"_4", .call "core::slice::{[T]}::len" [.move "_5" .other]⟩])
  let [⟨"_8", .use (.copy "(*_1._0)" .usize)⟩,
       ⟨"_0", .binary op (.move "_4" .usize) (.move "_8" .usize)⟩] ← data_fn_covers.row? 2 | none
  match op with
  | .ge => return .ge .capacity .total
  | .gt => return .gt .capacity .total
  | _ => none

/-- Symbols for live values of this prefix only. The then closures are
never run on a fresh image. Missing operands fail the projection. -/
inductive V where
  | raw (x : Word) | converted (x : Word) | mapped (x : Word)
  | continued (x : Word) | size (x : Word)
  | file | prepared | borrowed | capture | predicate | sections | padding
  | flag (b : Bool) | test (p : Predicate)
  | skipped | transposed | ranges | internal | err | existing
  | growCall | mapCall | unknown
  deriving DecidableEq, Repr

abbrev Env := List (String × V)

def get (e : Env) (s : String) : V := (e.lookup s).getD .unknown

def readArg (e : Env) : Arg → V
  | .copy s _ | .move s _ | .read s _ => get e s
  | .bool b => .flag b
  | _ => .unknown

def input : Env := [
  ("_2.total_size", .raw .total), ("_2.symtab_off", .raw .sym),
  ("_2.section_bytes", .sections), ("_2.prepared_map", .prepared),
  ("_2.file", .file), ("_2.reused", .flag false), ("_2.sparse_output", .flag false)]

def call (has : Bool) (name : String) (args : List V) : Option V :=
  match name, args with
  | "core::convert::num::ptr_try_from_impls::{impl core::convert::TryFrom<u64, core::num::error::TryFromIntError> for usize}::try_from",
      [.raw x] => some (.converted x)
  | "core::result::{core::result::Result<T, E>}::map_err", [.converted x, _] => some (.mapped x)
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",
      [.mapped x] => some (.continued x)
  | "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch",
      [.transposed] => some .ranges
  | "bald_error::internal", [_] => some .internal
  | "core::bool::{bool}::then", [.flag false, _] => some .skipped
  | "core::option::{core::option::Option<core::result::Result<T, E>>}::transpose",
      [.skipped] => some .transposed
  | "core::option::{core::option::Option<T>}::as_ref", [.prepared] => some .borrowed
  | "core::option::{core::option::Option<T>}::is_some_and", [.borrowed, .predicate] =>
      if has then coverage.map V.test else some (.flag false)
  | "core::num::{u64}::saturating_sub", [.raw .total, .sections] => some .padding
  | "bald_output_prepare::grow_prepared_mapping", [.existing, .file, .size .total] => some .growCall
  | "memmap2::{memmap2::MmapMut}::map_mut", [.file] => some .mapCall
  | _, _ => none

/-- The two thresholds come from SPARSE_PADDING and output::PRODUCTION.
Only specialize the policy when the size conjunct alone rules out a
reservation, independently of the coverage answer. -/
structure Config where
  has : Bool
  largeGap : Bool
  largeFile : Bool

def rhs (cfg : Config) (e : Env) : Rhs → Option V
  | .use a => some (readArg e a)
  | .binary .gt (.move a .usize) (.move b .usize) => do
      let .size x := get e a | none
      let .size y := get e b | none
      return .test (.gt x y)
  | .binary .ge (.move a .u64) (.read "bald_output_prepare::SPARSE_PADDING" .u64) => do
      guard (get e a == .padding)
      return .flag cfg.largeGap
  | .other "&_6" => some (get e "_6")
  | .other "&(*_5)" => some (get e "_5")
  | .other "&_19" => if get e "_19" == .size .total then some .capture else none
  | .construct "bald_output_prepare::map_output::{closure#4}<'659, '660, '661, '662>" none [a] => do
      guard (readArg e a == .capture)
      return .predicate
  | .construct "core::result::Result<bald_output_prepare::MappedOutput, anyhow::Error>" (some 1) [a] => do
      guard (readArg e a == .internal)
      return .err
  | .call "bald_output_policy::output::{bald_output_policy::output::OutputPolicy}::late_fallocate"
      [.read "bald_output_policy::output::PRODUCTION" .other, a, b, c] => do
      guard (readArg e a == .flag false && readArg e b == get e "_63" && readArg e c == .raw .total)
      guard (!cfg.largeFile)
      return .flag false
  | .call name args => call cfg.has name (args.map (readArg e))
  | .other _ | .construct .. => some .unknown
  | _ => none

def write (cfg : Config) (e : Env) (w : Write) : Option Env := do
  let v ← rhs cfg e w.value
  return (w.place,v) :: e

def arm (cases : List (String × Nat)) (fallback : Option Nat) (key : String) :=
  cases.lookup key <|> fallback

def variant (has : Bool) (e : Env) (s : String) : Option (String × Env) :=
  let cont := "core::ops::control_flow::ControlFlow::Continue"
  let present := "core::option::Option::Some"
  let field := fun name => "(" ++ s ++ " as variant " ++ name ++ ")._0"
  match get e s with
  | .continued x => some (cont, (field cont, .size x) :: e)
  | .ranges => some (cont, e)
  | .prepared =>
      if has then some (present, (field present, .existing) :: e)
      else some ("core::option::Option::None", e)
  | _ => none

/-- Follow actual exits. Explore both successors for symbolic tests.
Accept only the error return, a mapping call with checked arguments, or
the move of the original mapping into the local used for output. -/
def walk (cfg : Config) : Nat → Nat → Env → Option Decision
  | 0, _, _ => none
  | fuel+1, pc, before => do
    let row ← data_fn_mapOutput.row? pc
    let e ← row.foldlM (write cfg) before
    let edge ← exitAt pc
    let lengths := get e "_19" == .size .total && get e "_28" == .size .sym
    match get e "_109", get e "_121", get e "_117" with
    | .growCall, _, _ => do guard lengths; return .grow
    | _, .mapCall, _ => do guard lengths; return .fresh
    | _, _, .existing => do guard lengths; return .usePrepared
    | _, _, _ =>
      match edge with
      | .jump n => walk cfg fuel n e
      | .ret => do
        guard (lengths && get e "_0" == .err)
        return .reject
      | .switch (.variant s) cs fb => do
        let (key, env) ← variant cfg.has e s
        walk cfg fuel (← arm cs fb key) env
      | .switch (.value s) cs fb => do
        let yes ← arm cs fb "true"
        let no ← arm cs fb "false"
        guard (s.startsWith "move ")
        match get e (s.drop 5).toString with
        | .flag b => walk cfg fuel (if b then yes else no) e
        | .test p => return .branch p (← walk cfg fuel yes e) (← walk cfg fuel no e)
        | _ => none
      | _ => none

def extract (has : Bool) := walk ⟨has, false, false⟩ 48 0 input

theorem absent : extract false = some (.branch (.gt .sym .total) .reject .fresh) := by
  decide +kernel

theorem present : extract true = some (.branch (.gt .sym .total) .reject
    (.branch (.ge .capacity .total) .usePrepared .grow)) := by
  decide +kernel

/-- Fresh, sparse_output=false. The prepared length is the slice length
of the owned MmapMut, stable until moved. The platform has 64-bit usize.
Only the two cutoff values are needed from outside this extraction. -/
structure Request where
  total : Nat
  sym : Nat
  sections : Nat
  prepared : Option Nat
  deriving Repr

def Ordinary (r : Request) : Prop :=
  0 < r.total ∧ r.total < 1048576 ∧ r.sym < 2^64 ∧ r.sections < 2^64 ∧
  (∀ n, r.prepared = some n → n < 2^64)

def value (r : Request) : Word → Nat
  | .total => r.total
  | .sym => r.sym
  | .capacity => r.prepared.getD 0

def test (r : Request) : Predicate → Bool
  | .gt x y => decide (value r x > value r y)
  | .ge x y => decide (value r x ≥ value r y)

def selectDecision (r : Request) : Decision → Decision
  | .branch p y n => if test r p then selectDecision r y else selectDecision r n
  | d => d

def run (r : Request) : Option Decision := do
  guard (r.total < 2^64 && r.sym < 2^64)
  let cfg := Config.mk r.prepared.isSome (decide (r.total - r.sections ≥ 268435456))
    (decide (r.total ≥ 1048576))
  return selectDecision r (← walk cfg 48 0 input)

theorem choice (r : Request) (h : Ordinary r) :
    run r = some (if r.sym > r.total then .reject else
      match r.prepared with
      | none => .fresh
      | some n => if r.total ≤ n then .usePrepared else .grow) := by
  obtain ⟨_, small, fits, _, _⟩ := h
  have total : r.total < 2^64 := by omega
  have gap : ¬ r.total - r.sections ≥ 268435456 := by omega
  have fileSize : ¬ r.total ≥ 1048576 := by omega
  unfold run
  simp only [total, fits, gap, fileSize, decide_true, decide_false, Bool.and_self]
  cases hp : r.prepared with
  | none =>
    have tree := absent
    unfold extract at tree
    simp [guard, tree, selectDecision, test, value]
  | some n =>
    have tree := present
    unfold extract at tree
    simp [guard, tree, selectDecision, test, value, hp]

theorem bounds (r : Request) (h : Ordinary r) :
    0 < r.total ∧ r.total < 2^64 ∧
    (run r = some .reject ↔ r.total < r.sym) ∧
    (run r ≠ some .reject → r.sym ≤ r.total ∧ r.sym + (r.total - r.sym) = r.total) := by
  rw [choice r h]
  have small := h.2.1
  refine ⟨h.1, by omega, ?_, ?_⟩
  · split
    · exact iff_of_true rfl (by omega)
    · cases r.prepared with
      | none => simp_all
      | some n =>
        change some (if r.total ≤ n then Decision.usePrepared else .grow) = some .reject ↔ _
        split <;> simp_all
  · split
    · exact fun no => (no rfl).elim
    · intro _
      omega

/-- A nonempty fresh image, equality at both boundaries, one byte
too little prepared space, and a bad offset even with space to spare. -/
theorem controls :
    run ⟨8192, 6144, 4096, none⟩ = some .fresh ∧
    run ⟨8192, 8192, 4096, some 8192⟩ = some .usePrepared ∧
    run ⟨8192, 6144, 4096, some 8191⟩ = some .grow ∧
    run ⟨8192, 8193, 4096, some 16384⟩ = some .reject ∧
    run ⟨8192, 8193, 4096, none⟩ = some .reject := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [choice]
    · rfl
    · simp [Ordinary]

#print axioms absent
#print axioms present
#print axioms choice
#print axioms bounds
#print axioms controls

end DriverMapExtract
