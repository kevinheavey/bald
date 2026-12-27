import DriverIntakeBothRows

/-! Project only supported normal paths. An absent regular output
corresponds to symlink_metadata Err. The 32 MiB control takes the two
different start functions and covers a returned error only. -/
namespace LinkReference.Equivalence.DriverIntakeBoth
open DriverDriveSites DriverDriveSetup DriverProductionObserve
open Control_bald_elf_memory Control_bald_output_policy
open Aeneas.Control Data

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

/-- Same schedule ABI, with the bb3 false edge to the ordinary
LayoutPrepopulate::start pointer at bb5. -/
def plainRows (p : Aeneas.Control.Program) (t : Table) : Bool :=
  walk p t 0 none [
    ⟨0, .straight, [⟨"_7", .use (.copy "_5.0" .bool)⟩,
      ⟨"_8", .use (.copy "_5.1" .bool)⟩,
      ⟨"_9", .use (.copy "_5.2" .bool)⟩,
      ⟨"_10", .use (.copy "_6.0" .usize)⟩,
      ⟨"_11", .use (.copy "_6.1" .bool)⟩,
      ⟨"_13", .use (.copy "_4" .usize)⟩,
      ⟨"_14", .use (.copy "_10" .usize)⟩,
      ⟨"_15", .use (.copy "_3.0" .usize)⟩,
      ⟨"_12", .call "bald_output_policy::memory::{bald_output_policy::memory::MemoryPolicy}::smt_prepopulate_workers" [(.read "bald_output_policy::memory::PRODUCTION" .other), (.move "_13" .usize), (.move "_14" .usize), (.move "_15" .usize), (.constant "const bald_elf_memory::full_smt_helper_host")]⟩], 0⟩,
    ⟨1, .flag "move _17" false, [⟨"_17", .use (.copy "_11" .bool)⟩], 0⟩,
    ⟨3, .flag "move _19" false, [⟨"_19", .use (.copy "_8" .bool)⟩], 0⟩,
    ⟨5, .straight, [⟨"_21", .use (.constant "const bald_output_prepopulate::{bald_output_prepopulate::LayoutPrepopulate}::start<'31, '32>")⟩,
      ⟨"_16", .other "fn_def_to_fn_ptr(move _21)"⟩], 0⟩,
    ⟨6, .straight, [], 0⟩,
    ⟨7, .straight, [⟨"_22", .use (.copy "_16" .other)⟩,
      ⟨"_25", .other "&(*_1)"⟩,
      ⟨"_24", .call "bald_output_io::{bald_output_io::OutputTransaction}::staging" [(.move "_25" .other)]⟩], 0⟩,
    ⟨8, .straight, [⟨"_23", .other "&(*_24)"⟩,
      ⟨"_26", .other "&(*_2) with_metadata(read _2.metadata)"⟩,
      ⟨"_27", .use (.copy "_3" .other)⟩,
      ⟨"_28", .use (.copy "_12" .usize)⟩,
      ⟨"_29", .use (.copy "_7" .bool)⟩,
      ⟨"_30", .use (.copy "_9" .bool)⟩,
      ⟨"_0", .indirect (.move "_22" .other) [(.move "_23" .other), (.move "_26" .other), (.move "_27" .other), (.move "_28" .usize), (.move "_29" .bool), (.move "_30" .bool)]⟩], 0⟩,
    ⟨9, .straight, [], 0⟩]

def prior : Bool :=
  let cert := priorRows fn_start data_fn_start false true (advice ≥ 32 <<< 20)
    (min advice (8 <<< 30) < 512 <<< 20) false
  enterRows fn_start data_fn_start false "core::result::Result::Ok" &&
    (cert .panic || cert .wrap) && adjustRows fn_adjust data_fn_adjust (4 > 4) &&
    plainRows fn_schedule data_fn_schedule

theorem priorOK : prior = true := by decide +kernel

variable {ε H X Stage G : Type}

structure IOArgs (ε H X Stage : Type) extends Output ε H X Stage where
  start : Stage → String → Nat × Nat → Nat → Bool → Bool → Except ε (Option H)
  keep : String → Bool

variable (io : IOArgs ε H X Stage) (tx : X) (estimate : Option UInt64)

/-- Absent output reaches bb185 without reading the strip operand.
Reuse the shared absent certificate. The old DriverDriveSetup.layout function's
present-output clause is restricted to stripped requests. -/
def startAt (metadata : Option Nat) (stripped : Bool) : Option (Except ε (Option H)) :=
  match metadata, stripped with
  | some size, false =>
    if size = advice ∧ immediate paths.length ∧ prior then
      match io.start (io.staging tx) "out" (size,size) 4 false true with
      | .error e => if residualRows fn_start data_fn_start then some (.error e) else none
      | .ok _ => none
    else none
  | _, _ => DriverDriveSetup.layout io.toOutput tx 1 estimate metadata

/-- Track _36 and the inspected Result on the generated CFG. The
separate-debug-file field is absent on these words. -/
def prepare (x : BaldStage.Settings) (metadata : Option Nat) :=
  if DriverDriveSetup.caller then
    (prepSites (stripDebug x) (stripAll x)).execute
      (fun pc (s : Bool × Except ε (Option H)) => match pc with
        | 12 => some (true,s.2)
        | 14 => (split none io.keep).map (·,s.2)
        | 22 => (startAt io tx estimate metadata s.1).map (s.1,·)
        | 23 => some s
        | _ => none) (fun _ => none) (false,.ok none)
  else none

attribute [local irreducible] DriverDriveSetup.layout DriverDriveSetup.caller startAt prepare immediate prior
  residualRows split prepopulate

theorem executed (b : Bool) (metadata : Option Nat) :
    prepare io tx estimate (settings b) metadata =
      (startAt io tx estimate metadata b).map (b,·) := by
  rw [prepare,callerOK,(flags b).2.2.1,(flags b).2.1,preFlow]
  cases b
  · change ((split none io.keep).map (fun v => (v, Except.ok (ε := ε) (none : Option H)))).bind (fun s => ((startAt io tx estimate metadata s.1).map (s.1,·)).bind some) = _
    rw [noSplit]
    change ((startAt io tx estimate metadata false).map (false,·)).bind some = _
    cases startAt io tx estimate metadata false <;> rfl
  · change ((startAt io tx estimate metadata true).map (true,·)).bind some = _
    cases startAt io tx estimate metadata true <;> rfl

theorem stripped (metadata : Option Nat) :
    (prepare io tx estimate (settings true) metadata).map Prod.snd =
      prepopulate io.toOutput tx false estimate metadata := by
  rw [executed,preResult]
  have old : startAt io tx estimate metadata true = DriverDriveSetup.layout io.toOutput tx 1 estimate metadata := by
    cases metadata <;> rw [startAt] <;> simp
  rw [old]
  cases DriverDriveSetup.layout io.toOutput tx 1 estimate metadata <;> rfl

theorem missing (b : Bool) :
    prepare io tx estimate (settings b) none = some (b,.ok none) := by
  rw [executed]
  have same : startAt io tx estimate none b = DriverDriveSetup.layout io.toOutput tx 1 estimate none := by rw [startAt]; simp
  rw [same,← preResult _ _ false,DriverDriveSetup.fresh]
  rfl

theorem legacyError (e : ε)
    (bad : io.start (io.staging tx) "out" (advice,advice) 4 false true = .error e) :
    prepare io tx estimate (settings false) (some advice) = some (false,.error e) := by
  rw [executed,startAt]
  simp only [immediateOK,priorOK,and_self,ite_true,bad,residualOK]
  rfl

variable (s : Aux ε G)

/-- Match the actual argv, pass through unsupported paths, erase the
handle only at the Aux boundary. -/
def installAt (b : Bool) : Aux ε G :=
  {s with setup := fun disk args =>
    if args = (settings b).words then
      let metadata := (disk.read (command b).output).map ByteArray.size
      ((prepare io tx estimate (settings b) metadata).map (erase ∘ Prod.snd)).getD (s.setup disk args)
    else s.setup disk args}

theorem unchanged : installAt io tx estimate s true =
    install io.toOutput tx false estimate s := by
  unfold installAt install
  simp only [← Option.map_map, stripped]
  rfl

theorem readyAt (b : Bool) {fs : CoreLink.Files} (absent : fs.read "out" = none) :
    (installAt io tx estimate s b).setup fs (words b) = .ok () := by
  have outPath : (command b).output = "out" := by cases b <;> rfl
  have raw : (settings b).words = words b := rfl
  simp only [installAt,raw,ite_true,outPath,absent,Option.map_none,missing]
  rfl

#print axioms priorOK
#print axioms executed
#print axioms stripped
#print axioms missing
#print axioms legacyError
#print axioms unchanged
#print axioms readyAt
end LinkReference.Equivalence.DriverIntakeBoth
