import Control_bald_output_stage

/-! The ordinary Linux installation of a staged file under a fresh name.
The extracted graph comes from the output-stage entry of transaction.manifest.
Its parameters are _1 (working file) and _2 (selected destination). -/
namespace DriverProductionOutcome.Publish
open Aeneas.Control Control_bald_output_stage

inductive Event where
  | stat | kind | compareKind | rename | branch | vacant | residual | unexpected
  deriving DecidableEq, Repr

/-- Check the argument flow as well as the calls. In particular a rename
of the destination to the staging name does not count as installation. -/
private def observe (b : Block) : List Event :=
  match b.ops.filter (fun op => match op with | .drop _ => false | _ => true) with
  | [.assign "_4" "copy _2", .call "_3" f] =>
    if f == "std::fs::symlink_metadata<&'132 std::path::Path>[core::convert::{impl core::convert" ++
        "::AsRef<U> for &'_0 T}<'132, std::path::Path, std::path::Path>[std::path::{impl core" ++
        "::convert::AsRef<std::path::Path> for std::path::Path}]](move _4)" then
      [.stat] else [.unexpected]
  | [.assign "_7" "&(_3 as variant core::result::Result::Err)._0", .assign "_5" "&shallow _3",
      .assign "_11" "&(*_7)", .call "_10" f] =>
    if f == "core::io::error::{core::io::error::Error}::kind<'146>(move _11)" then [.kind] else [.unexpected]
  | [.assign "_9" "&_10", .assign "_111" "read bald_output_stage::publish::{promoted_const}<'148, '149>",
      .assign "_12" "&(*_111)", .call "_8" f] =>
    if f == "core::io::error::{impl core::cmp::PartialEq<core::io::error::ErrorKind> for core::io" ++
        "::error::ErrorKind}::eq<'157, '158>(move _9, move _12)" then
      [.compareKind] else [.unexpected]
  | [.assign "_6" "move (_3 as variant core::result::Result::Err)._0",
      .assign "_15" "&(*_1) with_metadata(read _1.metadata)",
      .assign "_16" "&(*_2) with_metadata(read _2.metadata)",
      .call "_14" "bald_output_rename::rename<'194, '195>(move _15, move _16)"] => [.rename]
  | [.call "_13" f] =>
    if f == "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<()," ++
        " core::io::error::Error>(move _14)" then
      [.branch] else [.unexpected]
  | [.assign "_20" "core::option::Option::None {  }",
      .assign "_0" "core::result::Result::Ok { _0: move _20 }"] => [.vacant]
  | [.assign "_17" "move (_13 as variant core::ops::control_flow::ControlFlow::Break)._0",
      .assign "_18" "move _17", .call "_0" f] =>
    if f == "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for" ++
        " core::result::Result<T, F>}::from_residual<core::option::Option<std::path::PathBuf>," ++
        " core::io::error::Error, core::io::error::Error>[core::convert::{impl core::convert" ++
        "::From<T> for T}<core::io::error::Error>](move _18)" then
      [.residual] else [.unexpected]
  | [.assign "_19" "copy (_13 as variant core::ops::control_flow::ControlFlow::Continue)._0"] => []
  | [] => []
  | _ => [.unexpected]

/-- sys::symlink_metadata returns Err(NotFound), the promoted ErrorKind
test succeeds, and Try::branch uses the result of the single OS rename.
These choices leave the successors and all return values to the graph. -/
def absentView (ok : Bool) : View Event where
  emit pc b :=
    match pc, b.exit with
    | 1, .switch (.variant "_3") .. | 134, .switch (.value "move _8") ..
    | 137, .switch (.variant "_13") .. => observe b
    | 1, _ | 134, _ | 137, _ => [.unexpected]
    | _, _ => observe b
  onEdge pc edge :=
    let take := match pc with
      | 1 => Choice.arm "core::result::Result::Err"
      | 134 => .arm "true"
      | 137 => .arm (if ok then "core::ops::control_flow::ControlFlow::Continue"
                      else "core::ops::control_flow::ControlFlow::Break")
      | _ => .jump
    if edge == take then some [] else none

def events (ok : Bool) : List Event :=
  [.stat,.kind,.compareKind,.rename,.branch,if ok then .vacant else .residual]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem checked (ok : Bool) :
    traces fn_swap (absentView ok) 24 = some [events ok] := by
  cases ok <;> decide +kernel

theorem exact_trace (ok : Bool) (w : List Event) :
    Returns fn_swap (absentView ok) w ↔ w = events ok := by
  rw [traces_exact (checked ok),List.mem_singleton]

/-- Regular files by distinct directory entry. A missing destination is
reported as NotFound, and no competing changes intervene. The Linux
rename primitive moves the source bytes on success. On error this route
returns no publication, leaving cleanup to the transaction. -/
abbrev Disk := String → Option ByteArray

private def execute (working path : String) (ok : Bool) (fs : Disk) : List Event → Option Disk
  | .rename :: rest => do
    let b ← fs working
    guard (fs path).isNone
    let next := fun p => if p = path then some b else if p = working then none else fs p
    execute working path ok (if ok then next else fs) rest
  | [.vacant] => some fs
  | .residual :: _ | .unexpected :: _ | [] => none
  | _ :: rest => execute working path ok fs rest

/-- Execute the unique normal trace of the generated program. -/
def publish (fs : Disk) (working path : String) (renameOk : Bool) : Option Disk := do
  let [w] ← traces fn_swap (absentView renameOk) 24 | none
  execute working path renameOk fs w

theorem failed (fs : Disk) (working path : String) :
    publish fs working path false = none := by
  unfold publish
  rw [checked]
  cases h : fs working <;> cases g : fs path <;> simp [events,execute,h,g]

theorem installed {fs : Disk} {working path : String} {b : ByteArray}
    (staged : fs working = some b) (absent : fs path = none) :
    ∃ out, publish fs working path true = some out ∧ out path = some b ∧
      out working = none ∧ ∀ p, p ≠ working → p ≠ path → out p = fs p := by
  have distinct : working ≠ path := by
    intro h
    rw [h,absent] at staged
    contradiction
  unfold publish
  rw [checked]
  refine ⟨fun p => if p = path then some b else if p = working then none else fs p,
    ?_,by simp,by simp [distinct],fun p w d => by simp [w,d]⟩
  simp [events,execute,staged,absent,guard]

theorem success {fs out : Disk} {working path : String} {ok : Bool} {b : ByteArray}
    (staged : fs working = some b) (absent : fs path = none)
    (ran : publish fs working path ok = some out) :
    ok = true ∧ out path = some b ∧ out working = none ∧
      ∀ p, p ≠ working → p ≠ path → out p = fs p := by
  cases ok with
  | false => rw [failed] at ran; contradiction
  | true =>
    obtain ⟨_,h,shown⟩ := installed staged absent
    cases Option.some.inj (h.symm.trans ran)
    exact ⟨rfl,shown⟩

#print axioms exact_trace
#print axioms failed
#print axioms installed
#print axioms success
end DriverProductionOutcome.Publish
