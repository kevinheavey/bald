import Control_bald_output_io
import Control_bald_output_stage

/-! One touched, staged file, no pending report, no protection callback, no
post-publication records. These are the ordinary transaction inputs to
OutputTransaction::publish. The destination was absent, so a successful
Staging::publish has no displaced entry. In transaction.manifest also select
`output-stage staging bald_output_stage::staging::{bald_output_stage::staging::Staging}::publish` and
`output-io location bald_output_io::{bald_output_io::Location}::publish`.
-/
namespace DriverProductionOutcome.Transaction
open Aeneas.Control Control_bald_output_io Control_bald_output_stage

inductive Event where
  | swap | unstage | forward | location | install | mappings | take | restage
  | replace | restore | working | skip | republish | retain | clear | release | seal
  | locked | branch | empty | ok | err
  deriving DecidableEq, Repr

private abbrev Input := Test × String

/-- Follow the actual successor for each discriminant. Unused observations,
a different switch, an absent edge or exhaustion all reject the path. -/
private def walk (p : Program) (emit : Nat → Option Event) :
    Nat → Nat → List Input → Option (List Event)
  | 0, _, _ => none
  | n+1, pc, tests => do
    let some b ← p[pc]? | none
    let rest ← match b.exit with
      | .jump dest => walk p emit n dest tests
      | .switch test arms other => do
        let (expected, value) :: more := tests | none
        guard (test == expected)
        let dest ← arms.lookup value <|> other
        walk p emit n dest more
      | .ret => if tests.isEmpty then some [] else none
      | .abort => none
    return (emit pc).toList ++ rest

private def someTag := "core::option::Option::Some"
private def noneTag := "core::option::Option::None"
private def okTag := "core::result::Result::Ok"
private def errTag := "core::result::Result::Err"

/-- Location::publish replaces the old state with Published before it
inspects it. The staged case yields the working path. Already published
outputs restore the same state and yield no path. -/
def location (staged : Bool) :=
  let observe : Nat → Option Event := fun
    | 0 => some .replace
    | 3 => some .restore
    | 4 => some .skip
    | 10 => some .working
    | _ => none
  walk fn_location observe 12 0 [(.variant "_2",
    if staged then "bald_output_io::Location::Staged" else "bald_output_io::Location::Published")]

private def stagingOp : Nat → Option Event
  | 0 => some .swap
  | 2 => some .unstage
  | 9 => some .forward
  | _ => none

def staging (ok : Bool) :=
  walk fn_staging stagingOp 16 0
    ((.variant "(*_11)", if ok then okTag else errTag) ::
      if ok then [(.variant "((*_11) as variant core::result::Result::Ok)._0", noneTag)] else [])

private def renameOp : Nat → Option Event
  | 25 => some .location
  | 30 => some .install
  | 6 => some .mappings
  | 7 => some .take
  | 58 => some .restage
  | 8 => some .ok
  | 66 => some .err
  | _ => none

/-- The branch on the working path is supplied by Location::publish.
Only a successful installation reaches a second iterator call. Failure
returns immediately with the working name restored. -/
def visit (staged ok : Bool) : Option (List Event) := do
  let loc ← location staged
  let inputs ← match loc.getLast? with
    | some .working => some ([(Test.variant "_40",someTag),
        (.variant "_42",if ok then okTag else errTag)] ++
        if ok then [(.variant "(_42 as variant core::result::Result::Ok)._0",noneTag),
                    (.variant "_15",noneTag)] else [])
    | some .skip => some [(.variant "_40",noneTag), (.variant "_15",noneTag)]
    | _ => none
  walk fn_rename renameOp 48 0 ((.variant "_15",someTag) :: (.value "move _19","false") :: inputs)

def rename := visit true

def commitPath (ok : Bool) :=
  let observe : Nat → Option Event := fun
    | 0 => some .republish
    | 3 => some .retain
    | 5 => some .err
    | 23 => some .clear
    | 25 => some .release
    | 27 => some .seal
    | 29 => some .ok
    | _ => none
  walk fn_commit observe 20 0 [(.variant "_3",if ok then okTag else errTag)]

private def publishOp : Nat → Option Event
  | 39 => some .locked
  | 40 => some .branch
  | 44 => some .empty
  | 46 => some .ok
  | 88 => some .err
  | _ => none

def outer (ok : Bool) :=
  walk Control_bald_output_io.fn_publish publishOp 24 0
    ([(.variant "(*_3)",noneTag), (.variant "_34",if ok then
      "core::ops::control_flow::ControlFlow::Continue" else "core::ops::control_flow::ControlFlow::Break")] ++
      if ok then [(.value "move _42","true")] else [])

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

private def ops (p : Program) (pc : Nat) : List Op :=
  (p[pc]?.join.map Block.ops).getD []

/-- The wrapper passes working then final, unstages the final path and
returns the very same Result that the underlying publish supplied. -/
theorem staging_sites :
    (ops fn_staging 0).take 3 = [
      .assign "_5" "&(*_2) with_metadata(read _2.metadata)",
      .assign "_6" "&(*_3) with_metadata(read _3.metadata)",
      .call "_4" "bald_output_stage::publish<'22, '23>(move _5, move _6)"] ∧
    (ops fn_staging 2).take 3 = [
      .assign "_9" "&(*_1)",
      .assign "_10" "&(*_3) with_metadata(read _3.metadata)",
      .call "_8" (
        "bald_output_stage::staging::{bald_output_stage::staging::Staging}::unstage<'31, '32>(mo\
        ve _9, move _10)")] ∧
    (ops fn_staging 3).take 1 = [
      .assign "_11" "&_4"] ∧
    (ops fn_staging 9).take 1 = [
      .assign "_0" "move _4"] :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- Follow the selected iterator item through both PathBuf borrows. The
original working path is restored on error. Only the end of the loop
releases the held views and takes the post-publication queue. -/
theorem rename_sites :
    (ops fn_rename 0).take 5 = [
      .assign "_3" "noretag move _2.0",
      .assign "_4" "&mut (*_3).touched",
      .assign "_5" "&mut (*_3).displaced",
      .assign "_6" "&mut (*_3).after_publish",
      .assign "_7" "&mut (*_3).mappings"] ∧
    (ops fn_rename 10).take 2 = [
      .assign "_18" "move (_15 as variant core::option::Option::Some)._0",
      .assign "_20" "&(*_18).rollback"] ∧
    (ops fn_rename 25).take 2 = [
      .assign "_41" "&two-phase-mut (*_18).location",
      .call "_40" "bald_output_io::{bald_output_io::Location}::publish<'274>(move _41)"] ∧
    (ops fn_rename 27).take 1 = [
      .assign "_39" "move (_40 as variant core::option::Option::Some)._0"] ∧
    (ops fn_rename 28).take 4 = [
      .assign "_43" "&(*_1._0).staging",
      .assign "_47" "&_39",
      .assign "_46" "&(*_47)",
      .call "_45" (
        "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::dere\
        f<'341>(move _46)")] ∧
    (ops fn_rename 29).take 4 = [
      .assign "_44" "&(*_45) with_metadata(read _45.metadata)",
      .assign "_51" "&(*_18).path",
      .assign "_50" "&(*_51)",
      .call "_49" (
        "std::path::{impl core::ops::deref::Deref<std::path::Path> for std::path::PathBuf}::dere\
        f<'345>(move _50)")] ∧
    (ops fn_rename 30).take 2 = [
      .assign "_48" "&(*_49) with_metadata(read _49.metadata)",
      .call "_42" (
        "bald_output_stage::staging::{bald_output_stage::staging::Staging}::publish<'356, '357, \
        '358>(move _43, move _44, move _48)")] ∧
    (ops fn_rename 56).take 3 = [
      .assign "_64" "move (_42 as variant core::result::Result::Err)._0",
      .assign "_66" "move _39",
      .assign "_65" "bald_output_io::Location::Staged { working: move _66 }"] ∧
    (ops fn_rename 58).take 1 = [
      .assign "(*_18).location" "move _65"] ∧
    (ops fn_rename 66).take 1 = [
      .assign "_0" "core::result::Result::Err { _0: move _67 }"] ∧
    (ops fn_rename 6).take 2 = [
      .assign "_86" "&two-phase-mut (*_7)",
      .call "_85" "bald_output_unmap::held::{bald_output_unmap::held::HeldViews}::publish<'198>(move _86)"] ∧
    (ops fn_rename 7).take 2 = [
      .assign "_88" "&two-phase-mut (*_6)",
      .call "_87" (
        "core::mem::take<'266, alloc::vec::Vec<(alloc::boxed::Box<(dyn for<'_0_2> core::ops::fun\
        ction::FnOnce<(&'_0_2 bald_par::Par,), Output = ()> + core::marker::Send + '231)>, alloc\
        ::boxed::Box<(dyn core::ops::function::FnOnce<(), Output = ()> + core::marker::Send + '2\
        33)>)>>[alloc::vec::{impl core::default::Default for alloc::vec::Vec<T>}<(alloc::boxed::\
        Box<(dyn for<'_0_3> core::ops::function::FnOnce<(&'_0_3 bald_par::Par,), Output = ()> + \
        core::marker::Send + '234)>, alloc::boxed::Box<(dyn core::ops::function::FnOnce<(), Outp\
        ut = ()> + core::marker::Send + '236)>)>](move _88)")] ∧
    (ops fn_rename 8).take 1 = [
      .assign "_0" "core::result::Result::Ok { _0: move _87 }"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Check the lock receiver and closure capture, the Result consumed by
Try::branch, and both return values of OutputTransaction::publish. -/
theorem outer_sites :
    (ops fn_publish 0).take 1 = [
      .assign "_3" "&(*_1).artifact_check"] ∧
    (ops fn_publish 39).take 4 = [
      .assign "_36" "&(*_1).state",
      .assign "_38" "&(*_1)",
      .assign "_37" (
        "bald_output_io::{bald_output_io::OutputTransaction}::publish::{closure#2} { _0: move _38 }"),
      .call "_35" (
        "bald_par::{bald_par::Mutex<T>}::with<'445, bald_output_io::TransactionState, core::resu\
        lt::Result<alloc::vec::Vec<(alloc::boxed::Box<(dyn for<'_0_2> core::ops::function::FnOnc\
        e<(&'_0_2 bald_par::Par,), Output = ()> + core::marker::Send + '352)>, alloc::boxed::Box\
        <(dyn core::ops::function::FnOnce<(), Output = ()> + core::marker::Send + '354)>)>, anyh\
        ow::Error>, bald_output_io::{bald_output_io::OutputTransaction}::publish::{closure#2}<'3\
        55, '356, '357, '358, '359>>[for<'_0_1> bald_output_io::{bald_output_io::OutputTransacti\
        on}::publish::{impl core::ops::function::FnOnce<(&'_5 mut bald_output_io::TransactionSta\
        te,)> for bald_output_io::{bald_output_io::OutputTransaction}::publish::{closure#2}<'_0, \
        '_1, '_2, '_3, '_4>}<'355, '356, '357, '358, '359, '365>, {built_in impl core::marker::S\
        end for bald_output_io::{bald_output_io::OutputTransaction}::publish::{closure#2}<'355, \
        '356, '357, '358, '359>}](move _36, move _37)")] ∧
    (ops fn_publish 40).take 1 = [
      .call "_34" (
        "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch<a\
        lloc::vec::Vec<(alloc::boxed::Box<(dyn for<'_0_2> core::ops::function::FnOnce<(&'_0_2 ba\
        ld_par::Par,), Output = ()> + core::marker::Send + '452)>, alloc::boxed::Box<(dyn core::\
        ops::function::FnOnce<(), Output = ()> + core::marker::Send + '454)>)>, anyhow::Error>(m\
        ove _35)")] ∧
    (ops fn_publish 42).take 2 = [
      .assign "_41" "move (_34 as variant core::ops::control_flow::ControlFlow::Continue)._0",
      .assign "_33" "move _41"] ∧
    (ops fn_publish 44).take 2 = [
      .assign "_43" "&_33",
      .call "_42" (
        "alloc::vec::{alloc::vec::Vec<T>}::is_empty<'574, (alloc::boxed::Box<(dyn for<'_0_2> cor\
        e::ops::function::FnOnce<(&'_0_2 bald_par::Par,), Output = ()> + core::marker::Send + '5\
        66)>, alloc::boxed::Box<(dyn core::ops::function::FnOnce<(), Output = ()> + core::marker\
        ::Send + '568)>), alloc::alloc::Global>(move _43)")] ∧
    (ops fn_publish 46).take 2 = [
      .assign "_44" "()",
      .assign "_0" "core::result::Result::Ok { _0: move _44 }"] ∧
    (ops fn_publish 88).take 3 = [
      .assign "_39" "move (_34 as variant core::ops::control_flow::ControlFlow::Break)._0",
      .assign "_40" "move _39",
      .call "_0" (
        "core::result::{impl core::ops::try_trait::FromResidual<core::result::Result<!, E>> for \
        core::result::Result<T, F>}::from_residual<(), anyhow::Error, anyhow::Error>[core::conve\
        rt::{impl core::convert::From<T> for T}<anyhow::Error>](move _40)")] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem location_sites :
    (ops fn_location 0).take 3 = [
      .assign "_3" "&two-phase-mut (*_1)",
      .assign "_4" "bald_output_io::Location::Published {  }",
      .call "_2" "core::mem::replace<'6, bald_output_io::Location>(move _3, move _4)"] ∧
    (ops fn_location 2).take 2 = [
      .assign "_7" "move _2",
      .assign "_8" "move _7"] ∧
    (ops fn_location 3).take 1 = [
      .assign "(*_1)" "move _8"] ∧
    (ops fn_location 4).take 1 = [
      .assign "_0" "core::option::Option::None {  }"] ∧
    (ops fn_location 10).take 3 = [
      .assign "_5" "move (_2 as variant bald_output_io::Location::Staged).working",
      .assign "_6" "move _5",
      .assign "_0" "core::option::Option::Some { _0: move _6 }"] :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem commit_sites :
    (ops fn_commit 0).take 3 = [
      .assign "_4" "&_1",
      .assign "_5" "&(*_2)",
      .call "_3" "bald_output_io::{bald_output_io::OutputTransaction}::publish<'22, '23>(move _4, move _5)"] ∧
    (ops fn_commit 2).take 4 = [
      .assign "_6" "move (_3 as variant core::result::Result::Err)._0",
      .assign "_8" "move _6",
      .assign "_10" "move _1",
      .call "_9" "alloc::boxed::{alloc::boxed::Box<T>}::new<bald_output_io::OutputTransaction>(move _10)"] ∧
    (ops fn_commit 3).take 1 = [
      .assign "_7" "bald_output_io::CommitFailure { error: move _8, transaction: move _9 }"] ∧
    (ops fn_commit 5).take 1 = [
      .assign "_0" "core::result::Result::Err { _0: move _7 }"] ∧
    (ops fn_commit 22).take 2 = [
      .assign "_14" "&two-phase-mut _1.state",
      .call "_13" "bald_par::{bald_par::Mutex<T>}::get_mut<'29, bald_output_io::TransactionState>(move _14)"] ∧
    (ops fn_commit 23).take 2 = [
      .assign "_12" "&two-phase-mut (*_13)",
      .call "_11" (
        "core::mem::take<'35, bald_output_io::TransactionState>[bald_output_io::{impl core::\
        default::Default for bald_output_io::TransactionState}](move _12)")] ∧
    (ops fn_commit 24).take 3 = [
      .assign "_18" "&mut _11.mappings",
      .assign "_17" "&two-phase-mut (*_18)",
      .call "_16" (
        "core::mem::take<'42, bald_output_unmap::held::HeldViews>[bald_output_unmap::held::\
        {impl core::default::Default for bald_output_unmap::held::HeldViews}](move _17)")] ∧
    (ops fn_commit 25).take 1 = [
      .call "_15" "bald_output_unmap::held::{bald_output_unmap::held::HeldViews}::commit(move _16)"] ∧
    (ops fn_commit 26).take 4 = [
      .assign "_20" "move _11.displaced",
      .assign "_23" "&mut _1.staging",
      .assign "_22" "&two-phase-mut (*_23)",
      .call "_21" (
        "core::mem::take<'53, bald_output_stage::staging::Staging>[bald_output_stage::staging::\
        {impl core::default::Default for bald_output_stage::staging::Staging}](move _22)")] ∧
    (ops fn_commit 27).take 1 = [
      .assign "_19" "bald_output_io::CommittedOutputs { displaced: move _20, _staging: move _21 }"] ∧
    (ops fn_commit 29).take 1 = [
      .assign "_0" "core::result::Result::Ok { _0: move _19 }"] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem location_trace (staged : Bool) : location staged =
    some (if staged then [.replace,.working] else [.replace,.restore,.skip]) := by
  cases staged <;> rfl

theorem published_trace (ok : Bool) :
    visit false ok = some [.location,.mappings,.take,.ok] := by
  rfl

theorem commit_trace (ok : Bool) : commitPath ok =
    some (if ok then [.republish,.clear,.release,.seal,.ok] else [.republish,.retain,.err]) := by
  cases ok <;> rfl

theorem staging_trace (ok : Bool) : staging ok = some [.swap,.unstage,.forward] := by
  cases ok <;> rfl

theorem rename_trace (ok : Bool) : rename ok =
    some (if ok then [.location,.install,.mappings,.take,.ok] else [.location,.install,.restage,.err]) := by
  cases ok <;> rfl

theorem outer_trace (ok : Bool) : outer ok =
    some (if ok then [.locked,.branch,.empty,.ok] else [.locked,.branch,.err]) := by
  cases ok <;> rfl

private def result : Option Event → Option Bool
  | some .ok => some true
  | some .err => some false
  | _ => none

/-- Propagate only the result actually forwarded or returned by each
operation. The transaction's Try discriminant comes from the closure. -/
def publish (swapOk : Bool) : Option Bool := do
  let wrapper ← staging swapOk
  guard (wrapper.getLast? == some .forward)
  let closure ← rename swapOk
  let accepted ← result closure.getLast?
  let transaction ← outer accepted
  result transaction.getLast?

theorem publish_eq (swapOk : Bool) : publish swapOk = some swapOk := by
  unfold publish
  rw [staging_trace]
  cases swapOk <;> simp [rename_trace, outer_trace, result, guard]

/-- Commit calls publish again. For an already published output the
closure makes no second filesystem call, whatever its result would be.
The same outer Try controls whether the transaction is cleared or kept. -/
def afterPublish (unused : Bool) : Option Bool := do
  let closure ← visit false unused
  let accepted ← result closure.getLast?
  let transaction ← outer accepted
  let republished ← result transaction.getLast?
  let path ← commitPath republished
  result path.getLast?

theorem afterPublish_eq (unused : Bool) : afterPublish unused = some true := by
  unfold afterPublish
  rw [published_trace]
  simp [outer_trace, commit_trace, result]

def commit := afterPublish false

theorem commit_eq : commit = some true := afterPublish_eq false

#print axioms location_sites
#print axioms commit_sites
#print axioms location_trace
#print axioms published_trace
#print axioms commit_trace
#print axioms afterPublish_eq
#print axioms commit_eq
#print axioms staging_sites
#print axioms rename_sites
#print axioms outer_sites
#print axioms staging_trace
#print axioms rename_trace
#print axioms outer_trace
#print axioms publish_eq
end DriverProductionOutcome.Transaction
