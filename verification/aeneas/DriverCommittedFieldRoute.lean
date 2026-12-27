import DriverProductionOutcome
import DriverProductionPublishStatic

/-! The static stage calls determine the bytes passed to complete_link.
As in DriverProductionOutcome we use one fresh destination, no build ID,
no cache, reports or callbacks, and normally returning calls. -/
namespace DriverCommittedField
open LinkReference.Equivalence LinkRoutes DriverProductionOutcome
open DriverProductionPublish DriverJobJoin
open Aeneas.Std (U64)

variable {i : Between} {c : Calls i.types} {x : Program i.types}
  {l : i.Sections × i.Addresses} {n : Nat} {one : Content} {frames tables headers : Stores}

/-- Only callee results at the selected program and layout. -/
structure Static (c : Calls i.types) (x : Program i.types) (l : i.Sections × i.Addresses)
    (n : Nat) (one : Content) (frames tables headers : Stores) : Prop where
  size : Stage.extent c x l.1 l.2 = some n
  contents : c.contents x.settings x.files x.binding l.1 l.2 = some one
  dynamic : c.dynamic x.settings x.files x.binding l.1 l.2 = some []
  unwind : c.unwind x.settings x.files x.binding l.1 l.2 = some frames
  symbols : c.tables x.settings x.files x.binding l.1 l.2 = some tables
  front : c.headers x.settings x.files x.binding l.1 l.2 = some headers

theorem scheduled (calls : Static c x l n one frames tables headers)
    (apart : Apart (stages one frames tables headers))
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros n) ts = some (es,b)) (t : i.Slots) :
    (driven c).write x t l = some b := by
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  rw [image,static_file one frames tables headers _ joined apart]
  simp only [driven,calls.size,Stage.apply,Stage.rewrite,Stage.headers,calls.contents,
    calls.dynamic,calls.unwind,calls.symbols,calls.front,Option.bind_eq_bind,
    Option.bind_some,Option.pure_def,Option.map_some]
  rfl

noncomputable section
open Publish (Disk)

/-- Both traces take their inputs from the staged candidate and release.
A failed release reaches rollback before any commit call. -/
def Paths (fs : Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (b : ByteArray) : Prop :=
  let staged := stage fs working b
  let swapped := (Publish.publish staged working path renameOk).isSome
  let completed := (release staged working path true fatal count renameOk).isSome
  swapped = renameOk ∧
  Transaction.publish swapped = some renameOk ∧
  completion true fatal count swapped = some
    (if fatal && count != 0#u64 then [.validate,.reports,.warnings,.veto,.failure]
     else [.validate,.reports,.warnings,.publish,if renameOk then .success else .failure]) ∧
  Aeneas.Control.traces Control_bald_native_runtime.fn_runtime
    (Runtime.view completed (if completed then Transaction.commit.getD false else false)) 32 =
    some [if fatal && count != 0#u64 || !renameOk then
      [.complete,.rollback,.disown,.failed] else [.complete,.commit,.accepted]]

theorem paths {fs : Disk} {working path : String}
    (distinct : path ≠ working) (fresh : fs path = none)
    (fatal : Bool) (count : U64) (renameOk : Bool) (b : ByteArray) :
    Paths fs working path fatal count renameOk b := by
  have swapped : (Publish.publish (stage fs working b) working path renameOk).isSome =
      renameOk := by
    cases renameOk
    · rw [Publish.failed]; rfl
    · obtain ⟨_,ran,_⟩ := Publish.installed
        (fs := stage fs working b) (working := working) (path := path) (b := b)
        (by simp [stage]) (by simp [stage,distinct,fresh])
      rw [ran]; rfl
  unfold Paths
  dsimp only
  rw [swapped,Transaction.publish_eq,completion_eq,Runtime.paths,Transaction.commit_eq]
  refine ⟨rfl,rfl,rfl,?_⟩
  rw [release_eq]
  cases fatal && count != 0#u64 <;> simp only [Bool.not_false, Bool.not_true,
    Bool.and_true, Bool.and_false, ite_true, Bool.false_eq_true, ite_false, swapped] <;>
    cases renameOk <;> rfl

/-- The file predicate is evaluated on bytes read back by name. -/
def Delivered (fs : Disk) (working path : String) (fatal : Bool) (count : U64)
    (renameOk : Bool) (result : Option ByteArray) (b : ByteArray) (field : ByteArray → Prop) :
    Prop :=
  let actual := run fs working path fatal count renameOk result
  result = some b ∧ Paths fs working path fatal count renameOk b ∧
  (actual.isSome ↔ (fatal = false ∨ count = 0#u64) ∧ renameOk = true) ∧
  (((fatal = true ∧ count ≠ 0#u64) ∨ renameOk = false) → actual = none) ∧
  ∀ out, actual = some out →
    out path = some b ∧ (∀ bytes, out path = some bytes → field bytes) ∧
    out working = none ∧ ∀ p, p ≠ working → p ≠ path → out p = fs p

variable (options : i.Settings → LinkFinish.Options)
local notation "driver" => route c options

theorem deliverScheduled (named : i.Settings → String) (fatal : i.Settings → Bool)
    {files args t}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none)
    (calls : Static c x l n one frames tables headers)
    (apart : Apart (stages one frames tables headers))
    {ts es b} (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers)
      (zeros n) ts = some (es,b))
    {fs : Disk} {working : String}
    (distinct : named x.settings ≠ working) (fresh : fs (named x.settings) = none)
    (count : U64) (renameOk : Bool) {field : ByteArray → Prop} (read : field b) :
    Delivered fs working (named x.settings) (fatal x.settings) count renameOk
      (Stage.link driver files args) b field := by
  have written : (driven driver).write x t l = some b := scheduled calls apart exec t
  obtain ⟨same,iff⟩ := criterion c options named fatal chosen scanned placed off
    distinct fresh count renameOk
  refine ⟨(lastCall c options chosen scanned placed off).trans written,
    paths distinct fresh _ _ _ _,by simpa only [written,Option.isSome_some,
      true_and] using iff,fun bad => refused _ _ _ _ _ _ _ (.inr bad),?_⟩
  intro out done
  have shown := (same out done).trans written
  obtain ⟨_,_,gone,_,_,frame⟩ := successful distinct fresh done
  refine ⟨shown,?_,gone,frame⟩
  intro bytes atName
  rwa [Option.some.inj (atName.symm.trans shown)]

/-- Failure before staging gives no committed outcome. This does not
assert that the post-write rollback blocks run on an earlier error. -/
theorem writerFailed {files args t}
    (chosen : (driven driver).select files args = some x)
    (scanned : (driven driver).scan x = some t)
    (placed : (driven driver).place x t = some l)
    (off : (options x.settings).buildId = none)
    (bad : Stage.extent c x l.1 l.2 = none ∨
      c.contents x.settings x.files x.binding l.1 l.2 = none ∨
      c.dynamic x.settings x.files x.binding l.1 l.2 = none ∨
      c.unwind x.settings x.files x.binding l.1 l.2 = none ∨
      c.tables x.settings x.files x.binding l.1 l.2 = none ∨
      c.headers x.settings x.files x.binding l.1 l.2 = none)
    (fs : Disk) (working path : String) (fatal : Bool) (count : U64) (renameOk : Bool) :
    run fs working path fatal count renameOk (Stage.link driver files args) = none := by
  apply refused
  left
  rw [lastCall c options chosen scanned placed off]
  change (driven c).write x t l = none
  rcases bad with h | h | h | h | h | h <;>
    simp [driven,Stage.apply,Stage.rewrite,Stage.headers,h]

#print axioms scheduled
#print axioms paths
#print axioms deliverScheduled
#print axioms writerFailed
end
end DriverCommittedField
