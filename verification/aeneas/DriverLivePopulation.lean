import DriverEagerSelectedCaller
import DriverQuietReports
import DriverLoadedObjects

/-! Selection and indexed materialization at the same fresh GNU cut.
The selector's opaque object type can carry the entire shared file. The
other roles of the onepass MIR use distinct tags. A symbol token is an
opaque name identity, with repeated identities and list order preserved. -/
namespace DriverLivePopulation
open Aeneas Aeneas.Std Result
open DriverEagerPopulation (Calls allLive Ordinary)
open DriverLoadedObjects (View File Loaded materialize)
open LinkReference.Equivalence

variable {σ α : Type} [bald_input_materialize.Foreign σ]

abbrev Storage (σ : Type) [bald_input_materialize.Foreign σ] :=
  SharedTypes.bald_input_storage.LinkStorage (σ := σ)

inductive Operand (σ : Type) [bald_input_materialize.Foreign σ] where
  | file (f : File σ)
  | symbol (n : Nat)
  | worker (p : bald_par.Par)
  | arena (s : Storage σ)
  | records | analyze | plan | definition | lto

-- Use a separate model index so the two translated Foreign instances
-- coexist. Unreached foreign calls have no successful implementation.
inductive Model (σ : Type) where
  | tag

instance selectionTypes : bald_resolve_extract_types.Foreign (Model σ) := by
  constructor <;> exact Operand σ

instance selectionCalls : bald_resolve_extract_types.Calls (Model σ) := by
  constructor <;> intros <;> exact fail .undef

def labels (σ : Type) [bald_input_materialize.Foreign σ] : DriverEagerSelected.Labels (Model σ) :=
  ⟨id,fun _ => .definition,fun _ => .plan,fun _ => .lto⟩

structure Names where
  forced : List Nat
  extra : List Nat
  fits : forced.length + extra.length ≤ Usize.max

private def empty (A : Type) : Slice A := .from [] (by simp)

def roots (σ : Type) [bald_input_materialize.Foreign σ] (n : Names) :
    bald_resolve_extract_types.Roots (σ := Model σ) :=
  ⟨empty _, none, .from ((n.forced ++ n.extra).map Operand.symbol) (by simpa using n.fits),
   empty _, .from (n.forced.map Operand.symbol) (by simp; have := n.fits; omega),
   empty _, ⟨empty _, none, none, false, 0#usize, 0#usize, empty _, empty _⟩,
   false, false, false, false, false⟩

def word : Operand σ → UInt32
  | .file f => UInt32.ofNat f.origin.archive_name_len.val
  | _ => 0

def payload : Loaded σ → Option (Operand σ)
  | .Eager f => some (.file f)
  | _ => none

def blank (A : Type) (n : Names) : Calls A where
  undefined := n.forced
  select := fun _ => none
  writeExtractionReports := fun _ _ => none
  commandLineOK := false
  traceReturns := fun _ _ => false
  materializePreIndexed := fun _ _ _ => none

variable (v : View σ α) (par : bald_par.Par) (storage : Storage σ) (n : Names)

noncomputable def selector :=
  DriverEagerSelected.install (labels σ) (roots σ n) (n.extra.map Operand.symbol) word
    (.worker par) (.arena storage) .records .analyze (blank (Operand σ) n)

def files (xs : List α) := (xs.map v.file).map Operand.file

def Direct (xs : List α) :=
  ∀ x ∈ xs, (v.file x).origin.archive_name_len.val = 0 ∨
    (v.file x).origin.archive_name_len.val = 2147483648

theorem regular {xs : List α} (h : Direct v xs) :
    ∀ x ∈ files v xs, DriverOnepassRoute.Ordinary (word x) := by
  intro x mem
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hf
  rcases h a ha with eq | eq
  · left; rw [word,eq]; rfl
  · right; rw [word,eq]; rfl

theorem splitNames :
    (roots σ n).undefined.val = (roots σ n).forced.val ++ n.extra.map Operand.symbol := by
  simp [roots]

theorem mask {xs : List α} (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    (selector par storage n).select (files v xs) =
      some { live := allLive xs, whyRecords := [] } := by
  have hit := DriverEagerSelected.at_caller (labels σ) (roots σ n) (n.extra.map Operand.symbol)
    word (.worker par) (.arena storage) .records .analyze (blank (Operand σ) n) (files v xs)
    rfl (splitNames n) rfl (regular v direct) (by simpa [files] using small)
  simpa only [selector,files,allLive,List.length_map] using hit

theorem readBack (xs : List α) :
    ((xs.map v.file).map bald_input_materialize.bald_input_types.LoadedFile.Eager).mapM payload =
      some (files v xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.mapM_cons,ih]
    rfl

variable [bald_input_materialize.Calls σ]

/-- The selector takes its operands from the returned loaded vector.
Only production installs the indexed call, with the identical partial
materialization and output kind. -/
noncomputable def selecting : Calls α :=
  { blank α n with select := fun xs => do
      let (ys,_) ← materialize v par storage false false xs
      let os ← ys.val.mapM payload
      (selector par storage n).select os }

noncomputable def quiet (flags : DriverQuietReports.Flags) :=
  DriverQuietReports.routed flags (selecting v par storage n)

noncomputable def calls (flags : DriverQuietReports.Flags) :=
  DriverLoadedObjects.production v par storage .Executable (quiet v par storage n flags)

variable {xs : List α} {flags : DriverQuietReports.Flags}

theorem picked (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    (selecting v par storage n).select xs = some { live := allLive xs, whyRecords := [] } := by
  have size : xs.length ≤ Usize.max := small.trans (by scalar_tac)
  simp only [selecting,DriverLoadedObjects.direct v par storage false false xs size,
    Option.bind_eq_bind,Option.bind,alloc.vec.Vec.from_val,readBack,mask v par storage n direct small]

theorem normal (silent : DriverQuietReports.Quiet flags)
    (direct : Direct v xs) (small : xs.length ≤ U32.max) :
    Ordinary (quiet v par storage n flags) xs := by
  have fits : xs.length < 2^64 := small.trans_lt (by scalar_tac)
  exact DriverQuietReports.ordinary silent (selecting v par storage n) xs [] fits
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (picked v par storage n direct small)

#print axioms regular
#print axioms splitNames
#print axioms mask
#print axioms readBack
#print axioms picked
#print axioms normal
end DriverLivePopulation
