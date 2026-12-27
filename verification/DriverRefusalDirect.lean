import DriverRefusal
import DriverProductionMissingPair

/-! For the executable direct-object model, discharge the diagnostic and
winner checks from their implementations. Only input and symbol
correspondence remains. The suffix is irrelevant to this field. -/
namespace LinkReference.Equivalence.DriverRefusal.Direct
open SystemLink SystemLink.Meaning DriverProductionMissing DriverMissingStrong
open DriverTwicePair (rows)
open DriverTwiceBind (ordered)
open DriverGnuDomain.MissingPair.Direct (rowsOf references)
open CoreLink (Files Snapshot)
open LinkRoutes
open DriverRouteEvidence.Witness (args)
open DriverGnuDomain
set_option maxRecDepth 100000

abbrev StageProgram := LinkRoutes.Program DriverTwicePair.Model.types.types

def calls := withDiagnostic (DriverTwicePair.Model.stages false) (DriverProductionMissing.check rowsOf (·.files))

variable {fs : Files} {xs : List String} {q : Choosing}

theorem table (x : StageProgram) {p : Selection} (symbols : Symbols p (rowsOf x)) :
    RowsAgree p (rowsOf x) := by
  refine ⟨?_,⟨rfl,rfl,rfl⟩,symbols⟩
  intro i g row rank _
  unfold rowsOf DriverGnuDomain.MissingPair.Direct.diagnosticTable at row ⊢
  simp only [List.getElem?_toArray] at row
  exact List.mem_filterMap.mpr ⟨(g,i),List.mem_zipIdx_iff_getElem?.mpr row,by simp [rank]⟩

/-- No assumptions on the returned binding or diagnostic status. Only
objects that were successfully read must supply the surviving offers. -/
theorem binding (read : ∀ us, Ideal.objects calls fs xs = some us → rows us = ordered q) :
    DriverTwiceBind.Corresponds calls fs xs q id id := by
  cases h : Ideal.shards calls fs xs with
  | none =>
    constructor
    · intro g hg; rw [h] at hg; cases hg
    · intro g w hg; rw [h] at hg; cases hg
    · intro x paths us d g w result _ _ _ hg; rw [h] at hg; cases hg
  | some g =>
    have made := h
    simp only [Ideal.shards,Option.bind_eq_bind,Option.bind_eq_some_iff] at made
    obtain ⟨⟨_,_⟩,_,us,objs,eq⟩ := made
    have same : rows us = g := Option.some.inj eq
    rw [← same,read us objs] at h
    obtain ⟨globals,updates,diagnostics⟩ := DriverTwiceBind.model
      (fs := fs) (xs := xs) (chosen := q) h
    exact ⟨globals,updates,diagnostics⟩

structure Inputs (fs : Files) (xs : List String) : Prop where
  parsed : ∀ j, HandsFor inv fs xs j → ∀ src o inputs,
    (System.opened j : Snapshot _).run fs = .ok (src,o,inputs) → Covers o = true → o.multiple = false →
    (∀ x ∈ (supplied o inputs).flatMap Lazy.flatten, ∀ l b, x ≠ .shared l b) ∧
    ∀ q, Pass o inputs q → ∀ us, Ideal.objects calls fs xs = some us → rows us = ordered q
  selected : ∀ p, AsksSystemFor inv fs xs p → ∀ x, LinkRoutes.Stage.inputs calls fs xs = some x →
    p.options.static = true ∧ (∀ u ∈ p.link.source.files, regular u.bytes = true) ∧
    x.files = p.link.source.files.toList ∧
    (∀ f n, Live.Place p.link.source f n → p.link.source.dropped[f]!.contains n = false) ∧
    Symbols p (rowsOf x) ∧
    ∀ a ∈ p.atoms, ∀ r ∈ a.data.relocs, Early p (p.link.key a.file r.symbol)

theorem checks (h : Inputs fs xs) : Checks calls inv fs xs rowsOf (·.files) where
  observe p ask x sel := by
    obtain ⟨static,raw,files,drops,symbols,early⟩ := h.selected p ask x sel
    refine ⟨static,⟨rfl,?_⟩,table x symbols,?_,fun _ => selected ask raw,early⟩
    · intro d _ f n place
      rw [drops f n place]; rfl
    · intro f lt
      rw [files,Array.getElem?_toList]
      exact ⟨p.link.source.files[f]!,by simp [lt],rfl⟩
  diagnose x _ ok := by
    change finish (diagnose (rowsOf x) (references x.files x.live)) = some () at ok
    unfold diagnose at ok
    split at ok
    · assumption
    · cases ok
  bind j hands src o inputs opened covered strict := by
    obtain ⟨plain,read⟩ := h.parsed j hands src o inputs opened covered strict
    exact ⟨plain,fun q pass => ⟨id,id,binding (read q pass)⟩⟩

theorem refuses {m : Meanings StageProgram _root_.Unit (_root_.Unit × _root_.Unit)}
    (mode : m.invocation = inv) (h : ∀ fs xs, m.on fs xs → Inputs fs xs) :
    Refuses (driven calls) m := by
  intro fs xs here bad
  rw [mode] at bad
  exact clash (checks (h fs xs here)) bad

/-- Both failures occur on the same calls, before the inert suffix.
The duplicate already supplies an unconditional ClashesFor witness. -/
theorem examples :
    (driven calls).link DriverGnuDomain.MissingPair.files DriverRouteEvidence.Witness.args = none ∧
    ClashesFor inv DriverGnuDomain.Clash.files DriverRouteEvidence.Witness.args ∧
    (driven calls).link DriverGnuDomain.Clash.files DriverRouteEvidence.Witness.args = none := by
  refine ⟨DriverProductionMissing.pair.2.2.1,DriverGnuDomain.Clash.clashes,?_⟩
  apply DriverTwiceBind.refused DriverTwicePair.twice (binding ?_)
  intro us read
  cases Option.some.inj ((DriverTwicePair.Model.parsed false).symm.trans read)
  exact DriverTwiceBind.pairRows

/-- Extra files in a snapshot do not affect either failure. The direct
model consults exactly these two paths. -/
def Pair (fs : Files) (xs : List String) : Prop :=
  xs = args ∧ fs.read "b.o" = some LinkShared.second ∧
    (fs.read "a.o" = some MissingPair.first ∨ fs.read "a.o" = some LinkShared.second)

private theorem same {left right : Files}
    (a : left.read "a.o" = right.read "a.o") (b : left.read "b.o" = right.read "b.o") :
    (driven calls).link left args = (driven calls).link right args := by
  have inputs : LinkRoutes.Stage.inputs calls left args = LinkRoutes.Stage.inputs calls right args := by
    have cmd (d : Files) : calls.openInputs d args = some ((),["a.o","b.o"]) := rfl
    have selected : calls.select left () ["a.o","b.o"] = calls.select right () ["a.o","b.o"] := by
      change (["a.o","b.o"].mapM fun p => (left.read p).map (p,·)) =
        (["a.o","b.o"].mapM fun p => (right.read p).map (p,·))
      simp only [List.mapM_cons,List.mapM_nil,a,b]
    simp only [LinkRoutes.Stage.inputs,cmd,Option.bind_eq_bind,Option.bind,selected]
  rw [driven_link,driven_link]
  unfold LinkRoutes.Stage.link
  rw [inputs]

theorem snapshots (pair : Pair fs xs) : (driven calls).link fs xs = none := by
  obtain ⟨rfl,b,a⟩ := pair
  rcases a with a | a
  · exact (same (right := MissingPair.files) a b).trans examples.1
  · exact (same (right := Clash.files) a b).trans examples.2.2

theorem pair_refuses {m : Meanings StageProgram _root_.Unit (_root_.Unit × _root_.Unit)}
    (on : m.on = Pair) : Refuses (driven calls) m :=
  fun _ _ here _ => snapshots (on ▸ here)

theorem inhabited : ∃ fs xs, Pair fs xs ∧ ClashesFor inv fs xs :=
  ⟨Clash.files,args,⟨rfl,rfl,.inr rfl⟩,Clash.clashes⟩

#print axioms snapshots
#print axioms pair_refuses
#print axioms inhabited
#print axioms table
#print axioms binding
#print axioms checks
#print axioms refuses
#print axioms examples
end LinkReference.Equivalence.DriverRefusal.Direct
