import DriverDiagLiveUse

/-! The diagnostic extraction calls the relocation iterator through its
foreign interface. State only its constructor and single-step equations.
The list and the terminating iteration are consequences of those equations. -/
namespace LinkReference.Equivalence.DriverRefusalRows
open Aeneas Aeneas.Std Result bald_undefined_diagnose
open bald_undefined_collect bald_elf_abi bald_reloc_records
open bald_input_types (ObjectFile)
open DriverDiagnosticRoom DriverDiagLive
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The two arms of bald-reloc-records/src/iter.rs. CompactRela is
opaque in this extraction, so its field decoder is a parameter. -/
structure IteratorLaws (σ : Type) [Foreign σ] [Calls σ] where
  expand : CompactRela (σ := σ) → Rela
  full : ∀ s,
    Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter (σ := σ) (.Full s) = ok (.Full ⟨s,0⟩)
  compact : ∀ s,
    Shared0Relocations.Insts.CoreIterTraitsCollectIntoIteratorRelaIter.into_iter (σ := σ) (.Compact s) = ok (.Compact ⟨s,0⟩)
  nextFull : ∀ it, iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (σ := σ) (.Full it) = (do
    let (r,rest) ← core.slice.iter.IteratorSliceIter.next it
    ok (r,.Full rest))
  nextCompact : ∀ it, iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (σ := σ) (.Compact it) = (do
    let (r,rest) ← core.slice.iter.IteratorSliceIter.next it
    ok (r.map expand,.Compact rest))

variable (a : IteratorLaws σ)

private theorem walk {α : Type} (s : Slice α) (f : α → Rela)
    (wrap : core.slice.iter.Iter α → iter.Iter (σ := σ))
    (step : ∀ it, iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (σ := σ) (wrap it) = (do
      let (r,rest) ← core.slice.iter.IteratorSliceIter.next it
      ok (r.map f,wrap rest))) :
    ∀ (xs : List α) i, s.val.drop i = xs → Yields (wrap ⟨s,i⟩) (xs.map f) := by
  intro xs
  induction xs with
  | nil =>
    intro i h
    apply Yields.nil (it' := wrap ⟨s,i⟩)
    rw [step,LoopRounds.noItem _ _ h]
    exact bind_ok _ _
  | cons x xs ih =>
    intro i h
    obtain ⟨next,rest,_⟩ := LoopRounds.item _ _ _ _ h
    refine Yields.cons (it' := wrap ⟨s,i+1⟩) ?_ (ih _ rest)
    rw [step,next]
    exact bind_ok _ _

def contents : Relocations (σ := σ) → List Rela
  | .Full s => s.val
  | .Compact s => s.val.map a.expand

/-- Look up the actual object at the queried section. Only successful
lookups contribute to the diagnostic's capacity bound. -/
def rows (o : ObjectFile (σ := σ)) (n : Nat) : List Rela :=
  if h : n < 2^UScalarTy.Usize.numBits then
    match (ObjectFile.relas_for o (Std.Usize.ofNatCore n h)).match with
    | .ok (.Ok t) => contents a t
    | _ => []
  else []

variable {o : ObjectFile (σ := σ)} {sec : Std.Usize} {t : Relocations (σ := σ)}

theorem looked (call : ObjectFile.relas_for o sec = ok (.Ok t)) :
    rows a o sec.val = contents a t := by
  have eq : Std.Usize.ofNatCore sec.val sec.hBounds = sec := UScalar.eq_of_val_eq (by simp)
  simp only [rows,dite_eq_left sec.hBounds,eq,call,Result.match.ok]

theorem reads (call : ObjectFile.relas_for o sec = ok (.Ok t)) :
    Reads o sec (rows a o sec.val) := by
  rw [looked a call]
  cases t with
  | Full s =>
    refine ⟨_,_,call,a.full s,?_⟩
    have step : ∀ it, iter.Iter.Insts.CoreIterTraitsIteratorIteratorRela.next (σ := σ) (.Full it) = (do
        let (r,rest) ← core.slice.iter.IteratorSliceIter.next it
        ok (r.map id,.Full rest)) := by
      intro it
      rw [a.nextFull]
      simp
    simpa [contents] using walk s id iter.Iter.Full step s.val 0 rfl
  | Compact s =>
    exact ⟨_,_,call,a.compact s,walk s a.expand iter.Iter.Compact a.nextCompact s.val 0 rfl⟩

theorem decoded (o : ObjectFile (σ := σ)) : Decoded o (rows a o) :=
  fun _ _ _ call => reads a call

include a in
theorem beyond (o : ObjectFile (σ := σ)) : Beyond o :=
  fun _ _ _ call => ⟨_,reads a call⟩

#print axioms looked
#print axioms decoded
#print axioms beyond
end LinkReference.Equivalence.DriverRefusalRows
