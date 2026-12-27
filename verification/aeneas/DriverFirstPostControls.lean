import DriverFirstPost
import DriverParseFrontRead

/-! Test both real PC slices. Neither a different foreign payload nor a
different native accounting state may be spliced into the join. -/
namespace LinkReference.Equivalence.DriverFirstPost
open Aeneas Aeneas.Std Result bald_args
open DriverFirstState DriverGnuDomain
open DriverAfterOptions (before)
open DriverOptionsFinish (PS Roots written)
open DriverParsedState (FrontCalls Ops resumed)
open BaldStageCommand (First Quiet)
open private texts from DriverParseFrontRead

section
variable {σ : Type} [Foreign σ]

/-- A mismatch in even one slot invalidates the proposed constructor
results, independently of what the subsequent command reads. -/
theorem mismatch {s : PS σ} {w} (start : First s w) (other : Leaves σ)
    (wrong : other.names ≠ s.elf_layout.args.symbol_order ∨ other.pe ≠ s.pe ∨
      other.entry ≠ s.pe_entry ∨ other.deferred ≠ s.last_wins) :
    ¬ Returns other := by
  intro calls
  obtain ⟨u,fresh,e⟩ := DriverFirstState.fresh calls
  have same := CommandSteps.of_ok (fresh.symm.trans start.fresh)
  subst u
  subst other
  rcases wrong with bad | bad | bad | bad <;> exact bad rfl

/-- Even if a different final state agrees on all projected settings,
the actual call chain cannot deliver it with a changed foreign payload. -/
theorem wrongFinal {ε : Type} {disk : CoreLink.Files} {strip : Bool}
    {paths : List String} {line : Slice Str} {v : Leaves σ}
    (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
    (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)
    (h : Domain disk (argv strip paths)) (calls : Returns v)
    (utf : List.Forall₂ CommandWords.Text line.val (argv strip paths))
    (other : PS σ) (wrong : leaves other ≠ v) :
    (bald_args_state.ParseState.Insts.CoreDefaultDefault.default >>= fun initial =>
      DriverPostOptions.through front ops loaded roots error (argv strip paths) line initial) ≠
      ok (some (.Ok (),other)) := by
  obtain ⟨_,_,_,_,_,_,_,_,kept,run⟩ := domain front ops loaded roots error h calls utf
  rw [run]
  intro same
  have eq := (Prod.mk.inj (Option.some.inj (CommandSteps.of_ok same))).2
  exact wrong ((congrArg leaves eq.symm).trans kept)

/-- Quiet does not inspect the count. Even an inactive Before with the
right driver bits can have a different native payload. -/
theorem wrongBefore (σ : Type) [Foreign σ] :
    let w := {(before σ) with native_argv.consumed := 1#usize}
    Quiet w ∧ w ≠ before σ ∧
      DriverProductionCommand.flags .Gnu .Other true false = ok (w.lld,w.gnu) := by
  intro w
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_,?_⟩
  · intro same
    have count := congrArg (fun b : bald_args_plain.words.Before (σ := σ) => b.native_argv.consumed.val) same
    exact Nat.one_ne_zero (show 1 = 0 from count)
  · exact (DriverProductionCommand.selected (DriverParseFrontRead.domain false)).2

theorem wrongGrammar (s : PS σ) :
    ¬ First s {(before σ) with gnu := false} := fun bad => Bool.noConfusion bad.quiet.gnu

end

/-- The actual ParseFront record has all seven required fields, including
the token vector and count that Quiet alone leaves open. -/
theorem pcBefore : DriverParseFrontRead.before = before Unit := rfl

/-- No constructor success or reader state is supplied. The four external
defaults here use the existing CommandDriver interpretation. -/
theorem pc {ε : Type} (strip : Bool) (front : FrontCalls Unit) (ops : Ops) (loaded : UInt8)
    (roots : Roots) (error : PS Unit → Bool → Bool → Str → ε) :
    let line := DriverParseFrontRead.line strip
    ∃ (s : PS Unit) (n : Usize) (t : PS Unit),
      First s DriverParseFrontRead.before ∧ Returns (leaves s) ∧
      bald_args_plain.words.start s DriverParseFrontRead.before line = ok (n,t) ∧
      DriverPostOptions.Delivered front ops loaded roots error strip ["a.o","b.o"] line s n t
        (written (resumed t)) ∧ leaves (written (resumed t)) = leaves s := by
  intro line
  have h := DriverParseFrontRead.domain strip
  have utf : List.Forall₂ CommandWords.Text line.val (argv strip ["a.o","b.o"]) := by
    rw [show line = DriverParseFrontRead.line strip from rfl,DriverParseFrontRead.words]
    apply texts
    intro w mem
    rw [U32.max_eq]
    have small := (DriverProductionCommand.bounds h).2 w mem
    change w.utf8ByteSize ≤ _
    omega
  let v : Leaves Unit := ⟨(),(),(),()⟩
  have calls : Returns v := ⟨rfl,rfl,rfl,rfl⟩
  obtain ⟨s,n,t,start,e,_,d,_,final,_⟩ := domain front ops loaded roots error h calls utf
  rw [pcBefore]
  exact ⟨s,n,t,start,stored start.fresh,d.read,d,final.trans e.symm⟩

#print axioms mismatch
#print axioms wrongFinal
#print axioms wrongBefore
#print axioms wrongGrammar
#print axioms pcBefore
#print axioms pc
end LinkReference.Equivalence.DriverFirstPost
