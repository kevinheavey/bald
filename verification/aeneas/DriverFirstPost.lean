import DriverFirstPostLeaves
import DriverFirstStateCommand
import DriverPostOptions

/-! From the foreign constructor calls to the actual finish_options result.
Keep the slice, the complete Before, and both states of the reader fixed. -/
namespace LinkReference.Equivalence.DriverFirstPost
open Aeneas Aeneas.Std Result bald_args
open DriverFirstState DriverGnuDomain DriverProductionCommand
open DriverAfterOptions (before)
open DriverOptionsFinish (PS Roots written)
open DriverParsedState (FrontCalls Ops resumed)
open DriverPostOptions (Delivered through)
open BaldStageCommand (First Quiet)
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

variable {σ ε : Type} [Foreign σ] {v : Leaves σ}
  {disk : CoreLink.Files} {strip : Bool} {paths : List String} {line : Slice Str}
  {w : bald_args_plain.words.Before (σ := σ)}

/-- The common driver flags are the result of the translated GNU queries.
For the rest of Before we need the complete empty native state, including
tokens and consumption, and the absence of file remapping. -/
theorem supplied (h : Domain disk (argv strip paths))
    (mode : flags .Gnu .Other true false = ok (w.lld,w.gnu))
    (inc : w.incremental = none) (root : w.chroot = none) (remap : w.file_remap = none)
    (native : w.native_argv = (before σ).native_argv)
    (dirs : w.lib_dirs = (before σ).lib_dirs) :
    w = before σ ∧ Quiet w := by
  obtain ⟨lld,gnu⟩ := Prod.mk.inj (CommandSteps.of_ok (mode.symm.trans (selected h).2))
  refine ⟨?_,inc,root,?_,?_,lld,gnu⟩
  · cases w
    simp only at inc root remap native dirs lld gnu
    subst_vars
    rfl
  · rw [native]; rfl
  · rw [dirs]; rfl

theorem quiet (σ : Type) [Foreign σ] (h : Domain disk (argv strip paths)) :
    Quiet (before σ) :=
  (supplied (w := before σ) h (selected h).2 rfl rfl rfl rfl rfl).2

variable (front : FrontCalls σ) (ops : Ops) (loaded : UInt8)
  (roots : Roots) (error : PS σ → Bool → Bool → Str → ε)

/-- The given start call, the selected invoke, the Continue edge and the
successful native result all refer to one reader result. The four foreign
payloads in the initial state survive both subsequent updates. -/
theorem domain (h : Domain disk (argv strip paths)) (calls : Returns v)
    (texts : List.Forall₂ CommandWords.Text line.val (argv strip paths)) :
    ∃ (s : PS σ) (n : Usize) (t : PS σ),
      First s (before σ) ∧ leaves s = v ∧ invoke s line = ok (n,t) ∧
      Delivered front ops loaded roots error strip paths line s n t (written (resumed t)) ∧
      leaves t = v ∧ leaves (written (resumed t)) = v ∧
      (bald_args_state.ParseState.Insts.CoreDefaultDefault.default >>= fun initial =>
        through front ops loaded roots error (argv strip paths) line initial) =
        ok (some (.Ok (),written (resumed t))) := by
  obtain ⟨s,_,start,fields,⟨n,t,ran,_,_⟩,_⟩ :=
    DriverFirstState.consume calls (quiet σ h) h texts
  have d := DriverPostOptions.fromStart front ops loaded roots error h start.fresh texts ran
  have same := (retained h start texts ran).trans fields
  refine ⟨s,n,t,start,fields,?_,d,same,same,?_⟩
  · simp only [invoke,(selected h).2,bind_ok]
    exact ran
  · simp [start.fresh,d.run]

#print axioms supplied
#print axioms quiet
#print axioms domain
end LinkReference.Equivalence.DriverFirstPost
