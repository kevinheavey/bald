import DriverFrontRoot
import DriverInputGroupsRanks

/-! Transfer only borrowed direct files between the Args and InputRank
translations. Preserve every flag and the original spelling. The list
comes from the written reader state, including its occurrence order. -/
namespace LinkReference.Equivalence.DriverFrontObjects
open Aeneas Aeneas.Std Result
open DriverFrontRoot DriverProductionRoot
open DriverOptionsFinish (PS written)
open DriverParsedState (resumed)
open DriverProductionCommand (firstLetter operands ordered)
open DriverNativeArgv (Cut)
open DriverCommandInit (Reached)

inductive RankWorld where | unit
instance : bald_input_rank.Foreign RankWorld := ⟨Unit⟩

abbrev Arg := bald_args.bald_args_common.Input
abbrev Ranked := bald_input_rank.bald_args_common.Input (σ := RankWorld)

def transfer (a : Arg) : Option Ranked :=
  match a.kind with
  | .File (.Borrowed p) =>
    some ⟨.File (.Borrowed p),a.direct,a.script_applied,a.as_needed,a.copy_needed,
      a.whole_archive,a.weak,a.lazy,a.binary,a.link_static,a.group⟩
  | _ => none

def Matches (a : Ranked) (p : String) : Prop :=
  (∃ h, a.kind = .File (.Borrowed (toStr p h))) ∧ a.group = 0#u32

private theorem move {xs : List Arg} {ps : List String}
    (parts : List.Forall₂ (fun i p => CommandInputs.Is 0 i (p,DriverStripParity.flags,false)) xs ps)
    (files : ∀ p ∈ ps, p.toList.head?.any Char.isAlphanum = true ∧
      p.toByteArray.size ≤ U32.max) :
    ∃ ys, xs.mapM transfer = some ys ∧ List.Forall₂ Matches ys ps := by
  induction parts with
  | nil => exact ⟨[],rfl,.nil⟩
  | @cons a p restArgs ps h _ ih =>
    obtain ⟨ys,rest,matched⟩ := ih fun q m => files q (List.mem_cons_of_mem _ m)
    obtain ⟨letter,short⟩ := files p List.mem_cons_self
    have kind : a.kind = .File (.Borrowed (toStr p short)) := by
      have hn : CommandInputs.Names a.kind p := h.names
      generalize a.kind = k at hn ⊢
      cases hn with
      | library n => simp [String.toList_append] at letter
      | file text _ =>
        rw [CommandWords.toStr_str,text.unique (CommandRead.text_str short)]
    rw [List.mapM_cons,transfer,kind,rest]
    exact ⟨_,rfl,.cons ⟨⟨short,rfl⟩,UScalar.eq_of_val_eq h.group⟩ matched⟩

variable {τ D R : Type} [bald_args_types.Foreign τ]
  {strip word diag banner rejected} {c : Cut D R} {r : Reached D R}
  {s t : PS Unit} {n : Usize}

abbrev inputs (t : PS Unit) := (written (resumed t)).input.inputs.val

theorem ranked (h : Arrival (τ := τ) strip word diag banner rejected c r s n t) :
    ∃ xs : Groups.InputsOf RankWorld, (inputs t).mapM transfer = some xs.val ∧
      List.Forall₂ Matches xs.val names := by
  have items := ordered h.joined.scannedState
  obtain ⟨ys,got,pairs⟩ := move items (by
    intro p hp
    refine ⟨firstLetter (operands h.joined.domain p hp),?_⟩
    change p ∈ ["a.o","b.o"] at hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rw [U32.max_eq]
    rcases hp with rfl | rfl <;> decide +kernel)
  have fit : ys.length ≤ Usize.max := by
    rw [pairs.length_eq]
    change 2 ≤ Usize.max
    scalar_tac
  refine ⟨.from ys fit,?_,?_⟩ <;> rw [Slice.from_val]
  · exact got
  · exact pairs

#print axioms ranked
/-- Both slots are results of scan_ranks on the moved vector. -/
def ranks : List Std.U32 := [1024#u32,2048#u32]

theorem scan (h : Arrival (τ := τ) strip word diag banner rejected c r s n t)
    (xs : Groups.InputsOf RankWorld) (pairs : List.Forall₂ Matches xs.val names) :
    ∃ v, bald_input_rank.scan_ranks xs 0#u32 = ok v ∧ v.val = ranks := by
  have zero : ∀ a ∈ xs.val, a.group = 0#u32 := by
    intro a m
    obtain ⟨j,lt,rfl⟩ := List.getElem_of_mem m
    exact (List.forall₂_iff_get.mp pairs |>.2 j lt (by rw [← pairs.length_eq]; exact lt)).2
  obtain ⟨v,run,size,slots⟩ := Groups.ranks h.joined.domain xs pairs.length_eq zero
  refine ⟨v,run,?_⟩
  apply List.ext_getElem
  · exact size
  intro j hj _
  obtain ⟨x,slot,val,_⟩ := slots ⟨j,by rw [← size]; exact hj⟩
  have same : v.val[j] = x := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans slot)
  rw [same]
  apply UScalar.eq_of_val_eq
  rw [val]
  change v.val.length = 2 at size
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rfl
  · rfl

#print axioms scan
end LinkReference.Equivalence.DriverFrontObjects
