import DriverParsedStateDirect
import Batteries.Tactic.OpenPrivate

/-! Recover the default search and driver fields needed at finish, beyond
the projected state in the GNU command comparison. -/
namespace DriverOptionsFinish
open Aeneas Aeneas.Std Result bald_args
open CommandWords CommandOptions CommandInputs CommandTaken
open BaldStageCommand (First ready parts)
open LinkReference.Equivalence.DriverGnuDomain (Domain path)
open private fixed staticWord stripped stripWord noExec stackWord written outputWords from DriverParsedStatePrefix
open private directFile splitWords peel from DriverParsedStateDirect

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

variable {σ : Type} [Foreign σ] {s : bald_args_state.ParseState (σ := σ)}
  {w : bald_args_plain.words.Before (σ := σ)} {line : Slice Str}

private theorem initial (first : First s w) :
    s.macho.syslibroot.val = [] ∧ s.input.default_dirlist = none ∧ s.common.gold = false := by
  have d := first.parts
  refine ⟨?_,?_,?_⟩
  · have h := d.macho
    change bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default = ok s.macho at h
    unfold bald_args_macho.MachoArgs.Insts.CoreDefaultDefault.default at h
    obtain ⟨_,roots,h⟩ := peel h
    iterate 28 obtain ⟨_,_,h⟩ := peel h
    rw [ok.injEq] at h
    rw [← h]
    simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default,ok.injEq] at roots
    rw [← roots]
    rfl
  · have h := d.input
    change bald_args_state.InputState.Insts.CoreDefaultDefault.default = ok s.input at h
    unfold bald_args_state.InputState.Insts.CoreDefaultDefault.default at h
    iterate 5 obtain ⟨_,_,h⟩ := peel h
    simp only [core.option.Option.Insts.CoreDefaultDefault.default,bind_ok,ok.injEq] at h
    rw [← h]
  · have h := d.common
    change bald_args_state.CommonState.Insts.CoreDefaultDefault.default = ok s.common at h
    unfold bald_args_state.CommonState.Insts.CoreDefaultDefault.default at h
    iterate 7 obtain ⟨_,_,h⟩ := peel h
    rw [ok.injEq] at h
    rw [← h]

/-- A file insertion changes only the input vector. Keep the rest of
InputState, including default_dirlist, at every step. -/
private theorem files {paths : List String} {args : List Str}
    (texts : List.Forall₂ Text args paths)
    (first : ∀ p ∈ paths, p.toList.head?.any Char.isAlphanum = true)
    {b : Bald σ} {ref} (inputs : Inputs ref b.input b.stack)
    (room : Room b.input b.stack args.length) :
    ∃ v, Reads args b {b with input.inputs := v} := by
  induction texts generalizing b ref with
  | nil => exact ⟨b.input.inputs,reads_none⟩
  | @cons a p tail ps text texts ih =>
    have file := directFile (first _ List.mem_cons_self)
    obtain ⟨_,v,made,pushed,after,enough⟩ := push_ok' inputs room true (.file text file)
    let next := {b with input.inputs := v}
    obtain ⟨i,more⟩ := ih (fun x h => first x (List.mem_cons_of_mem _ h)) (b := next) after enough
    refine ⟨i,reads_one (word_file (i := next.input) (file_word text file) ?_) more⟩
    simp [next,bald_args_state.InputState.push_file,
      show alloc.borrow.CowStr.from _ = ok (.Borrowed _) from rfl,made,pushed]

private theorem run {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ Text line.val args) :
    ∃ n t, ∃ strip : Bool, ∃ v, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      parts t = { written (noExec (if strip then stripped (fixed (ready s w)) else fixed (ready s w)))
        with input.inputs := v } := by
  obtain ⟨strip,ps,rfl,_,few,valid⟩ := h
  have letters : ∀ p ∈ ps, p.toList.head?.any Char.isAlphanum = true := by
    intro p hp
    have good := (valid p hp).1
    simp only [path,Bool.and_eq_true] at good
    exact good.1.2
  let flags := ["-static"] ++ (if strip then ["-s"] else []) ++ ["-z","noexecstack","-o","out"]
  have short : ∀ f ∈ flags, f.toByteArray.size ≤ 64 := by
    unfold flags
    cases strip <;> simp <;> decide +kernel
  obtain ⟨tail,eq,words⟩ := splitWords short texts
  have small : tail.length ≤ U32.max := by
    rw [words.length_eq]
    exact few.trans (by rw [U32.max_eq]; decide +kernel)
  obtain ⟨same,spare⟩ := BaldStageCommand.starts first (m := 0) ⟨small,by scalar_tac⟩
  obtain ⟨ld64,out,_⟩ := same.elf
  have mode : (ready s w).common.mode = .Gnu (.Executable false) := rfl
  have st := staticWord mode ld64 out
  have i := same.inputs
  have input : Inputs {LinkReference.Command.defaults with flags.static := true}
      (fixed (ready s w)).input (ready s w).stack :=
    ⟨i.argv,by simp [fixed,i.settings],i.plain,i.saved,i.coff,i.lib,i.matched,i.depth,i.items⟩
  have room := spare.inputs
  have enough : Room (fixed (ready s w)).input (ready s w).stack tail.length :=
    ⟨room.inputs,room.stack,room.ordinal,room.depth⟩
  let b := if strip then stripped (fixed (ready s w)) else fixed (ready s w)
  let u := written (noExec b)
  obtain ⟨v,more⟩ := files words letters (b := u)
    (by unfold u b; cases strip <;> exact input) (by unfold u b; cases strip <;> exact enough)
  have all : Reads line.val (ready s w) {u with input.inputs := v} := by
    rw [eq]
    have syntax_ : b.macho.ld64_syntax = false := by unfold b; cases strip <;> exact ld64
    have finish := reads_two (stackWord b)
      (reads_two (outputWords (b := noExec b) (by unfold b; cases strip <;> rfl) syntax_
        (by unfold b; cases strip <;> exact out) (by unfold b; cases strip <;> exact i.argv)) more)
    unfold b at finish
    cases strip
    · exact reads_one (st _) finish
    · exact reads_one (st _) (reads_one (stripWord (b := fixed (ready s w)) rfl ld64 _) finish)
  obtain ⟨n,len,loop⟩ := reads_loop all line 0#usize rfl (Nat.zero_le _)
  obtain ⟨k,t,ran,full,kept⟩ := BaldStageCommand.read_all (line := line) (b := {u with input.inputs := v})
    first.quiet ⟨n,len,by
      unfold bald_args_plain.words.read bald_args_plain.words.read_line
      exact after_ok loop rfl⟩
  exact ⟨k,t,strip,v,ran,full,kept⟩

/-- Identify the non-input fields of any returned parser state. -/
theorem partsAt {disk args n t} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ Text line.val args)
    (ran : bald_args_plain.words.start s w line = ok (n,t)) :
    ∃ strip : Bool, ∃ i, parts t =
      { written (noExec (if strip then stripped (fixed (ready s w)) else fixed (ready s w)))
        with input := i } := by
  obtain ⟨_,_,strip,_,actual,_,eq⟩ := run h first texts
  rw [actual,ok.injEq] at ran
  cases ran
  exact ⟨strip,_,eq⟩

theorem read {disk args} (h : Domain disk args) (first : First s w)
    (texts : List.Forall₂ Text line.val args) :
    ∃ n t, bald_args_plain.words.start s w line = ok (n,t) ∧ n.val = line.val.length ∧
      t.macho.syslibroot.val = [] ∧ t.macho.ld64_syntax = false ∧ t.macho.output_option = none ∧
      t.input.default_dirlist = none ∧ t.common.mode = .Gnu (.Executable false) ∧ t.common.gold = false := by
  obtain ⟨n,t,strip,v,ran,full,kept⟩ := run h first texts
  obtain ⟨roots,dirs,gold⟩ := initial first
  obtain ⟨ld64,out,_⟩ := (BaldStageCommand.starts first (k := 0) (m := 0)
    ⟨by scalar_tac,by scalar_tac⟩).1.elf
  refine ⟨n,t,ran,full,?_⟩
  change (parts t).macho.syslibroot.val = [] ∧ (parts t).macho.ld64_syntax = false ∧
    (parts t).macho.output_option = none ∧ (parts t).input.default_dirlist = none ∧
    (parts t).common.mode = .Gnu (.Executable false) ∧ (parts t).common.gold = false
  rw [kept]
  cases strip <;> exact ⟨roots,ld64,out,dirs,rfl,gold⟩

#print axioms partsAt
#print axioms read
end DriverOptionsFinish
