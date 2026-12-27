import BaldStageCommand

/-! The four foreign defaults reached by ParseState::default. Their payloads are
opaque in Args. No constraint on randomness or the other foreign types is needed. -/
namespace LinkReference.Equivalence.DriverFirstState
open Aeneas Aeneas.Std Result bald_args BaldStageCommand

variable {σ : Type} [Foreign σ]

/-- The external results, indexed by the same interpretation as the parser. -/
structure Leaves (σ : Type) [Foreign σ] where
  names : bald_symbol_list.SymbolList
  pe : bald_args_pe.PeArgs
  entry : bald_args_pe.entry.Request
  deferred : bald_args_last_wins.Deferred

structure Returns (v : Leaves σ) : Prop where
  names : bald_symbol_list.SymbolList.Insts.CoreDefaultDefault.default = ok v.names
  pe : bald_args_pe.PeArgs.Insts.CoreDefaultDefault.default = ok v.pe
  entry : bald_args_pe.entry.Request.Insts.CoreDefaultDefault.default = ok v.entry
  deferred : bald_args_last_wins.Deferred.Insts.CoreDefaultDefault.default = ok v.deferred

def leaves (s : bald_args_state.ParseState (σ := σ)) : Leaves σ :=
  ⟨s.elf_layout.args.symbol_order,s.pe,s.pe_entry,s.last_wins⟩

private theorem step {α β : Type} {m : Result α} {f : α → Result β} {out : β}
    (h : (m >>= f) = ok out) : ∃ a, m = ok a ∧ f a = ok out := by
  cases m <;> simp_all

private theorem symbol {l : bald_args_state.ElfLayoutState (σ := σ)}
    (h : bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default = ok l) :
    bald_symbol_list.SymbolList.Insts.CoreDefaultDefault.default = ok l.args.symbol_order := by
  unfold bald_args_state.ElfLayoutState.Insts.CoreDefaultDefault.default at h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,args,h⟩ := step h
  repeat obtain ⟨_,_,h⟩ := step h
  simp only [ok.injEq] at h
  subst h
  unfold bald_args_elf.LayoutArgs.Insts.CoreDefaultDefault.default at args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,_,args⟩ := step args
  obtain ⟨_,names,args⟩ := step args
  repeat obtain ⟨_,_,args⟩ := step args
  simp only [ok.injEq] at args
  subst args
  exact names

/-- Necessity, including the actual slot selected by every constructor. -/
theorem stored {s : bald_args_state.ParseState (σ := σ)}
    (h : bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s) :
    Returns (leaves s) := by
  unfold bald_args_state.ParseState.Insts.CoreDefaultDefault.default at h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,layout,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,pe,h⟩ := step h
  obtain ⟨_,entry,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,deferred,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  obtain ⟨_,_,h⟩ := step h
  simp only [ok.injEq] at h
  subst h
  exact ⟨symbol layout,pe,entry,deferred⟩

variable {v : Leaves σ}

/-- Sufficiency. All internal defaults are evaluated by the translated constructors. -/
theorem fresh (calls : Returns v) :
    ∃ s : bald_args_state.ParseState (σ := σ),
      bald_args_state.ParseState.Insts.CoreDefaultDefault.default = ok s ∧ leaves s = v := by
  obtain ⟨_,i,_⟩ := CommandStart.input
  obtain ⟨_,c,_⟩ := CommandStart.common
  obtain ⟨_,y,_⟩ := CommandStart.layout calls.names
  obtain ⟨_,l,_⟩ := CommandStart.link
  obtain ⟨_,d,_⟩ := CommandStart.dynamic
  obtain ⟨_,o,_⟩ := CommandStart.optimization
  obtain ⟨_,m,_⟩ := CommandStart.macho
  obtain ⟨_,side⟩ : ∃ x, bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default = ok x := by
    simp [bald_args_common.side_output.SideOutput.Insts.CoreDefaultDefault.default,
      bald_args_common.side_output.Destination.Insts.CoreDefaultDefault.default]
  have names := (symbol y).symm.trans calls.names
  simp only [ok.injEq] at names
  simp [bald_args_state.ParseState.Insts.CoreDefaultDefault.default,i,c,y,l,d,o,m,side,
    bald_args_common.IgnoredArgs.Insts.CoreDefaultDefault.default,bald_args_state.DiagnosticsState.Insts.CoreDefaultDefault.default,
    bald_args_elf.DiagnosticsArgs.Insts.CoreDefaultDefault.default,bald_args_state.ScriptState.Insts.CoreDefaultDefault.default,
    bald_script_text.replay.InsertScripts.Insts.CoreDefaultDefault.default,Pair.Insts.CoreDefaultDefault.default,
    bald_args_state.pe_sizes.SizeErrors.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,
    core.option.Option.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,
    calls.pe,calls.entry,calls.deferred,leaves,names]

variable {w : bald_args_plain.words.Before (σ := σ)}

/-- ParseFront supplies the very same Before, including its native argv payload. -/
theorem first (calls : Returns v) (quiet : Quiet w) :
    ∃ s, First s w ∧ leaves s = v := by
  obtain ⟨s,h,e⟩ := fresh calls
  exact ⟨s,⟨h,quiet⟩,e⟩

theorem exact_start : (∃ s, First s w ∧ leaves s = v) ↔ Returns v ∧ Quiet w := by
  constructor
  · rintro ⟨s,h,rfl⟩
    exact ⟨stored h.fresh,h.quiet⟩
  · rintro ⟨calls,q⟩
    exact first calls q

#print axioms stored
#print axioms fresh
#print axioms first
#print axioms exact_start
end LinkReference.Equivalence.DriverFirstState
