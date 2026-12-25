import ImportAnswers
import ImportWitness
/-! A link for which `tables` and `answered` say something: a program calls a function of a library, and also reads its address from the GOT. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_imports
set_option linter.unusedSimpArgs false
namespace ImportEntries.Example

/-- The name `x`. The first library has a function of that name. -/
def named : bald_resolve_types.Global := ⟨(.from [120#u8] (by simp; scalar_tac) : Slice Std.U8),3#u32,.Dynamic 1#u32 2#u8 0#u64 false,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def names : bald_resolve_types.Resolution (σ := World) := {rest with globals := .from [named] (by simp; scalar_tac)}

/-- An x86-64 program at a fixed address in LLD mode. -/
def policy : ImportPolicy (σ := World) := ⟨.from [0#u32] (by simp; scalar_tac),false,false,.X86_64,false,false,true,false,none⟩

/-- A call, and a word of the GOT. -/
def uses : bald_layout_dyn_select.ImportFlags := .Sparse ⟨[(0#u32,10#u16)]⟩

def provider : std.collections.hash.map.HashMap bald_input_types.GlobalId bald_layout_dyn_select.EffectiveDynamic := ⟨[(0#u32,⟨1#u32,2#u8,0#u64⟩)]⟩

def inputs : Inputs (σ := World) := ⟨.from [] (by simp),.from [] (by simp),names,policy,uses,provider,(),false,false⟩

private theorem same : bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq 0#u32 0#u32 = ok true := by simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

theorem noted : bald_layout_dyn_select.ImportFlags.Insts.CoreOpsIndexIndexShared0GlobalIdRefFlags.index uses 0#u32 = ok 10#u16 := by
  simp [bald_layout_dyn_select.ImportFlags.Insts.CoreOpsIndexIndexShared0GlobalIdRefFlags.index,uses,bald_layout_dyn_select.ImportFlags.get,std.collections.hash.map.HashMap.get,
    std.collections.hash.map.search,core.option.Option.unwrap_or_else,same,core.borrow.Borrow.Blanket.borrow]

theorem result (par : bald_par.Par) : outcome (σ := World) par inputs 0#u32 = ok (.Ok (.Import true (.Plt false))) := by
  unfold outcome
  simp only [show inputs.import_flags = uses from rfl,noted,bind_ok]
  have text : notext_flags (σ := World) par inputs 0#u32 10#u16 = ok 10#u16 := by
    have : (10#u16 &&& bald_layout_dyn_select.RefFlags.NOTEXT_DIRECT : Std.U16) = 0#u16 := by unfold bald_layout_dyn_select.RefFlags.NOTEXT_DIRECT; rfl
    simp [notext_flags,lift,this]
  rw [text]
  simp only [ifunc_word_flags,show inputs.canonical_ifunc_word = false from rfl,Bool.false_eq_true,ite_false,bind_ok]
  have here_ : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) inputs.resolution.globals (UScalar.cast .Usize (0#u32 : Std.U32)) = ok named := by
    have at_ : inputs.resolution.globals.val[(UScalar.cast .Usize (0#u32 : Std.U32) : Std.Usize).val]? = some named := by simp [inputs,names]
    show Slice.index_usize inputs.resolution.globals.slice _ = _
    unfold Slice.index_usize
    rw [Slice.getElem?_Usize_eq]
    rw [show inputs.resolution.globals.slice.val[_]? = _ from at_]
  have index : bald_input_types.GlobalId.index 0#u32 = ok (UScalar.cast .Usize (0#u32 : Std.U32)) := rfl
  have weak : unbound_weak named.def inputs.effective 0#u32 = ok false := by simp [unbound_weak,named]
  have kind : import_kind (σ := World) inputs 0#u32 10#u16 = ok (some ⟨2#u8,0#u64,true,false⟩) := by
    simp [import_kind,inputs,policy,provider,bald_layout_dyn_strings.base.dynamic_metadata,std.collections.hash.map.HashMap.get,std.collections.hash.map.search,same,core.borrow.Borrow.Blanket.borrow,core.option.Option.or_else]
  have slot : import_slot (σ := World) par inputs 0#u32 ⟨2#u8,0#u64,true,false⟩ 10#u16 false = ok (.Ok (.Plt false)) := by
    have word : (10#u16 &&& bald_layout_dyn_select.RefFlags.TEXT_WORD : Std.U16) = 0#u16 := by unfold bald_layout_dyn_select.RefFlags.TEXT_WORD; rfl
    unfold import_slot
    simp only [lift,bind_ok,word,show ((0#u16 : Std.U16) != 0#u16) = false from rfl,show inputs.policy.shared = false from rfl,Bool.false_eq_true,ite_false]
    have none_ : classify_executable (σ := World) ⟨(.from [120#u8] (by simp; scalar_tac) : Slice Std.U8),2#u8,0#u64,10#u16,true⟩ inputs.policy = ok (.Ok (.Plt false)) := by
      obtain ⟨ppc,family,_,_,ppc32,ppc1,_,_⟩ := x86_ (a := .X86_64) rfl
      unfold classify_executable
      simp [inputs,policy,ppc,family,ppc32,ppc1,direct_,call_,abs_,has,bald_elf_types.STT_TLS,bald_elf_types.STT_NOTYPE,bald_elf_types.STT_OBJECT]
    unfold executable_slot
    simp only [direct_,call_,show inputs.policy.pie = false from rfl,show has 10#u16 1#u16 = false from rfl,show has 10#u16 8#u16 = true from rfl,Bool.false_eq_true,ite_false,ite_true,bind_ok]
    simp only [index,here_,bind_ok,show bald_resolve_types.Global.impl.name named = ok (.from [120#u8] (by simp; scalar_tac) : Slice Std.U8) from rfl,none_,
      core.result.Result.Insts.CoreOpsTry.branch,Bool.false_eq_true,ite_false]
  have typed : typed_outcome (σ := World) par inputs 0#u32 10#u16 ⟨2#u8,0#u64,true,false⟩ = ok (.Ok (.Import true (.Plt false))) := by
    unfold typed_outcome
    simp only [show inputs.canonical_function_word = false from rfl,show inputs.policy.shared = false from rfl,Bool.false_eq_true,ite_false,bind_ok,slot,tls_,got_,core.result.Result.Insts.CoreOpsTry.branch,show has 10#u16 4#u16 = false from rfl,
      show has 10#u16 2#u16 = true from rfl]
  unfold provided_outcome
  simp only [index,here_,bind_ok,weak]
  simp only [bind_ok,kind,typed,show named.def = .Dynamic 1#u32 2#u8 0#u64 false from rfl,show inputs.policy.lld = true from rfl,Bool.false_eq_true,ite_false,ite_true]

theorem classified_ (par : bald_par.Par) : ∃ t, classify (σ := World) par (.from [] (by simp)) (.from [] (by simp)) names policy uses (.from [0#u32] (by simp; scalar_tac)) provider = ok (.Ok t) := by
  obtain ⟨ys,gives,each⟩ := ParLaws.gives_map_par (ParLaws.gives_iter par (.from [0#u32] (by simp; scalar_tac) : Slice bald_input_types.GlobalId)) ⟨classify.closure.Insts.CoreOpsFunctionFnPairShared13ParShared9GlobalIdResultOutcomeError⟩
    inputs (fun _ y => y = core.result.Result.Ok (Outcome.Import true (.Plt false))) (fun par x mem => by
      obtain rfl := List.mem_singleton.1 ((Slice.from_val _ _) ▸ mem)
      exact ⟨_,result par,rfl⟩)
  have one : ys = [.Ok (.Import true (.Plt false))] := by
    rw [Slice.from_val] at each
    cases each with
    | cons is rest => cases rest; rw [is]
  obtain ⟨v,collected,v_⟩ := ParLaws.collect_ok gives (by rw [one]; simp; scalar_tac)
  obtain ⟨t,run⟩ := returns names (v_.trans one)
  refine ⟨t,?_⟩
  have sparc : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Sparc64 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  unfold classify
  refine (Straight.pass (x := ()) rfl _).trans ?_
  simp only [show policy.shared = false from rfl,show policy.pie = false from rfl,show policy.lld = true from rfl,show policy.arch = .X86_64 from rfl,Bool.false_eq_true,ite_false,ite_true]
  refine (Straight.pass sparc _).trans ((Straight.pass rfl _).trans ?_)
  dsimp only [uncurry]
  refine (Straight.pass (r := bald_par.Par.iter _ _ _) rfl _).trans ((Straight.pass (r := bald_par.ParIteratorExt.map_par.default _ _ _ _) rfl _).trans ((Straight.pass collected _).trans run))

end Example
open Example

/-- **The assumptions of `tables` hold together**, however the work is scheduled: the function gets a word of the GOT and an entry of the PLT, and nothing else. -/
theorem tables_hold (par : bald_par.Par) : ∃ t, classify (σ := World) par (.from [] (by simp)) (.from [] (by simp)) names policy uses (.from [0#u32] (by simp; scalar_tac)) provider = ok (.Ok t) ∧
    ∃ i outs canonical f, Of i (.from [] (by simp)) (.from [] (by simp)) names policy uses provider ∧ Entered t canonical (rows outs) ∧ outs.map (·.1) = [0#u32] ∧
      ∃ o, (0#u32,o) ∈ outs ∧ Settled 10#u16 f ∧ Answers i 0#u32 f o := by
  obtain ⟨t,run⟩ := classified_ par
  obtain ⟨i,outs,canonical,of,firsts,entered,_,serves⟩ := tables rfl (by simp) _ run t rfl
  rw [Slice.from_val] at firsts
  obtain ⟨o,mem⟩ : ∃ o, (0#u32,o) ∈ outs := by
    have : (0#u32 : bald_input_types.GlobalId) ∈ outs.map (·.1) := by rw [firsts]; exact List.mem_singleton.2 rfl
    obtain ⟨⟨_,o⟩,mem,rfl⟩ := List.mem_map.1 this
    exact ⟨o,mem⟩
  obtain ⟨f,settled,answers⟩ := serves _ _ mem _ noted
  exact ⟨t,run,i,outs,canonical,f,of,entered,firsts,o,mem,settled,answers⟩
#print axioms tables_hold
end ImportEntries
