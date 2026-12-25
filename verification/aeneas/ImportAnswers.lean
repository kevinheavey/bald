import ImportEntries
import ParLaws
/-! `classify`, which finds the slots of all imports in parallel and enters them in order. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_dyn_imports AllPaths
set_option linter.unusedSimpArgs false
namespace ImportEntries
open bald_input_types (GlobalId)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

/-- What `classify` gives to the classification of each import. -/
structure Of (i : Inputs (σ := σ)) (files : Slice (bald_input_types.ObjectFile (σ := σ))) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (r : bald_resolve_types.Resolution (σ := σ))
    (policy : ImportPolicy (σ := σ)) (flags : bald_layout_dyn_select.ImportFlags) (effective : std.collections.hash.map.HashMap GlobalId bald_layout_dyn_select.EffectiveDynamic) : Prop where
  files : i.files = files
  dsos : i.dsos = dsos
  resolution : i.resolution = r
  policy : i.policy = policy
  flags : i.import_flags = flags
  effective : i.effective = effective
  function : i.canonical_function_word = false
  ifunc : i.canonical_ifunc_word = false

/-- **The tables of all imports on x86-64.** Each import has an outcome that serves every use that some file has for it, and the tables have what
the outcomes ask for, in the order of the imports. -/
theorem tables {par : bald_par.Par} {files : Slice (bald_input_types.ObjectFile (σ := σ))} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {r : bald_resolve_types.Resolution (σ := σ)}
    {policy : ImportPolicy (σ := σ)} {flags : bald_layout_dyn_select.ImportFlags} {order : Slice GlobalId} {effective : std.collections.hash.map.HashMap GlobalId bald_layout_dyn_select.EffectiveDynamic}
    (x86 : policy.arch = .X86_64) (few : order.val.length < 2^32-1) :
    Every (classify (σ := σ) par files dsos r policy flags order effective) fun z => ∀ t, z = .Ok t → ∃ i outs canonical, Of i files dsos r policy flags effective ∧
      outs.map (·.1) = order.val ∧ Entered t canonical (rows outs) ∧ bald_layout_types.GlobalSet.from_indices canonical (alloc.vec.Vec.len r.globals) = ok t.canonical_plts ∧
      ∀ g o, (g,o) ∈ outs → ∀ raw, bald_layout_dyn_select.ImportFlags.Insts.CoreOpsIndexIndexShared0GlobalIdRefFlags.index flags g = ok raw → ∃ f, Settled raw f ∧ Answers i g f o := by
  have riscv : bald_elf_types.Arch.is_riscv .X86_64 = ok false := by simp [bald_elf_types.Arch.is_riscv]
  have arm : bald_elf_types.Arch.is_arm .X86_64 = ok false := rfl
  have sparc : bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq .X86_64 .Sparc64 = ok false := by
    simp [bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  have aarch64 : bald_elf_types.Arch.is_aarch64 .X86_64 = ok false := by
    simp [bald_elf_types.Arch.is_aarch64,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  obtain ⟨_,_,_,sh4,_⟩ := x86_ (a := .X86_64) rfl
  obtain ⟨retained,data,function,arch,shared,pie,lld,noinhibit,diagnostics⟩ := policy
  dsimp only at x86
  subst x86
  unfold classify
  refine Every.step fun weak _ => ?_
  simp only [riscv,arm,sparc,aarch64,sh4,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_self]
  let i : Inputs (σ := σ) := ⟨files,dsos,r,⟨retained,data,function,.X86_64,shared,pie,lld,noinhibit,diagnostics⟩,flags,effective,weak,false,false⟩
  refine Every.known (m := bald_par.Par.iter _ par order) rfl (Every.known (m := bald_par.ParIteratorExt.map_par.default _ _ _ _) rfl ?_)
  refine Every.step fun outcomes ran => ?_
  have calls := ParLaws.collect_map_par (ParLaws.gives_iter par order) _ i ran
  refine (assembled few).imp fun z all t is => ?_
  obtain ⟨outs,canonical,zip_,entered,plts⟩ := all t is
  have firsts : outs.map (·.1) = order.val := by
    have := congrArg (List.map Prod.fst) zip_
    rw [List.map_map,List.map_fst_zip (Nat.le_of_eq calls.length_eq)] at this
    exact this.symm
  refine ⟨i,outs,canonical,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,firsts,entered,plts,fun g o mem raw noted => ?_⟩
  have pair : (g,core.result.Result.Ok o) ∈ order.val.zip outcomes.val := by
    rw [zip_]; exact List.mem_map.2 ⟨_,mem,rfl⟩
  obtain ⟨par',run⟩ := (List.forall₂_iff_zip.1 calls).2 pair
  exact answered (i := i) rfl rfl rfl noted _ run o rfl

#print axioms tables
end ImportEntries
