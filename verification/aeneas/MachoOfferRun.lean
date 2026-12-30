import MachoOfferWitness
import ParFlat

/-! The library of `MachoOfferWitness` goes through `collect` to the end. -/
open Aeneas Aeneas.Std Result bald_macho_exports
open MachoLink.Bald (Offering Selected Sense)
open MachoOfferSymbol MachoOfferList MachoOfferWitness
namespace MachoOfferRun
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

section
variable {σ : Type} [Foreign σ] [Calls σ] {input : ExportInputs (σ := σ)} {t : Offering} {x : Selected} {o k : Std.Usize} {obj : bald_macho_input.MachoObject} {y : Entry} {s : Slice Std.U8}

theorem keeps_all {kept : Kept} (every : kept.every_name = true) (r : Option bald_macho_dyld.Export) :
    core.option.Option.filter symbol_export.closure.Insts.CoreOpsFunctionFnOnceTupleShared7ExportBool r kept = ok r := by
  cases r with
  | none => rfl
  | some e =>
    have : symbol_export.closure.Insts.CoreOpsFunctionFnOnceTupleShared7ExportBool.call_once kept e = ok true := by
      change kept.keeps e = _
      unfold Kept.keeps
      rw [ite_eq_left every]
    unfold core.option.Option.filter
    exact (Straight.pass this _).trans rfl

/-- `symbol_export` returns for a symbol that the tables know, if every name is kept. -/
theorem symbol_runs (h : Known input t x o k obj y s) {kept : Kept} (every : kept.every_name = true) : ∃ r, symbol_export input obj y o k kept = ok r := by
  unfold symbol_export
  simp only [bind_ok,stab_is s,ext_is s,hides_is s,weak_is s,absolute_is s,defined_is s,h.called]
  cases stab : (rowOf s y).stab
  swap
  · exact ⟨_,rfl⟩
  cases ext : (rowOf s y).external
  · exact ⟨_,rfl⟩
  obtain ⟨i,n,d,id,num,get,has,hidden,_⟩ := h.definition stab ext
  simp only [Bool.false_eq_true,ite_false,ite_true,id,num,get,has,hidden,bind_ok]
  by_cases sect : (rowOf s y).kind = 0xe
  · obtain ⟨q,_,_,_,at_,_⟩ := h.place sect
    obtain ⟨whole,made,_⟩ := section_shown h sect
    simp only [sect,decide_true,at_vec at_,bind_ok,made,keeps_all every]
    cases d with
    | none => simp only [bind_ok,Bool.false_eq_true,ite_false]; repeat first | exact ⟨_,rfl⟩ | split
    | some d =>
      cases d with
      | Common => simp only [bind_ok,Bool.false_eq_true,ite_false]; repeat first | exact ⟨_,rfl⟩ | split
      | Absolute => simp only [bind_ok,Bool.false_eq_true,ite_false]; repeat first | exact ⟨_,rfl⟩ | split
      | «Section» a c v =>
        simp only [bald_macho_ids.ObjectId.index,lift,bind_ok,bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq]
        repeat first | exact ⟨_,rfl⟩ | (split <;> try simp only [bind_ok,ite_true,ite_false,Bool.false_eq_true])
  · simp only [sect,decide_false,Bool.false_eq_true,ite_false]
    repeat first | exact ⟨_,rfl⟩ | split
end

abbrev lib : ExportInputs := MachoOfferWitness.input

private theorem objects_val : lib.objects.val = [object] := Slice.from_val _ _
private theorem symbols_val : object.symbols.val = rows := alloc.vec.Vec.from_val _ _
private theorem commons_val : lib.common_symbols.val = [⟨0#usize,3#u32,0x5000#u64,1#u8,false⟩] := Slice.from_val _ _
private theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem gathers {par : bald_par.Par} {kept : Kept} (every : kept.every_name = true) : ∃ v, collect_exports par lib kept = ok v := by
  classical
  have empty : core.slice.Slice.is_empty lib.aliases = ok true := by simp [core.slice.Slice.is_empty,lib,MachoOfferWitness.input,Slice.length]
  have max : 2^32-1 ≤ Std.Usize.max := by scalar_tac
  have sum : (lib.objects.val.map fun x => (alloc.vec.Vec.deref x.symbols).val.length).sum = 2 := by
    rw [objects_val]; simp only [List.map_cons,List.map_nil,deref_val,symbols_val]; rfl
  let value (o : Std.Usize) (x : bald_macho_input.MachoObject) (p : Std.Usize × Entry) : Option bald_macho_dyld.Export :=
    if h : ∃ r, symbol_export lib x p.2 o p.1 kept = ok r then h.choose else none
  obtain ⟨v,picked,short⟩ := ParFlat.picks_run (par := par) (items := lib.objects)
    (fn := collect_exports.closure.Insts.CoreOpsFunctionFnTuplePairUsizeShared4MachoObjectFilterMapEnumerateIter6Nlist64closure)
    (inner := collect_exports.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared21Nlist64OptionExport)
    (f := (lib,kept)) (fun x => alloc.vec.Vec.deref x.symbols) (fun o x => (x,lib,o,kept)) value
    (fun _ _ => (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)) (by
      intro o x k y object_ symbol_
      rw [objects_val] at object_
      obtain ⟨rfl,rfl⟩ : o = 0#usize ∧ object = x := by
        match h : o.val with
        | 0 => rw [h] at object_; exact ⟨UScalar.eq_of_val_eq h,Option.some.inj object_⟩
        | n+1 => rw [h] at object_; simp at object_
      rw [deref_val,symbols_val] at symbol_
      have small : k.val < 2 := (List.getElem?_eq_some_iff.mp symbol_).1
      have shown : ∃ r, symbol_export lib object y 0#usize k kept = ok r := symbol_runs (known k y symbol_) every
      obtain ⟨i,checked,wraps,_⟩ := Straight.plusSize k 8#usize (by change k.val+8 ≤ _; omega)
      simp only [collect_exports.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared21Nlist64OptionExport,collect_exports.closure.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared21Nlist64OptionExport.call_mut,checked,wraps,lift,bind_ok,show bald_macho_input.MachoObject.prefetch_name object i = ok () from rfl,uncurry_apply_pair]
      rw [shown.choose_spec]
      simp only [bind_ok,value,dite_eq_left shown])
    (by rw [sum]; omega)
  rw [sum] at short
  obtain ⟨addr,checked,wraps,_⟩ := Straight.minus64 0x5000#u64 0#u64 (by decide)
  obtain ⟨w,push,_⟩ := Straight.result (alloc.vec.Vec.push_spec v (⟨called 3#u8,addr,false,.Regular,none⟩ : bald_macho_dyld.Export) (by change v.val.length < _; omega))
  have commons : collect_exports_loop lib ⟨lib.common_symbols,0⟩ lib.base v = ok w := by
    have a0 := (LoopRounds.item lib.common_symbols 0 _ [] (by rw [commons_val]; rfl)).1
    have a1 := LoopRounds.noItem lib.common_symbols 1 (by rw [commons_val]; rfl)
    unfold collect_exports_loop
    rw [LoopRounds.more (y := (⟨lib.common_symbols,1⟩,w)) (by
        simp only [collect_exports_loop.body,a0,bind_ok,uncurry_apply_pair,Bool.false_eq_true,ite_false,checked,wraps,lift,show lib.base = 0#u64 from rfl,
          show bald_macho_names.NameTable.Insts.CoreOpsIndexIndexNameIdSliceU8.index lib.names 3#u32 = ok (called 3#u8) from rfl,push]),
      LoopRounds.last (y := w) (by simp only [collect_exports_loop.body,a1,bind_ok,uncurry_apply_pair])]
  refine ⟨w,?_⟩
  unfold collect_exports
  simp only [empty,bind_ok,not_true_eq_false,ite_false]
  exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass picked _).trans ((Straight.pass rfl _).trans ((Straight.pass commons _).trans rfl)))))

/-- No library name with a weak definition is defined here. -/
theorem none_replaced : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorFilter
      (core.iter.traits.iterator.IteratorCopied (std.collections.hash.set.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAK
        (Slice Std.U8)) (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))) collect.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared3SliceU8Bool)
      (std.collections.hash.set.HashSetTSGlobal.Insts.CoreIterTraitsCollectFromIterator
        (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)) (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash
        U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault) ⟨⟨lib.dylib_weak_exports.keys⟩,(lib.globals,lib.names)⟩ = ok ⟨[]⟩ := by
  have yields := ((listed_ lib.dylib_weak_exports.keys).copied (Shared0T.Insts.CoreMarkerCopy (Slice Std.U8))).filter
    collect.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared3SliceU8Bool (lib.globals,lib.names) (fun _ => false) (fun s _ =>
      (Straight.pass (x := none) rfl _).trans ((Straight.pass (x := false) rfl _).trans rfl))
  rw [List.filter_false] at yields
  cases yields with
  | nil next => 
    refine (Straight.pass rfl _).trans ?_
    refine LoopRounds.last ?_
    refine (Straight.pass next _).trans rfl

/-- **The exports of the library are collected.** -/
theorem runs (par : bald_par.Par) : ∃ out, collect par lib = ok out := by
  unfold collect
  have dyld : bald_macho_core.OutputMode.has_dyld lib.mode = ok true := by simp [bald_macho_core.OutputMode.has_dyld,lib,MachoOfferWitness.input]
  have dylib_ : bald_macho_core.OutputMode.is_dylib_like lib.mode = ok true := by simp [bald_macho_core.OutputMode.is_dylib_like,lib,MachoOfferWitness.input]
  simp only [dyld,dylib_,bind_ok,ite_true]
  obtain ⟨v,gathered⟩ := gathers (par := par) (kept := ⟨true,⟨[]⟩⟩) rfl
  have all : filter_exports v lib.exported lib.unexported = ok v := by
    unfold filter_exports
    exact (Straight.pass (x := v) rfl _).trans rfl
  suffices ∃ out, (do
      let i1 ← core.slice.Slice.iter (alloc.vec.Vec.deref v)
      let (weak_exports, _) ← core.slice.iter.IteratorSliceIter.any collect.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3ExportBool i1 ()
      ok (⟨alloc.vec.Vec.new _,v,weak_exports⟩ : Exports)) = ok out by
    obtain ⟨out,rest⟩ := this
    exact ⟨out,(Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass none_replaced _).trans
      ((Straight.pass gathered _).trans ((Straight.pass all _).trans ((Straight.pass (x := true) rfl _).trans ((Straight.pass (x := alloc.vec.Vec.new _) rfl _).trans rest)))))))⟩
  have any := core.slice.iter.IteratorSliceIter.any_eq collect.closure_3.Insts.CoreOpsFunctionFnMutTupleShared3ExportBool () (fun e => e.weak) (fun _ => rfl) (alloc.vec.Vec.deref v) 0
  simp only [show core.slice.Slice.iter (alloc.vec.Vec.deref v) = ok ⟨alloc.vec.Vec.deref v,0⟩ from rfl,bind_ok,any,uncurry_apply_pair]
  exact ⟨_,rfl⟩

/-- **All assumptions about the exports of a library hold**, and this is what they say. -/
theorem collects (par : bald_par.Par) : ∃ out, collect par lib = ok out ∧ Collected lib offering selected (fun _ => true) (fun _ => false) out := by
  obtain ⟨out,run⟩ := runs par
  exact ⟨out,run,collected tabled added chooses nofun nofun run⟩
#print axioms collects

/-! ## What the claim asks for -/

def link : MachoLink.Meaning.Link := { (default : MachoLink.Meaning.Link) with
  job := { (default : MachoLink.Job) with resolved := { offered := ({} : Std.HashMap String MachoLink.Offered).insert (nameOf (called 4#u8)) { (default : MachoLink.Offered) with provider := { (default : MachoLink.Provider) with weak := true } } } } }
def seen_ : MachoLink.Meaning.Seen := ⟨.empty,{ (default : MachoLink.View) with kind := 6 },default,{},#[]⟩

private theorem names_some {n : String} (h : n = nameOf (called 1#u8) ∨ n = nameOf (called 2#u8) ∨ n = nameOf (called 3#u8)) : (selected.names n).isSome = true := by
  unfold selected
  dsimp only
  split
  · rfl
  split
  · rfl
  split
  · rfl
  · rename_i a b c; simp [a,b,c] at h

private theorem listed_names {e : MachoLink.Export} (lists : offering.Lists selected e) :
    e.name = nameOf (called 1#u8) ∨ e.name = nameOf (called 2#u8) ∨ e.name = nameOf (called 3#u8) := by
  cases lists with
  | symbol row shows meant =>
    unfold offering at row
    dsimp only at row
    split at row
    · obtain ⟨y,at_,rfl⟩ := Option.map_eq_some_iff.mp row
      have : y ∈ rows := List.mem_of_getElem? at_
      simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl rfl)
    · cases row
  | common at_ =>
    unfold offering at at_
    dsimp only at at_
    split at at_
    · exact .inr (.inr (by assumption))
    · cases at_
  | «alias» mem => simp [offering] at mem

theorem announced {out : Exports} (none_ : out.strong_overrides.val = []) : MachoOfferStage.Announced lib out offering selected link seen_ (fun _ => true) (fun _ => false) [] where
  picked n _ := by rfl
  hides := nofun
  shown _ _ := rfl
  kind := by decide
  base := by rfl
  passes := by simp
  all := by
    have : link.job.reexports = [] := by decide +kernel
    rw [this]; simp
  weak n h := by
    refine ⟨called 4#u8,List.mem_singleton_self _,?_⟩
    by_contra other
    simp [link,Std.HashMap.getElem?_insert,other] at h
  header := by
    have other : nameOf (called 4#u8) ≠ MachoLink.Meaning.Link.headerName := by decide +kernel
    simp [link,Std.HashMap.getElem?_insert,other]
  known e lists _ := names_some (listed_names lists)
  flags h := absurd none_ h

/-- **What is collected is the list that the claim asks for.** -/
theorem agrees (par : bald_par.Par) : ∃ out, collect par lib = ok out ∧ offering.Listed selected link seen_ (out.exports.val.map (MachoOfferSymbol.seen lib.base.val) ++ []) := by
  obtain ⟨out,run,right⟩ := collects par
  refine ⟨out,run,MachoOfferStage.listed right (announced ?_)⟩
  refine List.eq_nil_iff_forall_not_mem.mpr fun s m => ?_
  obtain ⟨e,there,rfl,_,key⟩ := right.honest s m
  obtain ⟨_,_,_,lists | ⟨no,_⟩⟩ := right.own e there
  · -- No export has the name that the libraries have.
    have name_ : e.name = called 4#u8 := List.mem_singleton.mp key
    have := listed_names lists
    change nameOf e.name = _ ∨ nameOf e.name = _ ∨ nameOf e.name = _ at this
    rw [name_] at this
    exact absurd this (by decide +kernel)
  · cases no
#print axioms agrees
end MachoOfferRun
