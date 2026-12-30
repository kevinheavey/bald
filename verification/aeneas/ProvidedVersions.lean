import OwnVersions
import ParLaws

/-! Which version each dynamic symbol has: that of the library that provides it, or a number of the file's own. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId GlobalId)
open bald_resolve_types (DynamicSource)
open PartialLoop (Gives got)
open MapLooks (look)
open NumberedVersions (read_at)
namespace ProvidedVersions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- Where a dynamic symbol comes from: what layout found, else what the resolution says. 0 stands for no library, and `d + 1` for the library `d`. -/
def chosen (s : symbols.Symbols (σ := σ)) (g : GlobalId) : Option DynamicSource :=
  ((look s.effective g).map (·.source)).or ((s.resolution.globals.val[g.val]?).bind fun x => match x.def with
    | .Dynamic source .. => some source
    | .WeakUndef | .DeferredUndef => some 0#u32
    | _ => none)

/-- The library `d` defines the symbol with the version `v`. GNU ld needs no versions of libraries that only other libraries need. -/
def Offers (s : symbols.Symbols (σ := σ)) (g : GlobalId) (d : DsoId) (v : Slice Std.U8) : Prop :=
  ∃ library global text symbol, s.dsos.val[d.val]? = some library ∧ s.resolution.globals.val[g.val]? = some global ∧ bald_resolve_types.Global.impl.name global = ok text ∧
    library.definition text = ok (some symbol) ∧ symbol.version = some v ∧
    (s.lld = false → library.indirect = false ∧ library.copied_dependency = false)

def Provided (s : symbols.Symbols (σ := σ)) (g : GlobalId) (d : DsoId) (v : Slice Std.U8) : Prop :=
  (∃ source, chosen s g = some source ∧ source.val = d.val + 1) ∧ Offers s g d v

/-- The number that `.symver` gives, else that of the symbol's node in the version script. -/
def mapped (s : symbols.Symbols (σ := σ)) (g : GlobalId) : Std.U16 :=
  (look s.definitions.explicit_versions g).getD
    ((((s.nodes.nodes.val[g.val]?).filter (· ≠ core.num.U32.MAX)).bind fun n => s.definitions.node_versions.val[n.val]?).getD 1#u16)

/-- Only a symbol that the file defines has one of the file's own versions. -/
def ownNumber (s : symbols.Symbols (σ := σ)) (g : GlobalId) : Std.U16 :=
  if chosen s g = none then mapped s g else 1#u16

/-- The file defines the symbol: neither a library nor the loader has to find it. -/
def Defines (s : symbols.Symbols (σ := σ)) (g : GlobalId) : Prop :=
  chosen s g = none ∧ ∀ x, s.resolution.globals.val[g.val]? = some x →
    x.def ≠ .WeakUndef ∧ x.def ≠ .DeferredUndef ∧ ∀ source type size weak, x.def ≠ .Dynamic source type size weak

omit [Calls σ] in
theorem defines {s : symbols.Symbols (σ := σ)} {g : GlobalId} (h : chosen s g = none) : Defines s g := by
  refine ⟨h,fun x at_ => ?_⟩
  unfold chosen at h
  rw [at_,Option.or_eq_none_iff] at h
  refine ⟨fun d => ?_,fun d => ?_,fun _ _ _ _ d => ?_⟩ <;> simp [d] at h

/-- What `needs::assign` has to number. LLD gives a symbol that nothing defines the number 0. -/
def Right (s : symbols.Symbols (σ := σ)) (g : GlobalId) : core.result.Result (DsoId × Slice Std.U8) Std.U16 → Prop
  | .Ok (d,v) => Provided s g d v
  | .Err n => (∀ d v, ¬Provided s g d v) ∧ n = if s.lld = true ∧ chosen s g = some 0#u32 then 0#u16 else ownNumber s g

theorem same (g x : GlobalId) : bald_input_types.GlobalId.Insts.CoreCmpEq.partialEqInst.eq g x = ok (decide (g = x)) := by
  change bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq g x = _
  simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp

theorem source_right (source : DynamicSource) : Gives source.dso fun o => ∀ d : DsoId, o = some d ↔ source.val = d.val + 1 := by
  unfold bald_resolve_types.DynamicSource.dso
  by_cases zero : source = 0#u32
  · rw [ite_eq_left zero]
    exact Gives.ret fun d => ⟨fun h => (by cases h),fun h => (by rw [zero] at h; simp at h)⟩
  · rw [ite_eq_right zero]
    have pos : 1 ≤ source.val := by
      rcases Nat.eq_zero_or_pos source.val with h | h
      · exact absurd (UScalar.eq_of_val_eq (by simpa using h)) zero
      · exact h
    refine Gives.step fun i minus => Gives.step fun d make => Gives.ret fun d' => ?_
    have num : i.val + 1 = source.val := by
      obtain ⟨z,checked,wrapped,is_z⟩ := Straight.minus32 source 1#u32 pos
      obtain rfl : z = i := by simpa [checked,wrapped,lift] using minus
      rw [is_z,show (1#u32 : Std.U32).val = 1 from rfl]; omega
    obtain rfl : i = d := by simpa [bald_input_types.DsoId.from_u32] using make
    constructor
    · intro h; obtain rfl := Option.some.inj h; exact num.symm
    · intro h; exact congrArg some (UScalar.eq_of_val_eq (by omega))

omit [Calls σ] in
theorem mapped_right (s : symbols.Symbols (σ := σ)) (g : GlobalId) :
    Gives (symbols.Definitions.version s.definitions s.nodes g) fun n => n = mapped s g := by
  unfold symbols.Definitions.version mapped
  simp only [std.collections.hash.map.HashMap.get,MapLooks.found _ _ _ (same g),bind_ok]
  cases look s.definitions.explicit_versions g with
  | some n => exact Gives.ret rfl
  | none =>
    refine Gives.step fun i index => Gives.step fun node found => ?_
    obtain rfl : UScalar.cast .Usize g = i := by simpa [bald_input_types.GlobalId.index] using index
    refine Gives.imp (OwnVersions.node_right _ _) fun n is => ?_
    rw [is]
    have node_ : node = ((s.nodes.nodes.val[g.val]?).filter (· ≠ core.num.U32.MAX)).map fun n => UScalar.cast .Usize n := by
      unfold bald_version_script.ExportNodes.get at found
      have read : (s.nodes.nodes.deref).val[(UScalar.cast .Usize g : Std.Usize).val]? = s.nodes.nodes.val[g.val]? := by rw [wide]; simp [alloc.vec.Vec.deref]
      simp only [core.slice.Slice.get,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,read,bind_ok] at found
      cases at_ : s.nodes.nodes.val[g.val]? with
      | none =>
        rw [at_] at found
        simpa [core.option.Option.copied,core.option.Option.filter,core.option.Option.map] using found.symm
      | some n =>
        rw [at_] at found
        have most : core.num.U32.MAX.val = U32.rMax := by simp
        by_cases no : n = core.num.U32.MAX
        · have no' : n.val = U32.rMax := by rw [no]; exact most
          rw [show (some n).filter (· ≠ core.num.U32.MAX) = none by simp [Option.filter,no']]
          simpa [core.option.Option.copied,core.option.Option.filter,core.option.Option.map,no',bald_version_script.ExportNodes.NONE,
            bald_version_script.ExportNodes.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool,
            bald_version_script.ExportNodes.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once] using found.symm
        · have no' : ¬n.val = U32.rMax := fun h => no (UScalar.eq_of_val_eq (h.trans most.symm))
          rw [show (some n).filter (· ≠ core.num.U32.MAX) = some n by simp [Option.filter,no']]
          simpa [core.option.Option.copied,core.option.Option.filter,core.option.Option.map,no',bald_version_script.ExportNodes.NONE,
            bald_version_script.ExportNodes.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool,
            bald_version_script.ExportNodes.get.closure.Insts.CoreOpsFunctionFnOnceTupleShared1U32Bool.call_once,
            bald_version_script.ExportNodes.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Usize,
            bald_version_script.ExportNodes.get.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32Usize.call_once] using found.symm
    subst node_
    cases (s.nodes.nodes.val[g.val]?).filter (· ≠ core.num.U32.MAX) <;> simp [alloc.vec.Vec.deref]

theorem metadata_right (s : symbols.Symbols (σ := σ)) (g : GlobalId) :
    Gives (base.dynamic_metadata g s.resolution s.effective) fun o => o.map (·.source) = chosen s g := by
  unfold base.dynamic_metadata chosen
  simp only [std.collections.hash.map.HashMap.get,MapLooks.found _ _ _ (same g),bind_ok]
  cases look s.effective g with
  | some e =>
    refine Gives.step fun o copy => ?_
    obtain rfl : some e = o := by simpa [core.option.Option.copied] using copy
    exact Gives.ret rfl
  | none =>
    refine Gives.step fun o copy => ?_
    obtain rfl : none = o := by simpa [core.option.Option.copied] using copy
    simp only [core.option.Option.or_else,base.dynamic_metadata.closure.Insts.CoreOpsFunctionFnOnceTupleOptionEffectiveDynamic.call_once]
    refine Gives.step fun i index => Gives.step fun x read => ?_
    obtain rfl : UScalar.cast .Usize g = i := by simpa [bald_input_types.GlobalId.index] using index
    have at_ := got _ read
    rw [wide] at at_
    rw [at_]
    dsimp only [Option.map_none,Option.none_or,Option.bind_some]
    cases x.def <;> first
      | exact Gives.ret rfl
      | exact Gives.step fun _ _ => Gives.ret (by simp [bald_resolve_types.DynamicSource.UNRESOLVED])

theorem offered (s : symbols.Symbols (σ := σ)) (d : DsoId) (g : GlobalId) :
    Gives (symbols.Symbols.library_version s d g) fun o => ∀ v, Offers s g d v ↔ o = some v := by
  unfold symbols.Symbols.library_version
  refine Gives.step fun i index => Gives.step fun library at_ => ?_
  obtain rfl : UScalar.cast .Usize d = i := by simpa [bald_input_types.DsoId.index] using index
  have at_ : s.dsos.val[d.val]? = some library := by
    have := read_at _ at_
    rwa [wide] at this
  have rest : Gives (do
      let i ← bald_input_types.GlobalId.index g
      let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_resolve_types.Global) s.resolution.globals i
      let text ← bald_resolve_types.Global.impl.name x
      let o ← bald_dynamic.SharedObject.definition library text
      let cf ← core.option.Try.branch o
      match cf with
      | core.ops.control_flow.ControlFlow.Continue symbol => ok symbol.version
      | core.ops.control_flow.ControlFlow.Break residual => core.option.FromResidual.from_residual (Slice Std.U8) residual)
      fun o => (s.lld = false → library.indirect = false ∧ library.copied_dependency = false) → ∀ v, Offers s g d v ↔ o = some v := by
    refine Gives.step fun i index => Gives.step fun x read => Gives.step fun text spelled => Gives.step fun found defines => ?_
    obtain rfl : UScalar.cast .Usize g = i := by simpa [bald_input_types.GlobalId.index] using index
    have at_x := got _ read
    rw [wide] at at_x
    have only_ : ∀ v, Offers s g d v → ∃ symbol, found = some symbol ∧ symbol.version = some v := by
      rintro v ⟨library',x',text',symbol,a,b,c,e,f,-⟩
      obtain rfl : library = library' := by simpa [at_] using a
      obtain rfl : x = x' := by simpa [at_x] using b
      obtain rfl : text = text' := by simpa [spelled] using c
      exact ⟨symbol,by simpa [defines] using e,f⟩
    cases found with
    | none =>
      simp only [core.option.Try.branch,bind_ok,core.option.FromResidual.from_residual]
      exact Gives.ret fun _ v => ⟨fun h => (by obtain ⟨_,h,_⟩ := only_ v h; cases h),fun h => (by cases h)⟩
    | some symbol =>
      simp only [core.option.Try.branch,bind_ok]
      refine Gives.ret fun manner v => ⟨fun h => ?_,fun h => ⟨library,x,text,symbol,at_,at_x,spelled,defines,h,manner⟩⟩
      obtain ⟨_,h,is⟩ := only_ v h
      obtain rfl := Option.some.inj h
      exact is
  have never (no : ¬(s.lld = false → library.indirect = false ∧ library.copied_dependency = false)) : ∀ v, Offers s g d v ↔ none = some v := by
    refine fun v => ⟨fun ⟨library',_,_,_,a,_,_,_,_,manner⟩ => ?_,fun h => by cases h⟩
    obtain rfl : library = library' := by simpa [at_] using a
    exact absurd manner no
  cases lld : s.lld with
  | true => exact Gives.imp rest fun o h => h (by simp [lld])
  | false =>
    cases one : library.indirect with
    | true => exact Gives.ret (never (by simp [lld,one]))
    | false =>
      cases two : library.copied_dependency with
      | true => exact Gives.ret (never (by simp [lld,two]))
      | false => exact Gives.imp rest fun o h => h (by simp [one,two])

/-- Each symbol gets the version of its library, or its own number. -/
theorem version_right (s : symbols.Symbols (σ := σ)) (g : GlobalId) : Gives (symbols.Symbols.version s g) (Right s g) := by
  unfold symbols.Symbols.version
  refine Gives.step fun metadata ran => ?_
  have is := metadata_right s g _ ran
  cases metadata with
  | none =>
    have is : chosen s g = none := is.symm
    refine Gives.step fun n ran => Gives.ret ⟨fun d v given => ?_,?_⟩
    · obtain ⟨⟨_,h,-⟩,-⟩ := given
      rw [is] at h; cases h
    rw [ite_eq_right (by rw [is]; simp),ownNumber,ite_eq_left is]
    exact mapped_right s g _ ran
  | some e =>
    have is : chosen s g = some e.source := is.symm
    have elsewhere : ownNumber s g = 1#u16 := ite_eq_right (by rw [is]; simp)
    refine Gives.step fun provider ran => ?_
    have from_ := source_right _ _ ran
    cases provider with
    | none =>
      have zero : e.source = 0#u32 := by
        by_contra no
        have pos : e.source.val ≠ 0 := fun h => no (UScalar.eq_of_val_eq (by simpa using h))
        have small := e.source.hBounds
        have := (from_ (Std.U32.ofNat (e.source.val - 1) (by scalar_tac))).2 (by simp; omega)
        cases this
      have nowhere : ∀ d v, ¬Provided s g d v := fun d v ⟨⟨source,h,num⟩,_⟩ => by
        rw [is] at h; obtain rfl := Option.some.inj h; cases (from_ d).2 num
      dsimp only
      cases lld : s.lld with
      | true => exact Gives.ret ⟨nowhere,by rw [ite_eq_left ⟨lld,by rw [is,zero]⟩]; simp [bald_elf_types.VER_NDX_LOCAL]⟩
      | false => exact Gives.ret ⟨nowhere,by rw [ite_eq_right (by simp [lld]),elsewhere]; simp [bald_elf_types.VER_NDX_GLOBAL]⟩
    | some d =>
      have num := (from_ d).1 rfl
      refine Gives.step fun o ran => ?_
      have offers := offered s d g _ ran
      cases o with
      | some v =>
        refine Gives.step fun p ran => ?_
        obtain rfl : some (d,v) = p := by
          simpa [core.option.Option.map,symbols.Symbols.version.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8PairDsoIdShared3SliceU8,
            symbols.Symbols.version.closure.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8PairDsoIdShared3SliceU8.call_once] using ran
        exact Gives.ret ⟨⟨e.source,is,num⟩,(offers v).2 rfl⟩
      | none =>
        refine Gives.step fun p ran => ?_
        obtain rfl : none = p := by simpa [core.option.Option.map] using ran
        refine Gives.ret ⟨fun d' v ⟨⟨source,h,num'⟩,offer⟩ => ?_,?_⟩
        · rw [is] at h
          obtain rfl := Option.some.inj h
          obtain rfl := Option.some.inj ((from_ d').2 num')
          cases (offers v).1 offer
        · rw [ite_eq_right,elsewhere]
          · simp [bald_elf_types.VER_NDX_GLOBAL]
          · rintro ⟨-,zero⟩
            rw [is] at zero
            obtain h := Option.some.inj zero
            rw [h] at num; simp at num

theorem each_right {α β : Type} {f : α → Result β} {P : α → β → Prop} (one : ∀ x, Gives (f x) (P x)) :
    ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ P xs ys
  | [], ys, ran => by
    obtain rfl : [] = ys := by simpa [bald_par.each] using ran
    exact .nil
  | x :: xs, ys, ran => by
    obtain ⟨y,here,ran⟩ := PartialLoop.bound (m := f x) ran
    obtain ⟨zs,rest,ran⟩ := PartialLoop.bound (m := bald_par.each f xs) ran
    obtain rfl : y :: zs = ys := by simpa using ran
    exact .cons (one x y here) (each_right one rest)

/-- The threads don't change this. -/
theorem versions_right (s : symbols.Symbols (σ := σ)) (par : bald_par.Par) (dynsyms : Slice GlobalId) :
    Gives (symbols.Symbols.versions s par dynsyms) fun r => List.Forall₂ (Right s) dynsyms.val r.val := by
  have lent : (rayon.iter.IntoParallelRefIterator.Blanket (SharedDataSlice.Insts.RayonIterIntoParallelIteratorIterSharedDataT GlobalId)).par_iter par dynsyms =
    ok ⟨par,dynsyms⟩ := rfl
  unfold symbols.Symbols.versions
  simp only [bald_par.Par.iter,rayon.iter.ParallelIterator.map.default,lent,bind_ok]
  intro r ran
  exact each_right (version_right s) (ParLaws.collect_map (ParLaws.gives_iter par dynsyms) _ _ ran)

#print axioms offered
#print axioms version_right
#print axioms versions_right
end ProvidedVersions
