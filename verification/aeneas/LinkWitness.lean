import LinkLibraries

/-! An example for `real_linked`, so that its assumptions can hold together: a dynamic program with one library and one undefined name, `x`, that the
library has. Bald binds the name to it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
universe v w
open bald_resolve_types (Global)
namespace Example
set_option maxRecDepth 8192
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- A world in which each library has every name, as a function of one byte. A short name is its text, and nothing else returns. -/
inductive World : Type

instance kinds : Foreign World := ⟨Unit,Unit,Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- What the library has. -/
def symbol : bald_dso_definitions.DsoSym := ⟨0#u8,false,false,false,2#u8,false,1#u16,1#u64,0#u64,none⟩

instance : Calls World := by
  constructor <;> intros <;>
    first
    | exact ok (some (0#usize,symbol))
    | exact ok ‹Slice Std.U8›
    | exact ok ()
    | exact fail .panic

def x : Slice Std.U8 := .from [120#u8] (by simp; scalar_tac)

/-- The command asks for `x` with `-u`, and no object defines it. -/
def wanted : Global (σ := World) := ⟨x,1#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def library : bald_dynamic.SharedObject (σ := World) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := ()
  strong_undefs := alloc.vec.Vec.new _
  extraction_resolved := ⟨[]⟩
  needed := alloc.vec.Vec.new _
  audit := alloc.vec.Vec.new _
  runpath := alloc.vec.Vec.new _
  refs := alloc.vec.Vec.new _
  as_needed := false
  common_checked := false
  indirect := false
  archive_mode := none
  copy_needed := false
  copied_dependency := false
  is_pie := false
  e_machine := 62#u16
  elf32 := false
  big_endian := false
  sections := ⟨0#u8,false,.from [] (by simp),.from [] (by simp),.from [] (by simp)⟩
  e_flags := 0#u32
  aarch64_features := 0#u32

/-- GNU ld's rules for a dynamic x86-64 program. -/
def rules : bind.Rules where
  reserved := ⟨some .X86_64,false,true,false⟩
  header_start := true
  scripted := false
  shared := false
  magic := false
  dynamic := true
  pic := false
  relocatable := false
  no_undefined := false
  unresolved := .Default
  undef_action := .Fail
  symbols := ⟨none,none,false,false,false,false⟩
  phys_start_stop := false
  standard_symbols := true

def input : Inputs (σ := World) where
  script_layout := none
  explicit_undefined := ⟨Unit,⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩,()⟩
  script_symbols := .from [] (by simp)
  files := .from [] (by simp)
  discarded := .from [] (by simp)
  dsos := .from [library] (by simp; scalar_tac)
  shared := false
  magic := false
  dynamic := true
  pic := false
  relocatable := false
  no_undefined := false
  unresolved := .Default
  undef_action := .Fail
  symbols := rules.symbols
  phys_start_stop := false
  standard_symbols := true

private theorem text : x.val = [120#u8] := Slice.from_val _ _

/-- No prefix of a name that a linker defines is in front of `x`. -/
private theorem stripped {N : Std.Usize} (a : Array Std.U8 N) (long : 1 < N.val) :
    core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 N) core.cmp.PartialEqU8 x a = ok none := by
  rw [core.slice.Slice.strip_prefix_u8 _ x a (Array.to_slice a) rfl]
  have size : (Array.to_slice a).val.length = N.val := by simp
  have : ¬ x.val.take (Array.to_slice a).length = (Array.to_slice a).val := by
    intro e
    have := congrArg List.length e
    rw [text] at this
    simp at this
    omega
  rw [ite_eq_right this]

private theorem no_marker : bald_resolve_types.start_stop_target x = ok none := by
  unfold bald_resolve_types.start_stop_target
  refine (Straight.pass (stripped _ (by decide)) _).trans ?_
  refine (Straight.pass (x := none) (stripped _ (by decide)) _).trans ?_
  simp

private theorem no_size : bald_resolve_types.startof_sizeof_target x = ok none := by
  unfold bald_resolve_types.startof_sizeof_target
  refine (Straight.pass (stripped _ (by decide)) _).trans ?_
  refine (Straight.pass (x := none) (stripped _ (by decide)) _).trans ?_
  simp

private theorem no_image (s : around.Around (σ := World)) : bind.is_image_symbol real rules s x = ok (false,s) := by
  have : bald_elf_reserved_symbols.may_be_linker_defined x = ok false := by
    have : Slice.len x < 3#usize := by
      show x.val.length < 3
      rw [text]; decide
    simp [bald_elf_reserved_symbols.may_be_linker_defined,this]
  simp [bind.is_image_symbol,rules,bald_elf_reserved_symbols.Policy.defines_image,bald_elf_reserved_symbols.Policy.defines,this]

/-- What the link makes of the name. -/
def linked : Global (σ := World) := {wanted with «def» := .Dynamic 1#u32 2#u8 1#u64 false}

private theorem is_linked : (.Dynamic ⟨BitVec.ofNat _ ((0#usize : Std.Usize).val+1)⟩ (importType symbol) symbol.size (decide (wanted.strong = 0#u32)) :
    bald_resolve_types.Definition) = linked.def := by
  simp [linked,importType,symbol,wanted,bald_elf_types.STT_GNU_IFUNC]
  rfl

private def nothing : bald_resolve_shard_state.UndefinedClassification :=
  ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

private theorem then_ {α : Type v} {β : Type w} {m : Result α} {x : α} (h : m = ok x) (f : α → Result β) : Std.bind m f = f x := by
  rw [h]; simp

private theorem bound_ (s : around.Around (σ := World)) (at_ index) (gave : real.provided s at_ wanted = ok (some linked.def,s)) :
    ∃ out, bind.bind real rules s at_ index wanted nothing = ok (linked,out,s) := by
  have named : bald_resolve_types.Global.impl.name wanted = ok x := rfl
  have none_ : bind.bounds_section real rules s wanted = ok (false,wanted,s) := by
    simp [bind.bounds_section,named,no_marker]
  have load : bind.bounds_load_image real rules s x = ok (false,s) := by simp [bind.bounds_load_image,rules]
  have size : bind.measures_section real rules s x = ok (false,s) := by simp [bind.measures_section,rules,no_size]
  have spelled_ : bind.bounds_spelled real rules s x = ok (none,s) := by simp [bind.bounds_spelled,rules]
  obtain ⟨v,pushed,_⟩ := Straight.result (alloc.vec.Vec.push_spec nothing.strong_dynamic_references index (by simp [nothing]; scalar_tac))
  have import_ : bind.import real rules s at_ index wanted nothing = ok (linked,{nothing with strong_dynamic_references := v},s) := by
    have reference : bald_resolve_types.Global.strong_ref wanted = ok (some .Forced) := rfl
    have ordinary : bald_resolve_types.tls_mismatch wanted.tls (decide ((2#u8 : Std.U8) = bald_elf_types.STT_TLS)) = ok false := by
      simp [bald_resolve_types.tls_mismatch,wanted,bald_elf_types.STT_TLS,lift]
    unfold bind.import
    refine (then_ reference _).trans ?_
    dsimp only
    rw [ite_eq_left (show wanted.visibility = 0#u8 from rfl)]
    refine (then_ gave _).trans ?_
    simp only [uncurry,linked]
    refine (then_ (x := (s,nothing.tls_candidates)) ?_ _).trans ?_
    · refine (then_ ordinary _).trans ?_
      simp
    · simp only [uncurry]
      rw [ite_eq_right (by simp [core.option.Option.is_none])]
      refine (then_ pushed _).trans ?_
      rfl
  refine ⟨{nothing with strong_dynamic_references := v},?_⟩
  unfold bind.bind
  rw [ite_eq_right (show ¬ rules.symbols.ld_lld = true by decide)]
  refine (then_ rfl _).trans ?_
  simp only [uncurry]
  refine (then_ named _).trans ?_
  refine (then_ (no_image s) _).trans ?_
  simp only [uncurry,Bool.false_eq_true,ite_false]
  refine (then_ none_ _).trans ?_
  simp only [uncurry,Bool.false_eq_true,ite_false]
  refine (then_ named _).trans ?_
  refine (then_ spelled_ _).trans ?_
  simp only [uncurry]
  refine (then_ load _).trans ?_
  simp only [uncurry,Bool.false_eq_true,ite_false]
  refine (then_ size _).trans ?_
  simp only [uncurry,Bool.false_eq_true,ite_false]
  exact import_

/-- The names that Bald looks up. -/
def names : Slice (Slice Std.U8) := .from [x] (by simp; scalar_tac)

/-- The link after it has looked them up. -/
def link (ps : alloc.vec.Vec (Option (Std.Usize × bald_dso_definitions.DsoSym))) : around.Around (σ := World) :=
  ⟨default,input,.from [] (by simp),none,none,ps,none,none⟩

private theorem step_ {α : Type v} {m : Result α} {f : α → Result (around.Around (σ := World))} (h : ∃ y, m = ok y)
    (k : ∀ y, m = ok y → ∃ ps, f y = ok (link ps)) : ∃ ps, Std.bind m f = ok (link ps) := by
  obtain ⟨y,is⟩ := h
  obtain ⟨ps,ran⟩ := k y is
  exact ⟨ps,(then_ is _).trans ran⟩

private theorem made : ∃ ps, around.Around.new default input names (.from [] (by simp)) = ok (link ps) := by
  unfold around.Around.new
  refine step_ ⟨_,rfl⟩ fun it start => ?_
  cases equal (show ok _ = ok it from start)
  refine step_ ?_ fun v _ => ?_
  · obtain ⟨w,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice input.dsos 0).collect (by simp)
    exact ⟨w,run⟩
  refine step_ ⟨_,rfl⟩ fun first _ => ?_
  refine step_ ⟨_,rfl⟩ fun b none_ => ?_
  have filled : b = false := by
    cases equal (show ok _ = ok b from none_)
    simp [input]
  subst filled
  simp only [Bool.false_eq_true,ite_false]
  refine step_ ⟨_,rfl⟩ fun i _ => ?_
  refine step_ ?_ fun j _ => ?_
  · first
      | exact ⟨_,rfl⟩
      | exact ⟨_,Straight.shl _ _ ⟨by decide,by
          show 10 < System.Platform.numBits
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide⟩⟩
  split
  · refine step_ ⟨_,rfl⟩ fun p1 s1 => ?_
    cases equal (show ok _ = ok p1 from s1)
    refine step_ ⟨_,rfl⟩ fun p2 s2 => ?_
    cases equal (show ok _ = ok p2 from s2)
    refine step_ ⟨_,rfl⟩ fun p3 s3 => ?_
    cases equal (show ok _ = ok p3 from s3)
    refine step_ ?_ fun ps _ => ⟨ps,rfl⟩
    obtain ⟨w,run,_⟩ := ParLaws.collect_ok (ParLaws.gives_map (inst := rayon.iter.len.MinLen.Insts.RayonIterParallelIterator
      (rayon.slice.Iter.Insts.RayonIterIndexedParallelIteratorSharedT (Slice Std.U8)))
      around.Around.new.closure.Insts.CoreOpsFunctionFnTupleShared7Shared1SliceU8OptionPairUsizeShared2DsoSym first
      (ParLaws.gives_iter default names) (ParLaws.each_pure _ (fun _ => some (0#usize,symbol)) names.val fun _ _ => rfl)) (by simp)
    exact ⟨w,run⟩
  · refine step_ ⟨_,rfl⟩ fun p1 s1 => ?_
    cases equal (show ok _ = ok p1 from s1)
    refine step_ ⟨_,rfl⟩ fun p2 s2 => ?_
    cases equal (show ok _ = ok p2 from s2)
    refine step_ ?_ fun ps _ => ⟨ps,rfl⟩
    obtain ⟨w,run,_⟩ := ((core.iter.traits.iterator.Iterator.Yields.ofSlice names 0).map
      around.Around.new.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared1SliceU8OptionPairUsizeShared2DsoSym first
      (fun _ => some (0#usize,symbol)) (fun n _ => (Straight.pass (x := some (0#usize,symbol)) rfl (fun o => ok (o,first))).trans rfl)).collect (by simp)
    exact ⟨w,run⟩

private theorem gave {ps} (made : around.Around.new default input names (.from [] (by simp)) = ok (link ps)) :
    real.provided (link ps) 0#usize wanted = ok (some linked.def,link ps) := by
  obtain ⟨_,has⟩ := new_exact made (found := fun _ => some (0#usize,symbol)) (fun _ _ _ _ _ _ => rfl) (fun no => by simp [input] at no)
  have here_ := has 0 x (by simp [names])
  show around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided (link ps) 0#usize wanted = _
  unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (Std.Usize × bald_dso_definitions.DsoSym)))
      (alloc.vec.Vec.deref (link ps).providers) 0#usize = ok (some (some (0#usize,symbol))) := by
    have : (link ps).providers.val[0]? = some (some (0#usize,symbol)) := by
      cases at_ : (link ps).providers.val[0]? with
      | none => rw [at_] at here_; cases here_
      | some o => rw [at_] at here_; exact congrArg some here_
    show ok _ = _
    simpa [alloc.vec.Vec.deref] using this
  refine (then_ read _).trans ?_
  refine (then_ (x := core.ops.control_flow.ControlFlow.Continue (some (0#usize,symbol))) rfl _).trans ?_
  dsimp only
  refine (then_ (x := core.ops.control_flow.ControlFlow.Continue (0#usize,symbol)) rfl _).trans ?_
  dsimp only
  refine (then_ (x := (false,link ps)) ?_ _).trans ?_
  · unfold around.Around.binds_weakly
    refine (then_ (x := some bald_resolve_types.StrongReference.Forced) rfl _).trans ?_
    simp [link,input,rules]
  simp only [uncurry]
  have number : bald_input_types.DsoId.from_usize_unchecked 0#usize = ok 0#u32 := by
    have small : UScalar.cast .U32 (0#usize : Std.Usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
    simp [bald_input_types.DsoId.from_usize_unchecked,lift,small,massert]
  have source : bald_resolve_types.DynamicSource.provider 0#u32 = ok 1#u32 := by
    have get : bald_input_types.DsoId.get 0#u32 = ok 0#u32 := rfl
    unfold bald_resolve_types.DynamicSource.provider
    refine (then_ get _).trans ?_
    first
      | rfl
      | (obtain ⟨z,run,is⟩ := Straight.result (Std.U32.add_spec (x := 0#u32) (y := 1#u32) (by simp; scalar_tac))
         have : z = 1#u32 := UScalar.eq_of_val_eq (by simpa using is)
         rw [this] at run
         have room : (0 : Nat) < U32.rMax := by simp [U32.rMax]
         have wraps : Std.U32.wrapping_add 0#u32 1#u32 = 1#u32 := UScalar.eq_of_val_eq (by simp [U32.wrapping_add_val_eq,U32.size,U32.numBits])
         simp [massert,core.num.U32.MAX,run,room,lift,wraps])
  have kind : symbol.import_type = ok 2#u8 := by simp [bald_dso_definitions.DsoSym.import_type,symbol,bald_elf_types.STT_GNU_IFUNC]
  refine (then_ number _).trans ((then_ source _).trans ((then_ kind _).trans rfl))

/-- `bind_all` with one name: one round of its loop. -/
private theorem single {ps out} (one : bind.bind real rules (link ps) 0#usize 0#u32 wanted nothing = ok (linked,out,link ps)) :
    bind.bind_all real rules (link ps) (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing =
      ok (.from [linked] (by simp; scalar_tac),out,link ps) := by
  let gs : Slice (Global (σ := World)) := .from [wanted] (by simp; scalar_tac)
  let ks : Slice Std.Usize := .from [0#usize] (by simp; scalar_tac)
  have number : bald_input_types.GlobalId.from_usize_unchecked 0#usize = ok 0#u32 := by
    have small : UScalar.cast .U32 (0#usize : Std.Usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
    simp [bald_input_types.GlobalId.from_usize_unchecked,lift,small,massert]
  have round : bind.bind_at real rules (link ps) 0#usize 0#usize gs nothing = ok (.from [linked] (by simp; scalar_tac),out,link ps) := by
    obtain ⟨⟨g,f⟩,run,is,back⟩ := Straight.result (Slice.index_mut_usize_spec gs 0#usize (by simp [gs]))
    have is : g = wanted := by rw [is]; simp [gs]
    unfold bind.bind_at
    refine (then_ number _).trans ((then_ run _).trans ?_)
    simp only [uncurry]
    rw [is]
    refine (then_ one _).trans ?_
    simp only [uncurry]
    have : f linked = .from [linked] (by simp; scalar_tac) := by
      rw [back]
      exact Slice.ext _ _ (by simp [gs])
    rw [this]
  have len : (Slice.len ks).val = 1 := by simp [ks]
  obtain ⟨j,val,next⟩ := LoopRounds.number 0#usize (Slice.len ks) (by rw [len]; decide)
  have done_ := LoopRounds.noNumber j (Slice.len ks) (by rw [len,val]; decide)
  have read : Slice.index_usize ks 0#usize = ok 0#usize := by simp [Slice.index_usize,ks]
  have whole : bind.bind_all_loop real ⟨0#usize,Slice.len ks⟩ rules (link ps) gs ks nothing.start_stop_defined nothing.strong_dynamic_references
      nothing.start_stop_renamed nothing.tls_candidates nothing.absolute_defined =
      ok (link ps,.from [linked] (by simp; scalar_tac),out.start_stop_defined,out.strong_dynamic_references,out.start_stop_renamed,out.tls_candidates,
        out.absolute_defined) := by
    rw [bind.bind_all_loop,loop.eq_1]
    simp only [bind.bind_all_loop.body]
    rw [next]
    simp only [bind_ok,uncurry]
    rw [read]
    simp only [bind_ok]
    have same_ : (⟨nothing.start_stop_defined,nothing.strong_dynamic_references,nothing.start_stop_renamed,nothing.tls_candidates,
      nothing.absolute_defined⟩ : bald_resolve_shard_state.UndefinedClassification) = nothing := rfl
    rw [same_,round]
    simp only [bind_ok,uncurry]
    rw [loop.eq_1]
    simp only [done_,bind_ok,uncurry]
  show bind.bind_all real rules (link ps) gs ks nothing = _
  unfold bind.bind_all
  exact (then_ whole _).trans rfl

end Example
open Example

/-- **The assumptions of `real_linked` hold together.** In this link, `bind_all` returns, and `x` gets the first library's definition. -/
theorem Example.real_linked_holds : ∃ a a' gs' out', around.Around.new default input names (.from [] (by simp)) = ok a ∧
    bind.bind_all real rules a (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing = ok (gs',out',a') ∧
    ∃ g', gs'.val[0]? = some g' ∧ g'.def = linked.def := by
  obtain ⟨ps,made_⟩ := made
  obtain ⟨out,one⟩ := bound_ (link ps) 0#usize 0#u32 (gave made_)
  have ran := single one
  have all := real_linked (names := names) ⟨rfl,rfl,rfl⟩ made_ rfl (found := fun _ => some (0#usize,symbol)) (fun _ _ _ _ _ _ => rfl)
    (fun no => by simp [input] at no) (undefined := .from [0#usize] (by simp; scalar_tac)) (by simp) (gs := .from [wanted] (by simp; scalar_tac))
    (fun k i g n at_ here_ named => by
      have zero : k = 0 ∧ i = 0 := by
        rcases k with _ | k <;> simp at at_
        exact ⟨rfl,at_⟩
      obtain ⟨rfl,rfl⟩ := zero
      have : g = wanted := by simpa using here_.symm
      rw [this] at named
      cases equal (show ok x = ok n from named)
      simp [names]) ran
  refine ⟨_,_,_,_,made_,ran,?_⟩
  obtain ⟨size,each⟩ := all
  have first : (Slice.from [wanted] (by simp; scalar_tac) : Slice (Global (σ := World))).val[0]? = some wanted := by simp
  have ordinary : Ordinary wanted := by
    intro n named
    cases equal (show ok x = ok n from named)
    rw [show NameBytes.bytes x = [120] by simp [NameBytes.bytes,text]]
    decide
  cases now : (Slice.from [linked] (by simp; scalar_tac) : Slice (Global (σ := World))).val[0]? with
  | none => simp at now
  | some g' =>
    refine ⟨g',rfl,?_⟩
    obtain ⟨n,h,named,asked,has,_⟩ := ((each 0 wanted g' first now).2 (by simp) ordinary).visible rfl
    have := has _ rfl
    rcases asked with rfl | ⟨no,_⟩
    · rw [this]; exact is_linked
    · cases no

#print axioms Example.real_linked_holds
end bald_resolve_bind_undefined
