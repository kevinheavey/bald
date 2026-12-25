import SameLibrary
import DsoWitness
import DsoByHand

/-! An example for `real_linked` and `same_library`, so that their assumptions can hold together: a dynamic program with one library and one undefined name, `f`,
that the library has. The library is the small file of `DsoWitness`, as `DsoByHand` writes it down or as Bald's parser reads it, and the search is the translated one. Bald binds the name to it. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_bind_undefined
universe v w
open bald_resolve_types (Global)
open SystemLink (Outlook)
open _root_.bald_dynamic (Of letters doubled)
namespace Example
set_option maxRecDepth 8192
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

/-- A world in which the binder calls the translated search. The definitions of a library are that library in the other translation. A short name is its text,
and nothing else returns. -/
inductive World : Type

/-- The other world, in which the parser and the search run. -/
abbrev Outer := _root_.bald_dynamic.World

local instance kinds : Foreign World := ⟨Lib Outer,Search Outer,Slice Std.U8,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- These libraries in the other translation. -/
def others (v : alloc.vec.Vec (bald_dynamic.SharedObject (σ := World))) : alloc.vec.Vec (Lib Outer) :=
  .from (v.val.map (·.defs)) (by rw [List.length_map]; exact v.property)

/-- The search over these libraries, for few names. -/
def searchOf (v : alloc.vec.Vec (bald_dynamic.SharedObject (σ := World))) : Search Outer := ⟨others v,none⟩

/-- What the search returns, as the binder's translation writes it. -/
noncomputable def asked (s : Search Outer) (n : Slice Std.U8) : Result (Option (Std.Usize × bald_dso_definitions.DsoSym)) := do
  let o ← _root_.bald_dso_first_definition.FirstDefinitions.get s n
  ok (o.map fun x => (x.1,record x.2))

noncomputable local instance calls : Calls World := by
  constructor <;>
    first
    | exact fun par v n => _root_.bald_dso_first_definition.FirstDefinitions.new (σ := _root_.bald_dso_first_definition.Real Outer) par (others v) n
    | exact asked
    | (intros; exact ok ‹Slice Std.U8›)
    | (intros; exact ok ())
    | (intros; exact fail .panic)

def x : Slice Std.U8 := .from [102#u8] (by simp; scalar_tac)

/-- The command asks for `f` with `-u`, and no object defines it. -/
def wanted : Global (σ := World) := ⟨x,1#u32,.WeakUndef,0#u8,0#u8,0#u8,0#u8,.None,false,false,0#u8⟩

def library (u : Lib Outer) : bald_dynamic.SharedObject (σ := World) where
  dynsym_base := 0#usize
  rank := 0#u32
  grouped := false
  has_variant_cc := false
  has_tls_definitions := false
  has_ifunc_definitions := false
  has_version_definitions := false
  «name» := ""
  soname := alloc.vec.Vec.new _
  defs := u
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

def input (u : Lib Outer) : Inputs (σ := World) where
  script_layout := none
  explicit_undefined := ⟨Unit,⟨⟨⟨fun _ _ => ok false⟩,fun _ _ => ok (false,())⟩,fun _ _ => ok false⟩,()⟩
  script_symbols := .from [] (by simp)
  files := .from [] (by simp)
  discarded := .from [] (by simp)
  dsos := .from [library u] (by simp; scalar_tac)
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

private theorem text : x.val = [102#u8] := Slice.from_val _ _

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
def linked (symbol : bald_dso_definitions.DsoSym) : Global (σ := World) := {wanted with «def» := .Dynamic 1#u32 (importType symbol) symbol.size false}

/-- The search finds this definition of the name in the library. It is a function or a plain variable. -/
structure Has (u : Lib Outer) (symbol : bald_dso_definitions.DsoSym) : Prop where
  found : bald_dso_first_definition.FirstDefinitions.get (σ := World) (⟨.from [u] (by simp; scalar_tac),none⟩ : Search Outer) x = ok (some (0#usize,symbol))
  plain : importType symbol ≠ bald_elf_types.STT_TLS

variable {u : Lib Outer} {symbol : bald_dso_definitions.DsoSym}

private theorem finds (h : Has u symbol) (v : alloc.vec.Vec (bald_dynamic.SharedObject (σ := World))) (whole : v.val = [library u]) :
    bald_dso_first_definition.FirstDefinitions.get (σ := World) (searchOf v) x = ok (some (0#usize,symbol)) := by
  rw [← h.found]
  unfold searchOf others
  congr 2
  simp [whole,library]

/-- Bald builds no index for one name. -/
private theorem searched (par) (v : alloc.vec.Vec (bald_dynamic.SharedObject (σ := World))) (whole : v.val = [library u]) (n : Std.Usize) (one : n.val = 1) :
    bald_dso_first_definition.FirstDefinitions.new par v n = ok (searchOf v) :=
  _root_.bald_dso_first_definition.small_new (σ := _root_.bald_dso_first_definition.Real Outer) par (others v) n (by
    rw [one,show (others v).val.length = v.val.length by simp [others],whole,List.length_singleton]; decide)

private theorem is_linked : (.Dynamic ⟨BitVec.ofNat _ ((0#usize : Std.Usize).val+1)⟩ (importType symbol) symbol.size (decide (wanted.strong = 0#u32)) :
    bald_resolve_types.Definition) = (linked symbol).def := by
  simp [linked,wanted]
  rfl

private def nothing : bald_resolve_shard_state.UndefinedClassification :=
  ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩

private theorem then_ {α : Type v} {β : Type w} {m : Result α} {x : α} (h : m = ok x) (f : α → Result β) : Std.bind m f = f x := by
  rw [h]; simp

private theorem bound_ (h : Has u symbol) (s : around.Around (σ := World)) (at_ index) (gave : real.provided s at_ wanted = ok (some (linked symbol).def,s)) :
    ∃ out, bind.bind real rules s at_ index wanted nothing = ok ((linked symbol),out,s) := by
  have named : bald_resolve_types.Global.impl.name wanted = ok x := rfl
  have none_ : bind.bounds_section real rules s wanted = ok (false,wanted,s) := by
    simp [bind.bounds_section,named,no_marker]
  have load : bind.bounds_load_image real rules s x = ok (false,s) := by simp [bind.bounds_load_image,rules]
  have size : bind.measures_section real rules s x = ok (false,s) := by simp [bind.measures_section,rules,no_size]
  have spelled_ : bind.bounds_spelled real rules s x = ok (none,s) := by simp [bind.bounds_spelled,rules]
  obtain ⟨v,pushed,_⟩ := Straight.result (alloc.vec.Vec.push_spec nothing.strong_dynamic_references index (by simp [nothing]; scalar_tac))
  have import_ : bind.import real rules s at_ index wanted nothing = ok ((linked symbol),{nothing with strong_dynamic_references := v},s) := by
    have reference : bald_resolve_types.Global.strong_ref wanted = ok (some .Forced) := rfl
    have ordinary : bald_resolve_types.tls_mismatch wanted.tls (decide (importType symbol = bald_elf_types.STT_TLS)) = ok false := by
      rw [decide_eq_false h.plain]
      simp [bald_resolve_types.tls_mismatch,wanted,lift]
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
def link (u : Lib Outer) (ps : alloc.vec.Vec (Option (Std.Usize × bald_dso_definitions.DsoSym))) : around.Around (σ := World) :=
  ⟨default,input u,.from [] (by simp),none,none,ps,none,none⟩

private theorem step_ {α : Type v} {m : Result α} {f : α → Result (around.Around (σ := World))} (h : ∃ y, m = ok y)
    (k : ∀ y, m = ok y → ∃ ps, f y = ok (link u ps)) : ∃ ps, Std.bind m f = ok (link u ps) := by
  obtain ⟨y,is⟩ := h
  obtain ⟨ps,ran⟩ := k y is
  exact ⟨ps,(then_ is _).trans ran⟩

private theorem made (h : Has u symbol) : ∃ ps, around.Around.new default (input u) names (.from [] (by simp)) = ok (link u ps) := by
  unfold around.Around.new
  refine step_ ⟨_,rfl⟩ fun it start => ?_
  cases equal (show ok _ = ok it from start)
  refine step_ ?_ fun v copied => ?_
  · obtain ⟨w,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice (input u).dsos 0).collect (by simp)
    exact ⟨w,run⟩
  have whole : v.val = [library u] := by
    obtain ⟨w,run,is⟩ := (core.iter.traits.iterator.Iterator.Yields.ofSlice (input u).dsos 0).collect (by simp)
    cases equal (run.symm.trans copied)
    simpa [input] using is
  refine step_ ⟨_,searched _ v whole _ (by simp [names])⟩ fun first new_ => ?_
  cases equal ((searched _ v whole _ (by simp [names])).symm.trans new_)
  have asks : ∀ n ∈ names.val, bald_dso_first_definition.FirstDefinitions.get (σ := World) (searchOf v) n = ok (some (0#usize,symbol)) := by
    intro n mem
    obtain rfl : n = x := by simpa [names] using mem
    exact finds h v whole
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
      around.Around.new.closure.Insts.CoreOpsFunctionFnTupleShared7Shared1SliceU8OptionPairUsizeShared2DsoSym (searchOf v)
      (ParLaws.gives_iter default names) (ParLaws.each_pure _ (fun _ => some (0#usize,symbol)) names.val asks)) (by simp)
    exact ⟨w,run⟩
  · refine step_ ⟨_,rfl⟩ fun p1 s1 => ?_
    cases equal (show ok _ = ok p1 from s1)
    refine step_ ⟨_,rfl⟩ fun p2 s2 => ?_
    cases equal (show ok _ = ok p2 from s2)
    refine step_ ?_ fun ps _ => ⟨ps,rfl⟩
    obtain ⟨w,run,_⟩ := ((core.iter.traits.iterator.Iterator.Yields.ofSlice names 0).map
      around.Around.new.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared1SliceU8OptionPairUsizeShared2DsoSym (searchOf v)
      (fun _ => some (0#usize,symbol)) (fun n mem => (Straight.pass (x := some (0#usize,symbol)) (asks n (by simpa using mem)) (fun o => ok (o,searchOf v))).trans rfl)).collect (by simp)
    exact ⟨w,run⟩

private theorem gave (h : Has u symbol) {ps} (made : around.Around.new default (input u) names (.from [] (by simp)) = ok (link u ps)) :
    real.provided (link u ps) 0#usize wanted = ok (some (linked symbol).def,link u ps) := by
  obtain ⟨_,has⟩ := new_exact made (found := fun _ => some (0#usize,symbol)) (fun v first whole new_ n mem => by
    have whole : v.val = [library u] := by rw [whole]; simp [input]
    cases equal ((searched _ v whole _ (by simp [names])).symm.trans new_)
    obtain rfl : n = x := by simpa [names] using mem
    exact finds h v whole) (fun no => by simp [input] at no)
  have here_ := has 0 x (by simp [names])
  show around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided (link u ps) 0#usize wanted = _
  unfold around.Around.Insts.Bald_resolve_bind_undefinedBindSurroundings.provided
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option (Std.Usize × bald_dso_definitions.DsoSym)))
      (alloc.vec.Vec.deref (link u ps).providers) 0#usize = ok (some (some (0#usize,symbol))) := by
    have : (link u ps).providers.val[0]? = some (some (0#usize,symbol)) := by
      cases at_ : (link u ps).providers.val[0]? with
      | none => rw [at_] at here_; cases here_
      | some o => rw [at_] at here_; exact congrArg some here_
    show ok _ = _
    simpa [alloc.vec.Vec.deref] using this
  refine (then_ read _).trans ?_
  refine (then_ (x := core.ops.control_flow.ControlFlow.Continue (some (0#usize,symbol))) rfl _).trans ?_
  dsimp only
  refine (then_ (x := core.ops.control_flow.ControlFlow.Continue (0#usize,symbol)) rfl _).trans ?_
  dsimp only
  refine (then_ (x := (false,link u ps)) ?_ _).trans ?_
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
  have kind : symbol.import_type = ok (importType symbol) := by
    unfold bald_dso_definitions.DsoSym.import_type importType
    split <;> simp [*]
  refine (then_ number _).trans ((then_ source _).trans ((then_ kind _).trans rfl))

/-- `bind_all` with one name: one round of its loop. -/
private theorem single {ps out} (one : bind.bind real rules (link u ps) 0#usize 0#u32 wanted nothing = ok ((linked symbol),out,link u ps)) :
    bind.bind_all real rules (link u ps) (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing =
      ok (.from [linked symbol] (by simp; scalar_tac),out,link u ps) := by
  let gs : Slice (Global (σ := World)) := .from [wanted] (by simp; scalar_tac)
  let ks : Slice Std.Usize := .from [0#usize] (by simp; scalar_tac)
  have number : bald_input_types.GlobalId.from_usize_unchecked 0#usize = ok 0#u32 := by
    have small : UScalar.cast .U32 (0#usize : Std.Usize) = 0#u32 := UScalar.eq_of_val_eq (by simp)
    simp [bald_input_types.GlobalId.from_usize_unchecked,lift,small,massert]
  have round : bind.bind_at real rules (link u ps) 0#usize 0#usize gs nothing = ok (.from [linked symbol] (by simp; scalar_tac),out,link u ps) := by
    obtain ⟨⟨g,f⟩,run,is,back⟩ := Straight.result (Slice.index_mut_usize_spec gs 0#usize (by simp [gs]))
    have is : g = wanted := by rw [is]; simp [gs]
    unfold bind.bind_at
    refine (then_ number _).trans ((then_ run _).trans ?_)
    simp only [uncurry]
    rw [is]
    refine (then_ one _).trans ?_
    simp only [uncurry]
    have : f (linked symbol) = .from [linked symbol] (by simp; scalar_tac) := by
      rw [back]
      exact Slice.ext _ _ (by simp [gs])
    rw [this]
  have len : (Slice.len ks).val = 1 := by simp [ks]
  obtain ⟨j,val,next⟩ := LoopRounds.number 0#usize (Slice.len ks) (by rw [len]; decide)
  have done_ := LoopRounds.noNumber j (Slice.len ks) (by rw [len,val]; decide)
  have read : Slice.index_usize ks 0#usize = ok 0#usize := by simp [Slice.index_usize,ks]
  have whole : bind.bind_all_loop real ⟨0#usize,Slice.len ks⟩ rules (link u ps) gs ks nothing.start_stop_defined nothing.strong_dynamic_references
      nothing.start_stop_renamed nothing.tls_candidates nothing.absolute_defined =
      ok (link u ps,.from [linked symbol] (by simp; scalar_tac),out.start_stop_defined,out.strong_dynamic_references,out.start_stop_renamed,out.tls_candidates,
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
  show bind.bind_all real rules (link u ps) gs ks nothing = _
  unfold bind.bind_all
  exact (then_ whole _).trans rfl

end Example
open Example
attribute [local instance] Example.kinds Example.calls

/-- The other translation of the library: its definitions are the whole library. -/
def across (v : bald_dynamic.SharedObject (σ := World)) : Lib Outer := v.defs

/-- The binder calls the translated search here. -/
def searches : SameSearch across where
  search s := s
  made {_ v _ _} new_ := ⟨others v,Slice.from_val _ _,new_⟩
  asked _ _ := rfl

/-- `bind_all` returns for a library that answers as the reference reads the sample file, and `f` gets the definition that the reference takes: the first symbol of that library. -/
theorem Example.library_holds {u : Lib Outer} (looks : _root_.bald_dynamic.Looks u _root_.bald_dynamic.sampleFile) :
    ∃ (a a' : around.Around (σ := World)) (gs' : Slice (Global (σ := World))) (out' : bald_resolve_shard_state.UndefinedClassification) (g' : Global (σ := World)) (d : Found) (source : Std.U32),
      around.Around.new default (input u) names (.from [] (by simp)) = ok a ∧
      bind.bind_all real rules a (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing = ok (gs',out',a') ∧
      gs'.val[0]? = some g' ∧ g'.def = .Dynamic source (importType (record d)) d.size false ∧ source.val = 1 ∧ Of u _root_.bald_dynamic.sampleFile d 0 := by
  have name_ : letters x.val = "f" := by rw [text]; decide +kernel
  obtain ⟨supplies,bare⟩ := _root_.bald_dynamic.sample_supplies name_
  have clean : 0#u8 ∉ x.val := by rw [text]; decide
  have single_ : doubled x.val = none := by rw [text]; decide
  have free : letters x.val ∉ ({} : Outlook).supplied := by simp
  -- What the search finds.
  let search : Search Outer := ⟨.from [u] (by simp; scalar_tac),none⟩
  have libs : search.dsos.val = [u] := Slice.from_val _ _
  have answers : ∃ o, u.definition x = ok o := by
    rcases looks x clean single_ with ⟨h,_⟩ | ⟨d,_,_,_,h,_⟩ <;> exact ⟨_,h⟩
  obtain ⟨out,run,_⟩ := search_returns search rfl x ⟨_,rfl⟩ (by rw [libs]; intro v mem; obtain rfl := List.mem_singleton.mp mem; exact answers)
  have supplied := search_supplied search rfl (files := [_root_.bald_dynamic.sampleFile]) (by rw [libs]; exact .cons looks .nil) clean single_ ⟨_,rfl⟩ free run
  have kinds : ∀ d : Found, Of u _root_.bald_dynamic.sampleFile d 0 → importType (record d) ≠ bald_elf_types.STT_TLS := by
    rintro d ⟨_,_,_,_,_,_,same_⟩
    have kind : _root_.bald_dynamic.sampleFile.symbols[0]!.kind = 1 := by decide +kernel
    unfold SystemLink.Stages.LibrarySymbol.is _root_.bald_dynamic.recorded at same_
    simp only [Bool.and_eq_true,beq_iff_eq,kind] at same_
    have : d.sym_type = 1#u8 := UScalar.eq_of_val_eq (by have := same_; simp_all)
    simp [importType,record,this,bald_elf_types.STT_GNU_IFUNC,bald_elf_types.STT_TLS]
  obtain ⟨d,found_,of_⟩ : ∃ d, out = some (0#usize,d) ∧ Of u _root_.bald_dynamic.sampleFile d 0 := by
    cases out with
    | none => rw [supplied _ (by simp)] at supplies; cases supplies
    | some y =>
      obtain ⟨at_,d⟩ := y
      obtain ⟨v,file,lib,there,_,what⟩ := supplied
      rw [libs] at lib
      match n : at_.val with
      | m+1 => rw [n] at lib; cases lib
      | 0 =>
        rw [n] at lib there
        obtain rfl := Option.some.inj lib
        obtain rfl := Option.some.inj there
        obtain rfl : at_ = 0#usize := UScalar.eq_of_val_eq n
        rcases what with mark | ⟨s,own,of_⟩
        · exact absurd mark.defined_ bare
        · obtain rfl := Option.some.inj (own.symm.trans supplies)
          exact ⟨d,rfl,of_⟩
  have has : Has u (record d) := ⟨by
    show asked search x = _
    unfold asked
    rw [run,found_]; exact Straight.pass rfl _,kinds d of_⟩
  -- The link.
  obtain ⟨ps,made_⟩ := made has
  obtain ⟨more,one⟩ := bound_ has (link u ps) 0#usize 0#u32 (gave has made_)
  have ran := single one
  obtain ⟨g',now⟩ : ∃ g', (Slice.from [linked (record d)] (by simp; scalar_tac) : Slice (Global (σ := World))).val[0]? = some g' := ⟨linked (record d),by simp⟩
  have named_ (n) (h : bald_resolve_types.Global.impl.name wanted = ok n) : n = x := (equal (show ok x = ok n from h)).symm
  have first : (Slice.from [wanted] (by simp; scalar_tac) : Slice (Global (σ := World))).val[0]? = some wanted := by simp
  have all := same_library _root_.bald_dynamic.cells searches (names := names) ⟨rfl,rfl,rfl⟩ rfl made_ rfl (by simp [input])
    (fun n mem => by obtain rfl : n = x := by simpa [names] using mem
                     exact clean) (fun size => by simp [names,input] at size) (files := [_root_.bald_dynamic.sampleFile])
    (by simp only [input,Slice.from_val]; exact .cons looks .nil) (fun _ _ => ⟨_,rfl⟩)
    (fun v mem n mem' => by
      obtain rfl : v = library u := by simpa [input] using mem
      obtain rfl : n = x := by simpa [names] using mem'
      exact answers)
    (undefined := .from [0#usize] (by simp; scalar_tac)) (by simp)
    (fun k i g n at_ here_ named => by
      have zero : k = 0 ∧ i = 0 := by
        rcases k with _ | k <;> simp at at_
        exact ⟨rfl,at_⟩
      obtain ⟨rfl,rfl⟩ := zero
      obtain rfl : g = wanted := by simpa using here_.symm
      rw [named_ n named]
      simp [names]) ran first now (by simp) (fun n named => by
        rw [named_ n named,show NameBytes.bytes x = [102] by simp [NameBytes.bytes,text]]
        decide) rfl {}
  obtain ⟨n,named,same_⟩ := all
  obtain rfl := named_ n named
  rcases same_ clean single_ free with ⟨no,_⟩ | ⟨k,v,file,d',source,lib,there,_,def_,place,what⟩
  · rw [no _ (by simp)] at supplies; cases supplies
  · match k with
    | k+1 => cases there
    | 0 =>
      obtain rfl := Option.some.inj there
      obtain rfl : v = library u := by simpa [input] using lib.symm
      rcases what with mark | ⟨s,own,of_⟩
      · exact absurd mark.defined_ bare
      · obtain rfl := Option.some.inj (own.symm.trans supplies)
        exact ⟨_,_,_,_,g',d',source,made_,ran,now,def_,place,of_⟩

/-- **The assumptions of `same_library` hold together, and so do those of `real_linked`.** The library is the one that `DsoByHand` writes down. -/
theorem Example.by_hand_holds : ∃ (a a' : around.Around (σ := World)) (gs' : Slice (Global (σ := World))) (out' : bald_resolve_shard_state.UndefinedClassification) (g' : Global (σ := World)) (d : Found) (source : Std.U32),
    let u := _root_.bald_dynamic.ByHand.library [(_root_.bald_dynamic.ByHand.f,_root_.bald_dynamic.ByHand.symbol)]
    around.Around.new default (input u) names (.from [] (by simp)) = ok a ∧
    bind.bind_all real rules a (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing = ok (gs',out',a') ∧
    gs'.val[0]? = some g' ∧ g'.def = .Dynamic source (importType (record d)) d.size false ∧ source.val = 1 ∧ Of u _root_.bald_dynamic.sampleFile d 0 :=
  Example.library_holds _root_.bald_dynamic.ByHand.looks

/-- The same with the library as Bald's parser reads it, if types of equal size aren't confused. -/
theorem Example.same_library_holds (wide : System.Platform.numBits = 64) (different : _root_.bald_dynamic.Different) (par storage) :
    ∃ (u : Lib Outer) (b fallback : Slice Std.U8) (a a' : around.Around (σ := World)) (gs' : Slice (Global (σ := World))) (out' : bald_resolve_shard_state.UndefinedClassification) (g' : Global (σ := World)) (d : Found) (source : Std.U32),
      LinkBytes.bytes b.val = _root_.bald_dynamic.sample ∧
      _root_.bald_dynamic.SharedObject.parse_with_policy (σ := Outer) par storage "t" fallback b false false = ok (.Ok u) ∧
      around.Around.new default (input u) names (.from [] (by simp)) = ok a ∧
      bind.bind_all real rules a (.from [wanted] (by simp; scalar_tac)) (.from [0#usize] (by simp; scalar_tac)) nothing = ok (gs',out',a') ∧
      gs'.val[0]? = some g' ∧ g'.def = .Dynamic source (importType (record d)) d.size false ∧ source.val = 1 ∧ Of u _root_.bald_dynamic.sampleFile d 0 := by
  obtain ⟨u,b,fallback,is,parsed,_,looks⟩ := _root_.bald_dynamic.sample_read wide different par storage
  obtain ⟨a,a',gs',out',g',d,source,rest⟩ := Example.library_holds looks
  exact ⟨u,b,fallback,a,a',gs',out',g',d,source,is,parsed,rest⟩

#print axioms Example.by_hand_holds
#print axioms Example.same_library_holds
end bald_resolve_bind_undefined
