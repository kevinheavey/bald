import CoffDirectiveOption
import LoopRounds
import Straight

/-! **Bald knows the options of a `.drectve` text by their names in any case, and finds all of a kind.** An object keeps
a table with the kind of each option, so that a search for some of them doesn't read names again. -/
open Aeneas Aeneas.Std Result bald_coff_directive_option
namespace DirectiveNames
set_option linter.unusedSimpArgs false

def text (l : List Std.U8) : String := String.ofList (l.map fun b => Char.ofNat b.val)

/-- The name by which the Lean linker knows an option. -/
def called : DirectiveOption → String
  | .Include => "include"
  | .Export => "export"
  | .AlternateName => "alternatename"
  | .DefaultLib => "defaultlib"
  | .NoDefaultLib => "nodefaultlib"
  | .FailIfMismatch => "failifmismatch"
  | .ManifestDependency => "manifestdependency"
  | .Section => "section"
  | .Merge => "merge"
  | .DisallowLib => "disallowlib"
  | .Entry => "entry"
  | .Subsystem => "subsystem"
  | .Stack => "stack"
  | .Release => "release"
  | .ExcludeSymbols => "exclude-symbols"
  | .AlignComm => "aligncomm"
  | .EditAndContinue => "editandcontinue"
  | .GuardSym => "guardsym"
  | .ThrowingNew => "throwingnew"
  | .InferAsanLibs => "inferasanlibs"
  | .Incremental => "incremental"
  | .Heap => "heap"
  | .Attr => "attr"
  | .Arm64xSameAddress => "arm64xsameaddress"

/-- The option that a name means. -/
def known (word : String) : Option DirectiveOption := DirectiveOption.ALL.val.find? fun k => decide (word.toLower = called k)

private theorem listed : DirectiveOption.ALL.val = [.Include,.Export,.AlternateName,.DefaultLib,.NoDefaultLib,.FailIfMismatch,.ManifestDependency,.Section,.Merge,.DisallowLib,
    .Entry,.Subsystem,.Stack,.Release,.ExcludeSymbols,.AlignComm,.EditAndContinue,.GuardSym,.ThrowingNew,.InferAsanLibs,.Incremental,.Heap,.Attr,.Arm64xSameAddress] := by
  unfold DirectiveOption.ALL; rfl

/-- Every option has its own name, and none is left out. -/
theorem known_exact (word : String) (k : DirectiveOption) : known word = some k ↔ word.toLower = called k := by
  constructor
  · intro h
    have := List.find?_some h
    simpa using this
  · intro h
    unfold known
    rw [h,listed]
    cases k <;> simp [called]

set_option maxRecDepth 100000 in
private theorem lower_char : ∀ n : Fin 256, (Char.ofNat n.val).toLower = Char.ofNat (if 65 ≤ n.val ∧ n.val ≤ 90 then n.val+32 else n.val) := by decide

private theorem lower_low (b : Std.U8) : core.str.lowerAscii b < 256 := by
  have : b.val < 256 := by scalar_tac
  unfold core.str.lowerAscii; split <;> omega

private theorem char_inj {a b : Nat} (ha : a < 256) (hb : b < 256) (h : Char.ofNat a = Char.ofNat b) : a = b := by
  have is : ∀ n, n < 256 → (Char.ofNat n).toNat = n := fun n lt => by
    have valid : Nat.isValidChar n := .inl (by omega)
    unfold Char.ofNat; rw [dite_eq_left valid]; rfl
  rw [← is a ha,h,is b hb]

private theorem text_lower (l : List Std.U8) : (text l).toLower = String.ofList ((l.map core.str.lowerAscii).map Char.ofNat) := by
  unfold text String.toLower
  apply String.toList_injective
  rw [String.toList_map,String.toList_ofList,String.toList_ofList,List.map_map,List.map_map]
  apply List.map_congr_left
  intro b _
  have : b.val < 256 := by scalar_tac
  exact lower_char ⟨b.val,this⟩

private theorem named (k : DirectiveOption) : ∃ s, DirectiveOption.name k = ok s ∧ String.ofList ((s.val.map core.str.lowerAscii).map Char.ofNat) = called k := by
  cases k <;> exact ⟨_,rfl,rfl⟩

private theorem is_exact (t : Slice Std.U8) (k : DirectiveOption) : DirectiveOption.is k t = ok (decide ((text t.val).toLower = called k)) := by
  obtain ⟨s,name_,spelled⟩ := named k
  unfold DirectiveOption.is core.slice.ascii.SliceU8.eq_ignore_ascii_case
  simp only [name_,bind_ok,bind_tc_ok]
  congr 1
  rw [decide_eq_decide,text_lower,← spelled]
  constructor
  · intro h; rw [h]
  · intro h
    have h := String.ofList_injective h
    have : ∀ (a b : List Nat), (∀ x ∈ a, x < 256) → (∀ x ∈ b, x < 256) → a.map Char.ofNat = b.map Char.ofNat → a = b := by
      intro a
      induction a with
      | nil => intro b _ _ e; cases b <;> simp_all
      | cons x a ih =>
        intro b la lb e
        cases b with
        | nil => simp at e
        | cons y b =>
          simp only [List.map_cons,List.cons.injEq] at e
          rw [char_inj (la x List.mem_cons_self) (lb y List.mem_cons_self) e.1,ih b (fun z m => la z (List.mem_cons_of_mem _ m)) (fun z m => lb z (List.mem_cons_of_mem _ m)) e.2]
    refine this _ _ ?_ ?_ h <;>
    · intro x mem
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
      exact lower_low b

/-- Bald takes a name for the option that the Lean linker takes it for. -/
theorem kind_exact (t : Slice Std.U8) : DirectiveOption.of t = ok (known (text t.val)) := by
  obtain ⟨j,run,_⟩ := (core.iter.traits.iterator.Iterator.Yields.ofArray 24#usize DirectiveOption.ALL.val).find
    DirectiveOption.of.closure.Insts.CoreOpsFunctionFnMutTupleShared2DirectiveOptionBool t (fun k => decide ((text t.val).toLower = called k)) (fun k _ => by
      simp only [DirectiveOption.of.closure.Insts.CoreOpsFunctionFnMutTupleShared2DirectiveOptionBool.call_mut,is_exact,bind_ok,bind_tc_ok])
  unfold DirectiveOption.of
  simp only [core.array.iter.IntoIter.into_iter,bind_ok,bind_tc_ok]
  have run' := run
  simp only [run',bind_ok,bind_tc_ok,uncurry_apply_pair]
  rfl

/-- The place of an option in the table, which is also its bit in a mask. -/
def place : DirectiveOption → Nat
  | .Include => 0 | .Export => 1 | .AlternateName => 2 | .DefaultLib => 3 | .NoDefaultLib => 4 | .FailIfMismatch => 5
  | .ManifestDependency => 6 | .Section => 7 | .Merge => 8 | .DisallowLib => 9 | .Entry => 10 | .Subsystem => 11
  | .Stack => 12 | .Release => 13 | .ExcludeSymbols => 14 | .AlignComm => 15 | .EditAndContinue => 16 | .GuardSym => 17
  | .ThrowingNew => 18 | .InferAsanLibs => 19 | .Incremental => 20 | .Heap => 21 | .Attr => 22 | .Arm64xSameAddress => 23

private theorem numbered (k : DirectiveOption) : (Aeneas.Std.Discriminant.read_discriminant k).val = place k ∧ DirectiveOption.ALL.val[place k]? = some k ∧ place k < 24 := by
  rw [listed]
  cases k <;> exact ⟨by simp [Discriminant.read_discriminant,DirectiveOption.read_discriminant,place],rfl,by decide⟩

private theorem places (k : DirectiveOption) : (∃ m, DirectiveOption.mask k = ok m ∧ m.val = 2^place k) ∧
    (IScalar.hcast .U8 (Aeneas.Std.Discriminant.read_discriminant k) : Std.U8).val = place k := by
  obtain ⟨num,_,low⟩ := numbered k
  have small : ∀ t : UScalarTy, 2^8 ≤ 2^t.numBits → (IScalar.hcast t (Aeneas.Std.Discriminant.read_discriminant k) : UScalar t).val = place k := by
    intro t big
    rw [IScalar.hcast_val_eq,num]
    have : (place k : Int) < 2^t.numBits := by
      have : (place k : Int) < 2^8 := by omega
      exact lt_of_lt_of_le this (by exact_mod_cast big)
    rw [Int.emod_eq_of_lt (by omega) this]; rfl
  have w := small .U32 (by decide)
  refine ⟨?_,small .U8 (by decide)⟩
  unfold DirectiveOption.mask
  have shift := Straight.shlBy (t := .U32) 1#u32 (IScalar.hcast .U32 (Aeneas.Std.Discriminant.read_discriminant k)) (by rw [w]; show place k < 32; omega)
  have wraps : Std.U32.wrapping_shl 1#u32 (IScalar.hcast .U32 (Aeneas.Std.Discriminant.read_discriminant k)) = ⟨(1#u32 : Std.U32).bv <<< (IScalar.hcast .U32 (Aeneas.Std.Discriminant.read_discriminant k) : Std.U32).val⟩ :=
    (UScalar.eq_equiv_bv_eq _ _).mpr (congrArg (1#u32 : Std.U32).bv.shiftLeft (Nat.mod_eq_of_lt (by rw [w]; show place k < 32; omega)))
  refine ⟨⟨(1#u32 : Std.U32).bv <<< (IScalar.hcast .U32 (Aeneas.Std.Discriminant.read_discriminant k) : Std.U32).val⟩,by simp only [lift,bind_ok,bind_tc_ok,shift,wraps],?_⟩
  rw [w]
  show (1#32 <<< place k).toNat = _
  rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  have : 2^place k < 2^32 := Nat.pow_lt_pow_right (by decide) (by omega)
  simpa using Nat.mod_eq_of_lt this

/-- Bald's byte for a name. -/
private def coded (o : Option DirectiveOption) : Nat := (o.map place).getD 255

private theorem kind_byte (o : Option DirectiveOption) : (∃ m : Std.U32, (match o with | none => ok 0#u32 | some k => DirectiveOption.mask k) = ok m ∧ ∀ b, m.val.testBit b = true ↔ ∃ k, o = some k ∧ place k = b) := by
  cases o with
  | none => exact ⟨0#u32,rfl,by simp⟩
  | some k =>
    obtain ⟨m,run,mv⟩ := (places k).1
    refine ⟨m,run,fun b => ?_⟩
    rw [mv,Nat.testBit_two_pow]; simp

/-- What Bald remembers of the last name. -/
private def Fresh (memo : Option (Slice Std.U8 × Option DirectiveOption)) : Prop := ∀ p, memo = some p → p.2 = known (text p.1.val)

/-- A counted slice. -/
private theorem counted (s : Slice Std.U8) : ∀ (l : List Std.U8) (i : Nat) (c : Std.Usize), s.val.drop i = l → c.val + l.length ≤ Std.Usize.max →
    ∃ zs, (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8)).Yields ⟨⟨s,i⟩,c⟩ zs ∧ zs.map (fun z => (z.2,z.1.val)) = l.zipIdx c.val := by
  intro l
  induction l with
  | nil =>
    intro i c rest _
    refine ⟨[],.nil (t := ⟨⟨s,i⟩,c⟩) ?_,rfl⟩
    simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,LoopRounds.noItem s i rest,bind_ok,bind_tc_ok,uncurry_apply_pair]
  | cons x l ih =>
    intro i c rest room
    simp only [List.length_cons] at room
    obtain ⟨item,rest',_⟩ := LoopRounds.item s i x l rest
    obtain ⟨c',up,cv⟩ := Straight.result (Std.Usize.add_spec (x := c) (y := 1#usize) (by simp only [UScalar.ofNatCore_val_eq]; omega))
    simp only [UScalar.ofNatCore_val_eq] at cv
    obtain ⟨zs,yields,same⟩ := ih (i+1) c' rest' (by omega)
    refine ⟨(c,x)::zs,.cons (t := ⟨⟨s,i+1⟩,c'⟩) ?_ yields,?_⟩
    · simp only [core.iter.adapters.enumerate.IteratorEnumerate.next,item,up,bind_ok,bind_tc_ok,uncurry_apply_pair]
    · rw [List.map_cons,same,List.zipIdx_cons,cv]

/-- Whether a mask asks for an option. -/
def asked (options : Std.U32) (k : DirectiveOption) : Bool := options.val.testBit (place k)

/-- What a search makes of one byte of the table. -/
private def picked (options : Std.U32) (z : Std.Usize × Std.U8) : Option (Std.Usize × DirectiveOption) := ((DirectiveOption.ALL.val[z.2.val]?).filter (asked options)).map (z.1,·)

private theorem picked_exact (options : Std.U32) (z : Std.Usize × Std.U8) :
    DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption.call_mut options z = ok (picked options z,options) := by
  obtain ⟨i,c⟩ := z
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice DirectiveOption) (Array.to_slice DirectiveOption.ALL) (core.convert.num.FromUsizeU8.from c) = ok (DirectiveOption.ALL.val[c.val]?) := by
    simp [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get]
  unfold DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption.call_mut picked
  simp only [lift,got,bind_ok,bind_tc_ok,uncurry_apply_pair]
  cases DirectiveOption.ALL.val[c.val]? with
  | none => simp [core.option.Try.branch,core.option.FromResidual.from_residual]
  | some k =>
    obtain ⟨m,run,mv⟩ := (places k).1
    have flag : ((options &&& m) != 0#u32) = asked options k := by
      have v : (options &&& m).val = (options.val.testBit (place k)).toNat*2^place k := by rw [UScalar.val_and,mv,Nat.and_two_pow]
      have : (options &&& m = 0#u32) ↔ (options &&& m).val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
      unfold asked
      rw [Bool.eq_iff_iff]
      simp only [bne_iff_ne,ne_eq,this,v]
      cases options.val.testBit (place k) <;> simp
    simp only [core.option.Try.branch,run,flag,bind_ok,bind_tc_ok]
    cases h : asked options k <;> simp [core.bool.Bool.then_some,h]

private theorem codes_known : ∀ (o : Option DirectiveOption), DirectiveOption.ALL.val[coded o]? = o := by
  intro o
  cases o with
  | none => rw [listed]; rfl
  | some k => exact (numbered k).2.1

section
variable {I T : Type} (inst : core.iter.traits.collect.IntoIterator T (Slice Std.U8) I)

private theorem kinder_exact (memo : DirectiveOption.kinds_of.closure T I) (fresh : Fresh memo) (t : Slice Std.U8) :
    ∃ memo', DirectiveOption.kinds_of.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8OptionDirectiveOption.call_mut inst memo t = ok (known (text t.val),memo') ∧ Fresh memo' := by
  have new : ∃ memo', (do let kind ← DirectiveOption.of t; ok (kind,some (t,kind))) = ok (known (text t.val),memo') ∧ Fresh memo' :=
    ⟨some (t,known (text t.val)),by simp only [kind_exact,bind_ok,bind_tc_ok],fun p h => by cases h; rfl⟩
  unfold DirectiveOption.kinds_of.closure.Insts.CoreOpsFunctionFnMutTupleShared0SliceU8OptionDirectiveOption.call_mut
  cases memo with
  | none => simp only [core.option.Option.filter,bind_ok,bind_tc_ok]; exact new
  | some p =>
    obtain ⟨s,k⟩ := p
    have same : (s.val.map UScalar.val == t.val.map UScalar.val) = decide (s = t) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq,decide_eq_true_eq]
      exact ⟨fun h => (Slice.eq_iff s t).mpr (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => by rw [h]⟩
    simp only [core.option.Option.filter,DirectiveOption.kinds_of.closure.closure.Insts.CoreOpsFunctionFnOnceTupleShared5PairShared2SliceU8OptionDirectiveOptionBool.call_once,
      uncurry_apply_pair,core.slice.cmp.PartialEqSlice.eq_u8,same,bind_ok,bind_tc_ok]
    by_cases e : s = t
    · subst e
      simp only [decide_true,ite_true,uncurry_apply_pair,bind_ok,bind_tc_ok]
      exact ⟨_,by rw [show k = known (text s.val) from fresh (s,k) rfl],fresh⟩
    · simp only [e,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      exact new

private theorem table_rounds {j : I} {ns : List (Slice Std.U8)} (yields : inst.iteratorInst.Yields j ns) : ∀ (memo : DirectiveOption.kinds_of.closure T I) (mask : Std.U32) (kinds : alloc.vec.Vec Std.U8), Fresh memo →
    kinds.val.length + ns.length ≤ Std.Usize.max →
    ∃ (m : Std.U32) (ks : alloc.vec.Vec Std.U8), DirectiveKinds.of_loop inst ⟨j,memo⟩ mask kinds = ok (m,ks) ∧
      ks.val.map (·.val) = kinds.val.map (·.val) ++ ns.map (fun n => coded (known (text n.val))) ∧
      ∀ b, m.val.testBit b = true ↔ mask.val.testBit b = true ∨ ∃ n ∈ ns, ∃ k, known (text n.val) = some k ∧ place k = b := by
  induction yields with
  | @nil s t stop =>
    intro memo mask kinds _ _
    refine ⟨mask,kinds,?_,by simp,by simp⟩
    unfold DirectiveKinds.of_loop
    refine LoopRounds.last ?_
    simp only [DirectiveKinds.of_loop.body,core.iter.adapters.map.Map.next,stop,bind_ok,bind_tc_ok,uncurry_apply_pair]
  | @cons s t x xs next _ ih =>
    intro memo mask kinds fresh room
    obtain ⟨memo',call,fresh'⟩ := kinder_exact inst memo fresh x
    obtain ⟨m1,masked,bits⟩ := kind_byte (known (text x.val))
    obtain ⟨c,byte,cv⟩ : ∃ c : Std.U8, (match known (text x.val) with
        | none => ok NO_OPTION
        | some k => ok (IScalar.hcast .U8 (Aeneas.Std.Discriminant.read_discriminant k))) = ok c ∧ c.val = coded (known (text x.val)) := by
      cases known (text x.val) with
      | none => exact ⟨_,rfl,by unfold NO_OPTION; rfl⟩
      | some k => exact ⟨_,rfl,(places k).2⟩
    simp only [List.length_cons] at room
    obtain ⟨w,push,wv⟩ := Straight.result (alloc.vec.Vec.push_spec kinds c (by omega))
    obtain ⟨m,ks,run,kv,mv⟩ := ih memo' (mask ||| m1) w fresh' (by rw [wv,List.length_append,List.length_singleton]; omega)
    refine ⟨m,ks,?_,?_,?_⟩
    · rw [← run]
      unfold DirectiveKinds.of_loop
      refine LoopRounds.more ?_
      simp only [DirectiveKinds.of_loop.body,core.iter.adapters.map.Map.next,next,bind_ok,bind_tc_ok,uncurry_apply_pair]
      simp only [call,bind_ok,bind_tc_ok,uncurry_apply_pair,core.option.Option.map_or,P.Insts.CoreOpsFunctionFnOnceTupleDirectiveOptionU32.call_once,
        DirectiveKinds.of.closure.Insts.CoreOpsFunctionFnOnceTupleDirectiveOptionU8.call_once]
      revert masked byte
      cases known (text x.val) <;> intro masked byte <;>
      · simp only [masked,byte,push,lift,bind_ok,bind_tc_ok]
    · rw [kv,wv]; simp [cv]
    · intro b
      rw [mv,UScalar.val_or,Nat.testBit_or,Bool.or_eq_true,bits]
      simp only [List.mem_cons,exists_eq_or_imp,or_assoc]

/-- **A search in Bald's table gives the place and kind of each option whose name means one that was asked for, in order.** -/
theorem lookup_exact {names : T} {j : I} {ns : List (Slice Std.U8)} (starts : inst.into_iter names = ok j) (yields : inst.iteratorInst.Yields j ns)
    (hint : ∃ h, inst.iteratorInst.size_hint j = ok h) (room : ns.length ≤ Std.Usize.max) :
    ∃ table, DirectiveKinds.of inst names = ok table ∧ ∀ options, ∃ it xs, DirectiveKinds.positions table options = ok it ∧
      (core.iter.traits.iterator.IteratorFilterMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8))
        DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption).Yields it xs ∧
      xs.map (fun x => (x.1.val,x.2)) = ns.zipIdx.filterMap fun n => ((known (text n.1.val)).filter (asked options)).map (n.2,·) := by
  obtain ⟨⟨lo,hi⟩,sized⟩ := hint
  have none_ : (alloc.vec.Vec.with_capacity Std.U8 lo).val = [] := rfl
  obtain ⟨m,ks,run,kv,bits⟩ := table_rounds inst yields none 0#u32 (alloc.vec.Vec.with_capacity Std.U8 lo) (by intro p h; cases h) (by rw [none_]; simpa using room)
  rw [none_,List.map_nil,List.nil_append] at kv
  have made : DirectiveKinds.of inst names = ok ⟨m,ks.slice⟩ := by
    unfold DirectiveKinds.of DirectiveOption.kinds_of
    simp only [starts,core.iter.traits.iterator.Iterator.map.default,core.iter.adapters.map.Map.size_hint,sized,bind_ok,bind_tc_ok,uncurry_apply_pair,run,alloc.vec.Vec.into_boxed_slice]
  refine ⟨_,made,fun options => ?_⟩
  have listing : ∀ (cs : List Std.U8) (ns : List (Slice Std.U8)) (o : Nat), cs.map (·.val) = ns.map (fun n => coded (known (text n.val))) →
      (cs.zipIdx o).filterMap (fun z => ((DirectiveOption.ALL.val[z.1.val]?).filter (asked options)).map (z.2,·)) =
        (ns.zipIdx o).filterMap fun n => ((known (text n.1.val)).filter (asked options)).map (n.2,·) := by
    intro cs
    induction cs with
    | nil => intro ns o h; cases ns with
      | nil => rfl
      | cons n ns => simp at h
    | cons c cs ih =>
      intro ns o h
      cases ns with
      | nil => simp at h
      | cons n ns =>
        simp only [List.map_cons,List.cons.injEq] at h
        have one : DirectiveOption.ALL.val[c.val]? = known (text n.val) := by rw [h.1]; exact codes_known _
        rw [List.zipIdx_cons,List.zipIdx_cons,List.filterMap_cons,List.filterMap_cons,ih ns (o+1) h.2]
        simp only [one]
  have search_ : ∀ s : Slice Std.U8, ∃ it xs, (do
        let i1 ← core.slice.Slice.iter s
        let e ← core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Std.U8) i1
        core.iter.traits.iterator.Iterator.filter_map.default (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8))
          DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption e options) = ok it ∧
      (core.iter.traits.iterator.IteratorFilterMap (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Std.U8))
        DirectiveKinds.positions.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1U8OptionPairUsizeDirectiveOption).Yields it xs ∧
      xs.map (fun x => (x.1.val,x.2)) = (s.val.zipIdx 0).filterMap fun z => ((DirectiveOption.ALL.val[z.1.val]?).filter (asked options)).map (z.2,·) := by
    intro s
    obtain ⟨zs,yields,same⟩ := counted s s.val 0 0#usize rfl (by simp)
    refine ⟨_,_,by simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.enumerate.trait_default,core.iter.traits.iterator.Iterator.enumerate.default,core.iter.traits.iterator.Iterator.filter_map.default,bind_ok,bind_tc_ok],yields.filterMap _ options (picked options) (fun z _ => picked_exact options z),?_⟩
    rw [show (0 : Nat) = (0#usize : Std.Usize).val from rfl,← same,List.filterMap_map,List.map_filterMap]
    apply List.filterMap_congr
    intro z _
    simp only [picked,Function.comp,Option.map_map]
    rfl
  have empty : (Array.to_slice (Std.Array.empty Std.U8)).val = [] := by simp [Std.Array.empty]
  by_cases none_ : m &&& options = 0#u32
  · obtain ⟨it,xs,run,yields,same⟩ := search_ (Array.to_slice (Std.Array.empty Std.U8))
    refine ⟨it,xs,?_,yields,?_⟩
    · rw [← run]
      unfold DirectiveKinds.positions
      simp only [lift,none_,bne_self_eq_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
    · rw [same,empty]
      symm
      show _ = []
      rw [List.filterMap_eq_nil_iff]
      intro n mem
      cases is : known (text n.1.val) with
      | none => rfl
      | some k =>
        have inside : n.1 ∈ ns := List.fst_mem_of_mem_zipIdx mem
        have on := (bits (place k)).mpr (.inr ⟨n.1,inside,k,is,rfl⟩)
        have off : (m.val &&& options.val) = 0 := by rw [← UScalar.val_and,none_]; rfl
        have : asked options k = false := by
          cases h : asked options k with
          | false => rfl
          | true =>
            have both : (m.val &&& options.val).testBit (place k) = true := by rw [Nat.testBit_and,on]; exact h
            rw [off] at both; simp at both
        simp [Option.filter,this]
  · obtain ⟨it,xs,run,yields,same⟩ := search_ ks.slice
    refine ⟨it,xs,?_,yields,?_⟩
    · rw [← run]
      unfold DirectiveKinds.positions
      have : (m &&& options != 0#u32) = true := by simpa using none_
      simp only [lift,this,ite_true,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFullSlice.index,bind_ok,bind_tc_ok]
    · rw [same]
      exact listing _ _ 0 kv
end

#print axioms known_exact
#print axioms kind_exact
#print axioms lookup_exact

end DirectiveNames
