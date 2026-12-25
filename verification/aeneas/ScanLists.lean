import DenseRepeats
/-! The lists that the scan of a file returns. -/
open Aeneas Aeneas.Std Result ControlFlow bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
namespace ScanRepeats
open FirstUses KeepFirst
open bald_got_key (GotEntry GotTarget)
deriving instance DecidableEq for bald_layout_types.ImportKind
deriving instance DecidableEq for bald_input_types.InputSymbolId

private theorem same_id (a b : Std.U32) : decide (a = b) = decide (a.val = b.val) := by
  rw [decide_eq_decide]; exact UScalar.eq_equiv a b

theorem target_eq (a b : GotTarget) : bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget.eq,Discriminant.read_discriminant,bald_got_key.GotTarget.read_discriminant,
    bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
    bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
  split <;> simp_all

theorem site_eq (a b : bald_input_types.SectionRelocationId) :
    bald_input_types.SectionRelocationId.Insts.CoreCmpPartialEqSectionRelocationId.eq a b = ok (decide (a = b)) := by
  cases a; cases b
  simp [bald_input_types.SectionRelocationId.Insts.CoreCmpPartialEqSectionRelocationId.eq,bald_input_types.SectionId.Insts.CoreCmpPartialEqSectionId.eq,
    bald_input_types.RelocationId.Insts.CoreCmpPartialEqRelocationId.eq]
  split <;> simp_all

private theorem two_eq (a c : bald_input_types.FileId) (b d : bald_input_types.SectionRelocationId) :
    (do
      let e ← bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq a c
      if e then bald_input_types.SectionRelocationId.Insts.CoreCmpPartialEqSectionRelocationId.eq b d else ok false) = ok (decide (a = c ∧ b = d)) := by
  simp only [bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,site_eq,bind_ok]
  by_cases h : a = c <;> simp [h]

theorem entry_eq (a b : GotEntry) : bald_got_key.GotEntry.Insts.CoreCmpPartialEqGotEntry.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> unfold bald_got_key.GotEntry.Insts.CoreCmpPartialEqGotEntry.eq <;>
    simp only [Discriminant.read_discriminant,bald_got_key.GotEntry.read_discriminant] <;> first
      | rfl
      | exact (target_eq _ _).trans (by simp)
      | exact (two_eq _ _ _ _).trans (by simp)
      | simp

private theorem wide {a b : Std.U32} (h : (UScalar.cast .Usize a : Std.Usize) = UScalar.cast .Usize b) : a = b := by
  have fits (x : Std.U32) : x.val < 2^UScalarTy.Usize.numBits := by have := x.hBounds; have : x.val < 2^32 := this; scalar_tac
  have := congrArg UScalar.val h
  rw [UScalar.cast_val_eq,UScalar.cast_val_eq,Nat.mod_eq_of_lt (fits a),Nat.mod_eq_of_lt (fits b)] at this
  exact UScalar.eq_of_val_eq this

/-- The local symbols of one file have their index as number. -/
theorem locals (file : bald_input_types.FileId) : ∃ number,
    Numbers got_demands.dense_addresses.closure.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize file number := by
  refine ⟨fun | .Addr (.Local owner symbol) => if owner = file then some (UScalar.cast .Usize symbol) else none | _ => none,?_,?_⟩
  · intro e
    rcases e with (_|⟨owner,symbol⟩)|_|_|_|_|_|_|_|_|_|_|_ <;> try rfl
    simp only [got_demands.dense_addresses.closure.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize.call,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
      bald_input_types.SymbolId.index,core.bool.Bool.then_some,bind_ok]
    by_cases h : owner = file <;> simp [h]
  · intro a b s x y
    rcases a with (_|⟨o,k⟩)|_|_|_|_|_|_|_|_|_|_|_ <;> simp at x
    rcases b with (_|⟨p,l⟩)|_|_|_|_|_|_|_|_|_|_|_ <;> simp at y
    obtain ⟨rfl,rfl⟩ := x
    obtain ⟨rfl,y⟩ := y
    rw [wide y]

/-- The addresses of globals. -/
theorem globals : ∃ number, Numbers got_demands.dense_addresses.closure_2.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize () number := by
  refine ⟨fun | .Addr (.Global g) => some (UScalar.cast .Usize g) | _ => none,?_,?_⟩
  · intro e
    rcases e with (_|_)|_|_|_|_|_|_|_|_|_|_|_ <;> first | rfl | simp [got_demands.dense_addresses.closure_2.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize.call,bald_input_types.GlobalId.index]
  · intro a b s x y
    rcases a with (_|_)|_|_|_|_|_|_|_|_|_|_|_ <;> simp at x
    rcases b with (_|_)|_|_|_|_|_|_|_|_|_|_|_ <;> simp at y
    subst x; rw [wide y]

/-- The distances of globals from the thread pointer. -/
theorem threads : ∃ number, Numbers got_demands.dense_addresses.closure_1.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize () number := by
  refine ⟨fun | .TpOff (.Global g) => some (UScalar.cast .Usize g) | _ => none,?_,?_⟩
  · intro e
    rcases e with _|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> first | rfl | simp [got_demands.dense_addresses.closure_1.Insts.CoreOpsFunctionFnTupleGotEntryOptionUsize.call,bald_input_types.GlobalId.index]
  · intro a b s x y
    rcases a with _|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp at x
    rcases b with _|_|(_|_)|_|_|_|_|_|_|_|_|_ <;> simp at y
    subst x; rw [wide y]

private theorem small (v : alloc.vec.Vec GotEntry) : ∃ w, alloc.vec.Vec.retain
    got_demands.dense_addresses.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2GotEntryBool v ⟨[]⟩ = ok w ∧ Same w.val v.val := by
  have memory : Remembers got_demands.dense_addresses.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2GotEntryBool (fun _ => True) Set :=
    ⟨(remembers bald_got_key.GotEntry.Insts.CoreMarkerCopy bald_got_key.GotEntry.Insts.CoreCmpEq bald_got_key.GotEntry.Insts.CoreHashHash entry_eq).call⟩
  obtain ⟨w,run,is⟩ := vector memory v ⟨[]⟩ (fun _ _ => trivial) rfl
  exact ⟨w,run,is ▸ same_firsts _⟩

private theorem tail (v w : alloc.vec.Vec GotEntry) (c : Bool) (h : Same w.val v.val) : ∃ b u, (if c then ok (c,w)
    else
      let i := alloc.vec.Vec.len w
      if i <= 8#usize then do
        let seen ← std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default bald_got_key.GotEntry rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault
        let items2 ← alloc.vec.Vec.retain got_demands.dense_addresses.closure_3.Insts.CoreOpsFunctionFnMutTupleShared2GotEntryBool w seen
        ok (true, items2)
      else ok (c, w)) = ok (b,u) ∧ Same u.val v.val := by
  cases c with
  | true => exact ⟨true,w,rfl,h⟩
  | false =>
    by_cases few : alloc.vec.Vec.len w ≤ 8#usize
    · obtain ⟨u,run,same⟩ := small w
      exact ⟨true,u,by simp only [Bool.false_eq_true,ite_false,few,ite_true,std.collections.hash.set.HashSetTSGlobal.Insts.CoreDefaultDefault.default,
        bind_ok,run],same.trans h⟩
    · exact ⟨false,w,by simp only [Bool.false_eq_true,ite_false,few],h⟩

/-- The slots of a file, by whichever pass its first one selects. -/
theorem dense_same (v : alloc.vec.Vec GotEntry) (few : 2*v.val.length ≤ Std.Usize.max) :
    ∃ b w, got_demands.dense_addresses v = ok (b,w) ∧ Same w.val v.val := by
  obtain ⟨_,plain⟩ := globals
  obtain ⟨_,far⟩ := threads
  obtain ⟨c1,w1,run1,same1⟩ := classified_same plain v few
  obtain ⟨c2,w2,run2,same2⟩ := classified_same far v few
  unfold got_demands.dense_addresses
  have head : core.slice.Slice.first (alloc.vec.Vec.deref v) = ok v.val.head? := by simp [core.slice.Slice.first,alloc.vec.Vec.deref]
  simp only [head,core.option.Option.copied,bind_ok]
  rcases v.val.head? with _|(_|⟨file,_⟩)|_|(_|_)|_|_|_|_|_|_|_|_|_
  case some.Addr.Local =>
    obtain ⟨_,near⟩ := locals file
    obtain ⟨c3,w3,run3,same3⟩ := classified_same near v few
    simp only [run3,bind_ok,uncurry]
    exact tail v w3 c3 same3
  case some.TpOff.Global =>
    simp only [run2,bind_ok,uncurry,ite_true]
    exact tail v w2 c2 same2
  all_goals
    simp only [run1,bind_ok,uncurry,Bool.false_eq_true,ite_false]
    exact tail v w1 c1 same1

private theorem id_eq (a b : bald_input_types.GlobalId) : bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq a b = ok (decide (a = b)) := by
  simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]

private theorem kind_eq (a b : bald_layout_types.ImportKind) : bald_layout_types.ImportKind.Insts.CoreCmpPartialEqImportKind.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [bald_layout_types.ImportKind.Insts.CoreCmpPartialEqImportKind.eq,Discriminant.read_discriminant,
    bald_layout_types.ImportKind.read_discriminant]

private theorem symbol_eq (a b : bald_input_types.InputSymbolId) :
    bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq a b = ok (decide (a = b)) := by
  cases a; cases b
  simp [bald_input_types.InputSymbolId.Insts.CoreCmpPartialEqInputSymbolId.eq,bald_input_types.FileId.Insts.CoreCmpPartialEqFileId.eq,
    bald_input_types.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq]
  split <;> simp_all

private theorem pair_eq {A B : Type} [DecidableEq A] [DecidableEq B] (x : core.cmp.PartialEq A A) (y : core.cmp.PartialEq B B)
    (h : ∀ a b, x.eq a b = ok (decide (a = b))) (k : ∀ a b, y.eq a b = ok (decide (a = b))) (a b : A × B) :
    core.tuple.PartialEqPair.eq x y a b = ok (decide (a = b)) := by
  obtain ⟨a,c⟩ := a
  obtain ⟨b,d⟩ := b
  simp only [core.tuple.PartialEqPair.eq,h,k]
  by_cases p : a = b <;> simp [p]

/-- A list that may be there. -/
def Alike {T : Type} [DecidableEq T] (a b : Option (alloc.vec.Vec T)) : Prop := match a, b with
  | none, none => True
  | some a, some b => Same a.val b.val
  | _, _ => False

/-- The scan returns each list with the same members in the same order of first use, and everything else as it is. -/
structure Deduped (r s : ScanResult) : Prop where
  got : Same s.got.val r.got.val
  imports : Same s.imports.val r.imports.val
  ifuncs : Same s.ifunc_targets.val r.ifunc_targets.val
  canonical : Alike s.canonical_ifuncs r.canonical_ifuncs
  relaxed : Same s.relaxed_imports.val r.relaxed_imports.val
  relaxedGot : Alike s.gnu_relaxed_got r.gnu_relaxed_got
  hidden : Alike s.gnu_hidden_calls r.gnu_hidden_calls
  sites : s.absolute_sites = r.absolute_sites
  consumed : s.consumed_deferred = r.consumed_deferred
  flags : (s.relaxable_got,s.narrow_got,s.has_auth_data,s.has_pc_relative_imports,s.notoc_plt,s.toc_base) =
    (r.relaxable_got,r.narrow_got,r.has_auth_data,r.has_pc_relative_imports,r.notoc_plt,r.toc_base)
  settled : s.deferred_global_addresses = false

private theorem slices_ne (a b : Slice GotTarget) :
    ∃ x, core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget) a b = ok x := by
  obtain ⟨x,run,_⟩ := Straight.result (core.slice.cmp.PartialEqSlice.eq_homo_spec bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget a b
    fun x y => by simp [core.cmp.PartialEq.ne.default,target_eq])
  exact ⟨!x,by
    simp only [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEq.ne.default,run]
    cases x <;> simp⟩

theorem deduped_same (r : ScanResult) (few : 2*r.got.val.length ≤ Std.Usize.max) : ∃ s, ScanResult.deduped r = ok s ∧ Deduped r s := by
  obtain ⟨g,runG,sameG⟩ : ∃ g, (if alloc.vec.Vec.len r.got > 8#usize then do
        let (b, v1) ← got_demands.dense_addresses r.got
        if b then ok v1 else dedup bald_got_key.GotEntry.Insts.CoreMarkerCopy bald_got_key.GotEntry.Insts.CoreCmpEq bald_got_key.GotEntry.Insts.CoreHashHash v1
      else ok r.got) = ok g ∧ Same g.val r.got.val := by
    by_cases long : alloc.vec.Vec.len r.got > 8#usize
    · obtain ⟨b,w,run,same⟩ := dense_same r.got few
      cases b with
      | true => exact ⟨w,by simp only [long,ite_true,run,bind_ok,uncurry],same⟩
      | false =>
        obtain ⟨u,run',same',_⟩ := dedup_same bald_got_key.GotEntry.Insts.CoreMarkerCopy bald_got_key.GotEntry.Insts.CoreCmpEq
          bald_got_key.GotEntry.Insts.CoreHashHash entry_eq w
        exact ⟨u,by simp only [long,ite_true,run,bind_ok,uncurry,Bool.false_eq_true,ite_false,run'],same'.trans same⟩
    · exact ⟨r.got,by simp only [long,ite_false],Same.refl _⟩
  obtain ⟨i,runI,sameI,_⟩ := dedup_same (BuiltinCopy (bald_input_types.GlobalId × bald_layout_types.ImportKind))
    (Pair.Insts.CoreCmpEq bald_input_types.GlobalId.Insts.CoreCmpEq bald_layout_types.ImportKind.Insts.CoreCmpEq)
    (Pair.Insts.CoreHashHash bald_input_types.GlobalId.Insts.CoreHashHash bald_layout_types.ImportKind.Insts.CoreHashHash)
    (pair_eq _ _ id_eq kind_eq) r.imports
  have targets := dedup_same bald_got_key.GotTarget.Insts.CoreMarkerCopy bald_got_key.GotTarget.Insts.CoreCmpEq bald_got_key.GotTarget.Insts.CoreHashHash target_eq
  have ids := dedup_same bald_input_types.GlobalId.Insts.CoreMarkerCopy bald_input_types.GlobalId.Insts.CoreCmpEq bald_input_types.GlobalId.Insts.CoreHashHash id_eq
  obtain ⟨t,runT,sameT,_⟩ := targets r.ifunc_targets
  obtain ⟨x,runX,sameX,_⟩ := ids r.relaxed_imports
  have calls := dedup_same (BuiltinCopy (bald_input_types.GlobalId × bald_input_types.InputSymbolId))
    (Pair.Insts.CoreCmpEq bald_input_types.GlobalId.Insts.CoreCmpEq bald_input_types.InputSymbolId.Insts.CoreCmpEq)
    (Pair.Insts.CoreHashHash bald_input_types.GlobalId.Insts.CoreHashHash bald_input_types.InputSymbolId.Insts.CoreHashHash) (pair_eq _ _ id_eq symbol_eq)
  have canon (v : alloc.vec.Vec GotTarget) : ∃ w, (if alloc.vec.Vec.len v > 8#usize then do
        let s ← alloc.vec.Vec.as_slice alloc.alloc.Global v
        let s1 ← alloc.vec.Vec.as_slice alloc.alloc.Global t
        let b ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice bald_got_key.GotTarget.Insts.CoreCmpPartialEqGotTarget) s s1
        if b then dedup bald_got_key.GotTarget.Insts.CoreMarkerCopy bald_got_key.GotTarget.Insts.CoreCmpEq bald_got_key.GotTarget.Insts.CoreHashHash v
        else ok v
      else ok v) = ok w ∧ Same w.val v.val := by
    by_cases long : alloc.vec.Vec.len v > 8#usize
    · obtain ⟨b,ne⟩ := slices_ne v.deref t.deref
      cases b with
      | true =>
        obtain ⟨w,run,same,_⟩ := targets v
        exact ⟨w,by simp only [long,ite_true,alloc.vec.Vec.as_slice,bind_ok,ne,run],same⟩
      | false => exact ⟨v,by simp only [long,ite_true,alloc.vec.Vec.as_slice,bind_ok,ne,Bool.false_eq_true,ite_false],Same.refl _⟩
    · exact ⟨v,by simp only [long,ite_false],Same.refl _⟩
  obtain ⟨hidden,got,relaxedGot,deferred,relaxable,narrow,ifuncs,canonical,imports,sites,auth,far,models,notoc,toc,relaxed,consumed⟩ := r
  simp only at runG sameG runI sameI runT sameT runX sameX
  unfold ScanResult.deduped
  cases canonical with
  | none =>
    cases relaxedGot with
    | none =>
      cases hidden with
      | none =>
        simp only [runG,runI,runT,runX,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,trivial,sameX,trivial,trivial,rfl,rfl,rfl,rfl⟩
      | some h =>
        obtain ⟨h',runH,sameH,_⟩ := calls h
        simp only [runG,runI,runT,runX,runH,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,trivial,sameX,trivial,sameH,rfl,rfl,rfl,rfl⟩
    | some l =>
      obtain ⟨l',runL,sameL,_⟩ := ids l
      cases hidden with
      | none =>
        simp only [runG,runI,runT,runX,runL,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,trivial,sameX,sameL,trivial,rfl,rfl,rfl,rfl⟩
      | some h =>
        obtain ⟨h',runH,sameH,_⟩ := calls h
        simp only [runG,runI,runT,runX,runL,runH,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,trivial,sameX,sameL,sameH,rfl,rfl,rfl,rfl⟩
  | some c =>
    obtain ⟨c',runC,sameC⟩ := canon c
    cases relaxedGot with
    | none =>
      cases hidden with
      | none =>
        simp only [runG,runI,runT,runX,runC,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,sameC,sameX,trivial,trivial,rfl,rfl,rfl,rfl⟩
      | some h =>
        obtain ⟨h',runH,sameH,_⟩ := calls h
        simp only [runG,runI,runT,runX,runC,runH,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,sameC,sameX,trivial,sameH,rfl,rfl,rfl,rfl⟩
    | some l =>
      obtain ⟨l',runL,sameL,_⟩ := ids l
      cases hidden with
      | none =>
        simp only [runG,runI,runT,runX,runC,runL,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,sameC,sameX,sameL,trivial,rfl,rfl,rfl,rfl⟩
      | some h =>
        obtain ⟨h',runH,sameH,_⟩ := calls h
        simp only [runG,runI,runT,runX,runC,runL,runH,bind_ok]
        refine ⟨_,rfl,?_⟩
        exact ⟨sameG,sameI,sameT,sameC,sameX,sameL,sameH,rfl,rfl,rfl,rfl⟩

#print axioms deduped_same
end ScanRepeats
