import CodeviewReindex
import LeFields

/-! A CodeView record of the previous link, with its type indices replaced by those of the new one. Type and function indices have separate
tables. An index below 0x1000 names a built-in type and stays. -/
open Aeneas Aeneas.Std Result ControlFlow bald_codeview_reindex
open LeFields (word set)
namespace ReferenceRewrite
set_option linter.unusedSimpArgs false

abbrev Reference := bald_codeview_types.Reference
abbrev Tables := Std.Array (alloc.vec.Vec Std.U32) 2#usize

/-- The table of a space. -/
def table (mapping : Tables) : bald_codeview_types.Space → List Std.U32
  | .Type => mapping.val[0].val
  | .Id => mapping.val[1].val

/-- What a reference gets: nothing if it is built in. `none` is an error: no field there, no such index in the table, or a type that is gone. -/
def renamed (record : List Std.U8) (mapping : Tables) (r : Reference) : Option (Option Std.U32) :=
  if r.at.val + 4 ≤ record.length then
    if word record r.at.val < 4096 then some none
    else match (table mapping r.space)[word record r.at.val - 4096]? with
      | some v => if v.val < 4096 then none else some (some v)
      | none => none
  else none

/-- Store the new index, if there is one. -/
def apply (record : List Std.U8) (mapping : Tables) (out : List Std.U8) (r : Reference) : List Std.U8 :=
  match renamed record mapping r with
  | some (some v) => set out r.at.val v
  | _ => out

private theorem read_run (record : Slice Std.U8) (k : Std.Usize) :
    ∃ o, bald_binary_read.read_u32_le record k = ok o ∧
      if k.val + 4 ≤ record.val.length then ∃ v : Std.U32, o = some v ∧ v.val = word record.val k.val else o = none := by
  have spec := Std.Usize.checked_add_bv_spec k 4#usize
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have cap : record.val.length ≤ Std.Usize.max := record.property
  unfold bald_binary_read.read_u32_le bald_binary_read.slice bald_binary_read.range_end
  cases h : Std.Usize.checked_add k 4#usize with
  | none =>
    rw [h] at spec
    refine ⟨none,?_,by rw [ite_eq_right (by dsimp only at spec; omega)]⟩
    simp only [lift,bind_ok,bind_tc_ok,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some e =>
    rw [h] at spec
    have is : e.val = k.val + 4 := spec.2.1
    by_cases room : k.val + 4 ≤ record.val.length
    · have keep : e.val ≤ record.val.length := by omega
      obtain ⟨part,cut0,pv,_⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨k,e⟩ record (by change k.val ≤ e.val; omega) (by change e.val ≤ record.val.length; omega))
      have cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) record {start := k, «end» := e} = ok part := cut0
      have len : part.val.length = 4 := by rw [pv]; simp [List.slice,is]; omega
      have value : (core.num.U32.from_le_bytes (.from part.val (by rw [len]; rfl))).val = word record.val k.val := by
        rw [Stub.word32]; simp [word,pv,List.slice,is]
      refine ⟨some (core.num.U32.from_le_bytes (.from part.val (by rw [len]; rfl))),?_,by rw [ite_eq_left room]; exact ⟨_,rfl,value⟩⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
          bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,keep,cut0,
          core.array.TryFromArrayCopySlice.try_from,Slice.length,len,core.result.Result.ok]
    · refine ⟨none,?_,by rw [ite_eq_right room]⟩
      have drop : ¬ e.val ≤ record.val.length := by omega
      simp [lift,core.option.Option.filter,core.option.Try.branch,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,drop,core.option.FromResidual.from_residual]

private theorem put_run (out : alloc.vec.Vec Std.U8) (k : Std.Usize) (v : Std.U32) (room : k.val + 4 ≤ out.val.length) :
    ∃ r : alloc.vec.Vec Std.U8, bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (alloc.vec.Vec.IndexMut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out k v = ok r ∧
      r.val = set out.val k.val v := by
  obtain ⟨n,a,back,r,add,wadd,cut,copy,put,are⟩ := LeFields.put out.slice k v room
  have cut : core.slice.index.SliceIndexRangeUsizeSlice.index_mut {start := k, «end» := n} out.slice = ok (a,back) := cut
  refine ⟨⟨r⟩,?_,are⟩
  have data : (Slice.from (core.num.U32.to_le_bytes v).val (by scalar_tac)) = LeFields.bytes v := by
    apply Slice.ext; simp [LeFields.bytes,Array.to_slice]
  simp only [bald_binary_read.endian.ByteOrder.put_at.default,U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.SIZE,
    bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder.ENDIAN,Bool.false_eq_true,ite_false,
    U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,Array.Insts.CoreConvertAsRefSlice,Array.Insts.CoreConvertAsRefSlice.as_ref,
    add,wadd,lift,bind_ok,bind_tc_ok,alloc.vec.Vec.IndexMut,alloc.vec.Vec.index_mut,core.slice.index.SliceIndexRangeUsizeSlice,cut,uncurry,pure,data,copy,put]

private theorem deref_val {T : Type} (v : alloc.vec.Vec T) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

/-- One reference. -/
private theorem one (record : Slice Std.U8) (mapping : Tables) (refs : Slice Reference) (i : Nat) (lt : i < refs.val.length) (out : alloc.vec.Vec Std.U8)
    (same : out.val.length = record.val.length) :
    ∃ flow, rewrite_references_loop.body record mapping ⟨refs,i⟩ out = ok flow ∧
      match renamed record.val mapping refs.val[i] with
      | none => ∃ e o, flow = done (.Err e,o)
      | some _ => ∃ o, flow = cont (⟨refs,i+1⟩,o) ∧ o.val = apply record.val mapping out.val refs.val[i] := by
  have next : core.slice.iter.IteratorSliceIter.next ⟨refs,i⟩ = ok (some refs.val[i],⟨refs,i+1⟩) := by
    simp [core.slice.iter.IteratorSliceIter.next,lt]
    rfl
  generalize refs.val[i] = r at next ⊢
  have place : (core.convert.num.FromUsizeU16.from r.at).val = r.at.val := by simp
  have place' : (UScalar.cast .Usize r.at : Std.Usize).val = r.at.val := by simp
  have firstv : bald_codeview_types.FIRST.val = 4096 := by simp [bald_codeview_types.FIRST]
  obtain ⟨o,read,is⟩ := read_run record (core.convert.num.FromUsizeU16.from r.at)
  rw [place] at is
  unfold apply renamed
  by_cases room : r.at.val + 4 ≤ record.val.length
  swap
  · rw [ite_eq_right room] at is ⊢
    subst is
    refine ⟨_,by simp only [rewrite_references_loop.body,next,read,lift,bind_ok,bind_tc_ok,uncurry,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]; rfl,_,_,rfl⟩
  rw [ite_eq_left room] at is ⊢
  obtain ⟨v,rfl,vv⟩ := is
  by_cases built : word record.val r.at.val < 4096
  · rw [ite_eq_left built]
    refine ⟨_,by
      simp only [rewrite_references_loop.body,next,read,lift,bind_ok,bind_tc_ok,uncurry,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
      rw [ite_eq_left (show v < bald_codeview_types.FIRST by change v.val < bald_codeview_types.FIRST.val; omega)],_,rfl,rfl⟩
  rw [ite_eq_right built]
  have high : ¬ v < bald_codeview_types.FIRST := by change ¬ v.val < bald_codeview_types.FIRST.val; omega
  obtain ⟨d,sub,wsub,dv⟩ := Straight.minus32 v bald_codeview_types.FIRST (by omega)
  have dv' : (UScalar.cast .Usize d : Std.Usize).val = word record.val r.at.val - 4096 := by simp; omega
  obtain ⟨t,pick,tv⟩ : ∃ t : alloc.vec.Vec Std.U32, (do
      let b ← bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq r.space bald_codeview_types.Space.Id
      let i ← lift (core.convert.num.FromUsizeBool.from b)
      Array.index_usize mapping i) = ok t ∧ t.val = table mapping r.space := by
    obtain ⟨m0,g0,e0⟩ := Straight.result (Array.index_usize_spec mapping 0#usize (by simp))
    obtain ⟨m1,g1,e1⟩ := Straight.result (Array.index_usize_spec mapping 1#usize (by simp))
    cases r.space with
    | «Type» =>
      have eq : bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq .Type .Id = ok false := by
        simp [bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq,Discriminant.read_discriminant,bald_codeview_types.Space.read_discriminant]
      have i : core.convert.num.FromUsizeBool.from false = 0#usize := rfl
      exact ⟨m0,by simp only [eq,i,lift,bind_ok,bind_tc_ok,g0],by rw [e0]; rfl⟩
    | Id =>
      have eq : bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq .Id .Id = ok true := by
        simp [bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq]
      have i : core.convert.num.FromUsizeBool.from true = 1#usize := rfl
      exact ⟨m1,by simp only [eq,i,lift,bind_ok,bind_tc_ok,g1],by rw [e1]; rfl⟩
  -- The body once the reference is read, with the table picked in one step.
  have body : ∀ flow : Aeneas.Std.ControlFlow (core.slice.iter.Iter Reference × alloc.vec.Vec Std.U8) (core.result.Result Unit Str × alloc.vec.Vec Std.U8), (match t.val[word record.val r.at.val - 4096]? with
        | none => ok (done (.Err (toStr "invalid baseline type reference"),out))
        | some w => if w < bald_codeview_types.FIRST then ok (done (.Err (toStr "baseline dependency disappeared"),out)) else do
            let out1 ← bald_binary_read.endian.ByteOrder.put_at.default (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
              U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (alloc.vec.Vec.IndexMut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) out (UScalar.cast .Usize r.at) w
            ok (cont (⟨refs,i+1⟩,out1))) = ok flow →
      rewrite_references_loop.body record mapping ⟨refs,i⟩ out = ok flow := by
    intro flow run
    simp only [rewrite_references_loop.body,next,read,lift,bind_ok,bind_tc_ok,uncurry,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch]
    rw [ite_eq_right high]
    simp only [lift,bind_ok,bind_tc_ok] at pick
    obtain ⟨b,eq⟩ : ∃ b, bald_codeview_types.Space.Insts.CoreCmpPartialEqSpace.eq r.space bald_codeview_types.Space.Id = ok b := ⟨_,rfl⟩
    simp only [eq,bind_ok,bind_tc_ok] at pick ⊢
    simp only [pick,sub,wsub,bind_ok,bind_tc_ok,core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq,deref_val,dv']
    rw [← run]
    cases t.val[word record.val r.at.val - 4096]? with
    | none => simp only [bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
    | some w => simp only [bind_ok,bind_tc_ok]
  rw [← tv]
  cases found : t.val[word record.val r.at.val - 4096]? with
  | none => exact ⟨_,body _ (by rw [found]),_,_,rfl⟩
  | some w =>
    dsimp only
    by_cases gone : w.val < 4096
    · rw [ite_eq_left gone]
      exact ⟨_,body _ (by rw [found]; dsimp only; rw [ite_eq_left (show w < bald_codeview_types.FIRST by change w.val < bald_codeview_types.FIRST.val; omega)]),_,_,rfl⟩
    · rw [ite_eq_right gone]
      obtain ⟨o,put,is⟩ := put_run out (UScalar.cast .Usize r.at) w (by omega)
      rw [place'] at is
      exact ⟨_,body _ (by
        rw [found]; dsimp only
        rw [ite_eq_right (show ¬ w < bald_codeview_types.FIRST by change ¬ w.val < bald_codeview_types.FIRST.val; omega)]
        simp only [put,bind_ok,bind_tc_ok]),_,rfl,is⟩

private theorem apply_length (record : List Std.U8) (mapping : Tables) (out : List Std.U8) (r : Reference) : (apply record mapping out r).length = out.length := by
  unfold apply; split
  · exact LeFields.set_length ..
  · rfl

/-- The rewrite fails exactly if a reference is an error. Otherwise it stores the new indices in a copy of the record, one after another. Each
old index is read from the record itself, so the order does not matter for them. -/
theorem rewrite_exact (record : Slice Std.U8) (mapping : Tables) (out : alloc.vec.Vec Std.U8) (refs : Slice Reference) :
    ∃ r out', rewrite_references record mapping out refs = ok (r,out') ∧
      (r = .Ok () ↔ ∀ x ∈ refs.val, renamed record.val mapping x ≠ none) ∧
      (r = .Ok () → out'.val = refs.val.foldl (apply record.val mapping) record.val) := by
  have main : ∀ n i (out : alloc.vec.Vec Std.U8), refs.val.length - i = n → out.val.length = record.val.length →
      ∃ r out', rewrite_references_loop ⟨refs,i⟩ record mapping out = ok (r,out') ∧
        (r = .Ok () ↔ ∀ x ∈ refs.val.drop i, renamed record.val mapping x ≠ none) ∧
        (r = .Ok () → out'.val = (refs.val.drop i).foldl (apply record.val mapping) out.val) := by
    intro n
    induction n with
    | zero =>
      intro i out left _
      refine ⟨.Ok (),out,?_,by rw [List.drop_eq_nil_of_le (by omega)]; simp,fun _ => by rw [List.drop_eq_nil_of_le (by omega)]; rfl⟩
      unfold rewrite_references_loop
      rw [loop.eq_def]
      simp [rewrite_references_loop.body,core.slice.iter.IteratorSliceIter.next,show ¬ i < refs.val.length by omega]
    | succ n ih =>
      intro i out left same
      have lt : i < refs.val.length := by omega
      obtain ⟨flow,step,is⟩ := one record mapping refs i lt out same
      rw [List.drop_eq_getElem_cons lt]
      cases kind : renamed record.val mapping refs.val[i] with
      | none =>
        rw [kind] at is
        obtain ⟨e,o,rfl⟩ := is
        refine ⟨.Err e,o,?_,⟨nofun,fun all => absurd kind (all _ (List.mem_cons_self ..))⟩,nofun⟩
        unfold rewrite_references_loop
        rw [loop.eq_def]
        simp only [step,bind_ok]
      | some x =>
        rw [kind] at is
        obtain ⟨o,rfl,ov⟩ := is
        obtain ⟨r,out',go,iff_,are⟩ := ih (i+1) o (by omega) (by rw [ov,apply_length,same])
        refine ⟨r,out',?_,by rw [iff_,List.forall_mem_cons]; exact ⟨fun h => ⟨by rw [kind]; simp,h⟩,fun h => h.2⟩,fun e => by rw [are e,ov]; rfl⟩
        unfold rewrite_references_loop at go ⊢
        rw [loop.eq_def]
        simp only [step,bind_ok]
        exact go
  obtain ⟨c,clear,cv⟩ := Straight.result (alloc.vec.Vec.clear_spec out)
  obtain ⟨w,copy,wv⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 c record (fun _ _ => rfl) (by rw [cv]; simp))
  rw [cv,List.nil_append] at wv
  obtain ⟨r,out',go,iff_,are⟩ := main _ 0 w rfl (by rw [wv])
  refine ⟨r,out',?_,by simpa using iff_,fun e => by rw [are e,wv]; simp⟩
  simp only [rewrite_references,clear,copy,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok]
  exact go

/-- References that share no byte each read their new index afterwards. -/
theorem rewrites_each (record : List Std.U8) (mapping : Tables) (refs : List Reference)
    (apart : refs.Pairwise fun a b => a.at.val + 4 ≤ b.at.val ∨ b.at.val + 4 ≤ a.at.val) (r : Reference) (m : r ∈ refs) (v : Std.U32)
    (new : renamed record mapping r = some (some v)) : word (refs.foldl (apply record mapping) record) r.at.val = v.val := by
  have room : r.at.val + 4 ≤ record.length := by
    unfold renamed at new
    by_contra no
    rw [ite_eq_right no] at new
    exact absurd new (by simp)
  have keep : ∀ (l : List Reference) (out : List Std.U8), out.length = record.length → (∀ x ∈ l, r.at.val + 4 ≤ x.at.val ∨ x.at.val + 4 ≤ r.at.val) →
      word (l.foldl (apply record mapping) out) r.at.val = word out r.at.val := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih =>
      intro out len far
      rw [List.foldl_cons,ih _ (by rw [apply_length,len]) (fun y m => far y (List.mem_cons_of_mem _ m))]
      unfold apply
      split
      · rename_i w new
        have fits : x.at.val + 4 ≤ record.length := by
          unfold renamed at new
          by_contra no
          rw [ite_eq_right no] at new
          exact absurd new (by simp)
        exact LeFields.word_other out _ _ w (by omega) (far x (List.mem_cons_self ..))
      · rfl
  obtain ⟨a,b,rfl⟩ := List.append_of_mem m
  rw [List.pairwise_append,List.pairwise_cons] at apart
  have len : ∀ (l : List Reference) (out : List Std.U8), (l.foldl (apply record mapping) out).length = out.length := by
    intro l
    induction l with
    | nil => intros; rfl
    | cons x l ih => intro out; rw [List.foldl_cons,ih,apply_length]
  rw [List.foldl_append,List.foldl_cons,keep b _ (by rw [apply_length,len]) apart.2.1.1]
  unfold apply
  rw [new]
  exact LeFields.word_self _ _ v (by change _ ≤ (List.foldl (apply record mapping) record a).length; rw [len]; exact room)

#print axioms rewrite_exact
#print axioms rewrites_each

end ReferenceRewrite
