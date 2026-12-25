import LinkedVersions

/-! Versions of glibc that mark a feature, such as packed relocations: a loader without the feature refuses the file. Bald asks a `libc.so.*` for
them if the file needs a version `GLIBC_2.*` of it. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (DsoId)
open PartialLoop (Gives next_element pushed bound)
open NumberedVersions (State Grows Has passed failed)
open LinkedVersions (Goes numbered)
open VersionText (Plain)
namespace GlibcFeatures
variable {N : Type} [DecidableEq N] {σ : Type} [Foreign σ]

def family : List Nat := [71,76,73,66,67,95,50,46]
def libc : List Nat := [108,105,98,99,46,115,111,46]

/-- The file needs a version `GLIBC_2.*` of a library `libc.so.*`. -/
def Glibc (bytes : N → Slice Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (a : DsoId × N) : Prop :=
  family <+: (bytes a.2).val.map (·.val) ∧ ∃ object, dsos[a.1.val]? = some object ∧ libc <+: object.soname.val.map (·.val)

section
variable {inst : needs.Name N} {bytes : N → Slice Std.U8} (plain : Plain inst bytes)
include plain

theorem asked (e : needs.Need N) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) :
    Gives (needs.is_glibc inst e dsos) fun b => b = true ↔ Glibc bytes dsos.val e.version := by
  unfold needs.is_glibc
  obtain ⟨⟨d,n⟩,record⟩ := e
  refine Gives.step fun text read => Gives.step fun s1 one => Gives.step fun b starts => ?_
  obtain rfl : bytes n = text := by simpa [plain.read] using read
  have s1_ : s1.val.map UScalar.val = family := by
    have := (show _ = s1 by simpa [lift] using one)
    rw [← this]; simp [family,Array.to_slice,Array.make]
  rw [core.slice.Slice.starts_with_u8,s1_] at starts
  have starts : b = family.isPrefixOf ((bytes n).val.map UScalar.val) := by simpa using starts.symm
  cases b with
  | false =>
    refine Gives.ret ⟨fun h => by (cases h),fun h => ?_⟩
    have := List.isPrefixOf_iff_prefix.2 h.1
    rw [← starts] at this; cases this
  | true =>
    have here : family <+: (bytes n).val.map (·.val) := List.isPrefixOf_iff_prefix.1 starts.symm
    refine Gives.step fun i index_ => Gives.step fun object got => Gives.step fun s3 other => ?_
    have s3_ : s3.val.map UScalar.val = libc := by
      have := (show _ = s3 by simpa [lift] using other)
      rw [← this]; simp [libc,Array.to_slice,Array.make]
    intro b starts2
    rw [core.slice.Slice.starts_with_u8,s3_] at starts2
    have name_ : (alloc.vec.Vec.deref object.soname).val = object.soname.val := by
      unfold alloc.vec.Vec.deref; rw [Slice.from_val]
    rw [name_] at starts2
    have starts2 : b = libc.isPrefixOf (object.soname.val.map UScalar.val) := by simpa using starts2.symm
    have at_ : dsos.val[d.val]? = some object := by
      have i_ : i.val = d.val := by
        have : UScalar.cast .Usize d = i := by simpa [DsoId.index,lift] using index_
        rw [← this]; simp
      rw [← i_]
      unfold Slice.index_usize at got
      split at got
      · simp at got
      · rename_i y eq
        obtain rfl : y = object := by simpa using got
        simpa using eq
    constructor
    · rintro rfl
      exact ⟨here,object,at_,List.isPrefixOf_iff_prefix.1 starts2.symm⟩
    · rintro ⟨_,object',at_',h⟩
      obtain rfl : object = object' := by rw [at_] at at_'; exact Option.some.inj at_'
      rw [starts2]; exact List.isPrefixOf_iff_prefix.2 h

omit plain [DecidableEq N] in
theorem added (found : alloc.vec.Vec DsoId) (d : DsoId) : Gives (needs.add_once found d) fun r => ∀ x, x ∈ r.val ↔ x ∈ found.val ∨ x = d := by
  unfold needs.add_once
  refine Gives.step fun b there => ?_
  have same : (alloc.vec.Vec.deref found).val = found.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  have there : b = true ↔ d ∈ found.val := by
    unfold core.slice.Slice.contains at there
    rw [same] at there
    clear same
    generalize found.val = l at there
    induction l with
    | nil =>
      obtain rfl : false = b := by simpa [List.anyM,pure] using there
      simp
    | cons x l ih =>
      rw [List.anyM_cons] at there
      by_cases h : d = x
      · subst h
        obtain rfl : true = b := by simpa [bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId.eq,pure] using there
        simp
      · have := ih (by simpa [bald_input_types.DsoId.Insts.CoreCmpPartialEqDsoId.eq,h] using there)
        simp [this,h]
  cases b with
  | true => exact Gives.ret fun x => ⟨.inl,fun h => h.elim id fun h => h ▸ there.1 rfl⟩
  | false => exact Gives.imp pushed fun r is x => by simp [is]

theorem found (list : Slice (needs.Need N)) (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) :
    Gives (needs.glibcs inst list dsos) fun r => ∀ d, d ∈ r.val ↔ ∃ e ∈ list.val, e.version.1 = d ∧ Glibc bytes dsos.val e.version := by
  unfold needs.glibcs needs.glibcs_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.step fun all ran => ?_
  have all_ : ∀ d, d ∈ all.val ↔ ∃ e ∈ list.val, e.version.1 = d ∧ Glibc bytes dsos.val e.version := by
    refine Gives.loops (fun x => x.1.slice = list ∧ ∀ d, d ∈ x.2.val ↔ ∃ e ∈ list.val.take x.1.i, e.version.1 = d ∧ Glibc bytes dsos.val e.version)
      (post := fun r => ∀ d, d ∈ r.val ↔ ∃ e ∈ list.val, e.version.1 = d ∧ Glibc bytes dsos.val e.version) ?_ ⟨rfl,by simp⟩ _ ran
    rintro ⟨it,found⟩ ⟨same,here⟩
    dsimp only at same here ⊢
    unfold needs.glibcs_loop.body
    refine Gives.step fun ⟨o,it'⟩ got => ?_
    obtain ⟨keeps,ends,more⟩ := next_element _ got
    dsimp only at keeps ends more
    cases o with
    | none =>
      refine Gives.ret ?_
      rw [List.take_of_length_le (same ▸ (ends rfl).1)] at here
      exact here
    | some e =>
      obtain ⟨at_,i_⟩ := more e rfl
      rw [same] at at_
      have next : list.val.take it'.i = list.val.take it.i ++ [e] := by rw [i_,List.take_add_one,at_]; rfl
      refine Gives.step fun b is => ?_
      have is := asked plain e dsos b is
      cases b with
      | false =>
        refine Gives.ret ⟨keeps.trans same,fun d => ?_⟩
        dsimp only
        rw [next,here]
        constructor
        · rintro ⟨x,h,r⟩; exact ⟨x,List.mem_append_left _ h,r⟩
        · rintro ⟨x,h,r⟩
          rcases List.mem_append.1 h with h | h
          · exact ⟨x,h,r⟩
          · rw [List.mem_singleton.1 h] at r; exact absurd (is.2 r.2) (by simp)
      | true =>
        refine Gives.step fun found' add => Gives.ret ⟨keeps.trans same,fun d => ?_⟩
        have now := added _ _ _ add d
        dsimp only
        rw [next,now,here]
        constructor
        · rintro (⟨x,h,r⟩ | rfl)
          · exact ⟨x,List.mem_append_left _ h,r⟩
          · exact ⟨e,by simp,rfl,is.1 rfl⟩
        · rintro ⟨x,h,r⟩
          rcases List.mem_append.1 h with h | h
          · exact .inl ⟨x,h,r⟩
          · rw [List.mem_singleton.1 h] at r; exact .inr r.1.symm
  refine Gives.step fun ⟨s,put⟩ lent => Gives.step fun s1 sorts => Gives.ret fun d => ?_
  obtain ⟨rfl,rfl⟩ : all.slice = s ∧ (fun s => (⟨s⟩ : alloc.vec.Vec DsoId)) = put := by simpa [alloc.vec.Vec.deref_mut,lift] using lent
  have order : core.slice.Slice.SortOrder bald_input_types.DsoId.Insts.CoreCmpOrd fun a b => decide (a.val < b.val) := by
    refine ⟨fun a b => ?_,fun a b h => ?_,fun a b c h g => ?_⟩
    · change core.cmp.PartialOrd.lt_body bald_input_types.DsoId.Insts.CoreCmpPartialOrdDsoId.partial_cmp a b = _
      have one : bald_input_types.DsoId.Insts.CoreCmpPartialOrdDsoId.partial_cmp a b = ok (some (compare a.val b.val)) := by
        simp [bald_input_types.DsoId.Insts.CoreCmpPartialOrdDsoId.partial_cmp,bald_input_types.DsoId.Insts.CoreCmpOrd.cmp]
      simp only [core.cmp.PartialOrd.lt_body,one]
      rcases Nat.lt_trichotomy a.val b.val with h | h | h
      · simp [Nat.compare_eq_lt.mpr h,h]
      · simp [h]
      · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega]
    · simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
    · simp only [decide_eq_false_iff_not] at *; omega
  obtain ⟨s2,run,perm,_⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ all.slice _ order)
  obtain rfl : s2 = s1 := by simpa using run.symm.trans sorts
  rw [← all_]
  exact perm.mem_iff

/-- The versions that a file asks a glibc for without a symbol: `d` is the library. -/
def Marked (bytes : N → Slice Std.U8) (dsos : List (bald_dynamic.SharedObject (σ := σ))) (l : List (needs.Need N)) (features : List N) (a : DsoId × N) : Prop :=
  a.2 ∈ features ∧ ∃ e ∈ l, e.version.1 = a.1 ∧ Glibc bytes dsos e.version

variable {base : Nat} {start : List Std.U8} {all : DsoId × N → Prop}

theorem one_feature {l0 : List (needs.Need N)} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8} (goes : Goes bytes base start all l0 has table.val)
    (libcs : Slice DsoId) (v : N) (mem : ∀ d ∈ libcs.val, all (d,v)) :
    Gives (needs.number_feature inst table has libcs v) fun r => r.1 = .Ok () → Goes bytes base start all l0 r.2.2 r.2.1.val ∧
      Grows has.list.val r.2.2.list.val ∧ ∀ d ∈ libcs.val, ∃ n, Has base r.2.2.list.val (d,v) true n := by
  unfold needs.number_feature needs.number_feature_loop
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
  refine Gives.loops (fun x => x.1.slice = libcs ∧ Goes bytes base start all l0 x.2.2 x.2.1.val ∧ Grows has.list.val x.2.2.list.val ∧
    ∀ d ∈ libcs.val.take x.1.i, ∃ n, Has base x.2.2.list.val (d,v) true n) ?_ ⟨rfl,goes,.same _,by simp⟩
  rintro ⟨it,table,has'⟩ ⟨same,goes',grows,here⟩
  dsimp only at same goes' grows here ⊢
  unfold needs.number_feature_loop.body
  refine Gives.step fun ⟨o,it'⟩ got => ?_
  obtain ⟨keeps,ends,more⟩ := next_element _ got
  dsimp only at keeps ends more
  cases o with
  | none =>
    refine Gives.ret fun _ => ?_
    rw [List.take_of_length_le (same ▸ (ends rfl).1)] at here
    exact ⟨goes',grows,here⟩
  | some d =>
    obtain ⟨at_,i_⟩ := more d rfl
    rw [same] at at_
    refine Gives.step fun ⟨r,has'',table''⟩ one => passed (fun n good => ?_) fun e _ => ?_
    · obtain ⟨goes'',grows',now⟩ := numbered plain goes' (mem d (List.mem_of_getElem? at_)) false _ one n good
      refine Gives.ret ⟨keeps.trans same,goes'',grows.trans grows',fun x h => ?_⟩
      dsimp only at h ⊢
      rw [i_,List.take_add_one,at_] at h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨n,old⟩ := here x h; exact ⟨n,old.more grows'⟩
      · obtain rfl : x = d := by simpa using h
        exact ⟨n,now⟩
    · exact Gives.step fun r1 err => Gives.ret fun h => absurd h (failed _ _ err ())

/-- LLD asks every such libc for each version, GNU ld one of them. -/
theorem features_numbered {l0 : List (needs.Need N)} {has : needs.Needs N} {table : alloc.vec.Vec Std.U8} (goes : Goes bytes base start all l0 has table.val)
    (dsos : Slice (bald_dynamic.SharedObject (σ := σ))) (uses : needs.Uses (σ := σ) N) (mem : ∀ a, Marked bytes dsos.val has.list.val uses.features.val a → all a) :
    Gives (needs.number_features inst table has dsos uses) fun r => r.1 = .Ok () → Goes bytes base start all l0 r.2.2 r.2.1.val ∧
      Grows has.list.val r.2.2.list.val ∧ ∀ v ∈ uses.features.val, ∀ e ∈ has.list.val, Glibc bytes dsos.val e.version →
        ∃ d n, Marked bytes dsos.val has.list.val uses.features.val (d,v) ∧ (uses.lld = true → d = e.version.1) ∧ Has base r.2.2.list.val (d,v) true n := by
  unfold needs.number_features needs.number_features_loop
  refine Gives.step fun b empty => ?_
  have empty : b = decide (uses.features.val = []) := by
    simp only [core.slice.Slice.is_empty,ok.injEq] at empty
    rw [← empty]; simp
  cases b with
  | true =>
    have none_ : uses.features.val = [] := by simpa using empty.symm
    exact Gives.ret fun _ => ⟨goes,.same _,by simp [none_]⟩
  | false =>
    refine Gives.step fun libcs find => Gives.step fun chosen choose => ?_
    have libcs_ := found plain _ dsos _ find
    rw [show (alloc.vec.Vec.deref has.list).val = has.list.val by unfold alloc.vec.Vec.deref; rw [Slice.from_val]] at libcs_
    have chosen_ : chosen.val = if uses.lld = true then libcs.val else libcs.val.take 1 := by
      by_cases lld : uses.lld = true
      · rw [ite_eq_left lld] at choose ⊢
        obtain rfl : libcs = chosen := by simpa using choose
        rfl
      · rw [ite_eq_right lld] at choose ⊢
        obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.truncate_spec libcs 1#usize)
        obtain rfl : w = chosen := by simpa using run.symm.trans choose
        exact is
    have part : ∀ d ∈ chosen.val, d ∈ libcs.val := by
      intro d h
      rw [chosen_] at h
      split at h
      · exact h
      · exact List.mem_of_mem_take h
    have marked : ∀ d ∈ chosen.val, ∀ v ∈ uses.features.val, Marked bytes dsos.val has.list.val uses.features.val (d,v) := by
      intro d h v hv
      obtain ⟨e,he,is,glibc⟩ := (libcs_ d).1 (part d h)
      exact ⟨hv,e,he,is,glibc⟩
    simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok]
    refine Gives.loops (fun x => x.1.slice = uses.features ∧ Goes bytes base start all l0 x.2.2 x.2.1.val ∧ Grows has.list.val x.2.2.list.val ∧
      ∀ v ∈ uses.features.val.take x.1.i, ∀ d ∈ chosen.val, ∃ n, Has base x.2.2.list.val (d,v) true n) ?_ ⟨rfl,goes,.same _,by simp⟩
    rintro ⟨it,table,has'⟩ ⟨same,goes',grows,here⟩
    dsimp only at same goes' grows here ⊢
    unfold needs.number_features_loop.body
    refine Gives.step fun ⟨o,it'⟩ got => ?_
    obtain ⟨keeps,ends,more⟩ := next_element _ got
    dsimp only at keeps ends more
    cases o with
    | none =>
      refine Gives.ret fun _ => ⟨goes',grows,fun v hv e he glibc => ?_⟩
      rw [List.take_of_length_le (same ▸ (ends rfl).1)] at here
      have mem_ : e.version.1 ∈ libcs.val := (libcs_ _).2 ⟨e,he,rfl,glibc⟩
      by_cases lld : uses.lld = true
      · have mem_ : e.version.1 ∈ chosen.val := by rw [chosen_,ite_eq_left lld]; exact mem_
        obtain ⟨n,h⟩ := here v hv _ mem_
        exact ⟨_,n,marked _ mem_ v hv,fun _ => rfl,h⟩
      · obtain ⟨d,rest,cut⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem mem_)
        have mem_ : d ∈ chosen.val := by rw [chosen_,ite_eq_right lld,cut]; simp
        obtain ⟨n,h⟩ := here v hv _ mem_
        exact ⟨_,n,marked _ mem_ v hv,fun h => absurd h lld,h⟩
    | some v =>
      obtain ⟨at_,i_⟩ := more v rfl
      rw [same] at at_
      have deref_ : (alloc.vec.Vec.deref chosen).val = chosen.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
      refine Gives.step fun ⟨r,table'',has''⟩ one => passed (fun u good => ?_) fun e _ => ?_
      · obtain ⟨goes'',grows',now⟩ := one_feature plain goes' _ v (fun d h => by
          rw [deref_] at h; exact mem _ (marked d h v (List.mem_of_getElem? at_))) _ one good
        refine Gives.ret ⟨keeps.trans same,goes'',grows.trans grows',fun w h d hd => ?_⟩
        dsimp only at h ⊢
        rw [i_,List.take_add_one,at_] at h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨n,old⟩ := here w h d hd; exact ⟨n,old.more grows'⟩
        · obtain rfl : w = v := by simpa using h
          exact now d (by rw [deref_]; exact hd)
      · exact Gives.step fun r1 err => Gives.ret fun h => absurd h (failed _ _ err ())

end

/-- `GLIBC_ABI_DT_RELR` and `GLIBC_2.36`. -/
def relrVersion : List Nat := [71,76,73,66,67,95,65,66,73,95,68,84,95,82,69,76,82]
def pltVersion : List Nat := [71,76,73,66,67,95,50,46,51,54]

/-- Packed relocations and marked PLTs each ask for the version of the first glibc that reads them. -/
theorem features_right (relr plt : Bool) :
    Gives (needs.features relr plt) fun r => r.val.map (fun s => s.val.map (·.val)) = (if relr then [relrVersion] else []) ++ if plt then [pltVersion] else [] := by
  have marks : needs.MARKS.val.map (fun s => s.val.map (·.val)) = [relrVersion,pltVersion] := by
    simp [needs.MARKS,relrVersion,pltVersion,Array.make,Array.to_slice]
  have long : needs.MARKS.val.length = 2 := by simp
  obtain ⟨x,y,is⟩ : ∃ x y, needs.MARKS.val = [x,y] := List.length_eq_two.1 long
  rw [is] at marks
  simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at marks
  unfold needs.features
  intro r run
  cases relr <;> cases plt <;>
    simp [core.array.Array.index,core.ops.index.IndexSlice,core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index,
      core.slice.index.SliceIndexRangeFromUsizeSlice.index,core.slice.index.SliceIndexRangeToUsizeSlice,core.slice.index.SliceIndexRangeFromUsizeSlice,
      Array.to_slice,Std.Array.empty,Slice.drop] at run <;>
    subst run <;> simp [is,marks]
#print axioms found
#print axioms one_feature
#print axioms features_numbered
#print axioms features_right
end GlibcFeatures
