import ListedRows
import ParLaws
import ParFold

/-! The loop of `MemberLists::new` over the members. It waits for a fix in the Aeneas fork (stream 157): `is_some_and` with a closure that changes what it captures.
To go on: add `bald_resolve_extract_walks::lists::_` to `include` and `bald_resolve_extract_walks::lists::_::new` to `roots` of `resolve-extract-pipeline`.
Nothing here has been compiled yet, and `lists_exact` has a `sorry`. -/
open Aeneas Aeneas.Std Result ControlFlow
open bald_resolve_extract_pipeline bald_resolve_extract_pipeline.bald_resolve_extract_walks
open PartialLoop
namespace ListedRows
open bald_input_facts.member (LazySym LazyKind GsymMeta LazyRows)
variable {σ : Type} [Foreign σ] [Calls σ]
private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-! ### All members -/
/-- `list` made these rows and places from what `members` gives for the number. -/
def From {M : Type} (members : core.ops.function.Fn M Std.Usize (Option (Sources (σ := σ)))) (m : M) (t : Table) (i : Std.Usize) (d : List (Entry_ × State_)) (r : List Std.U32) : Prop :=
  ∃ s out out', members.call m i = ok (some s) ∧ lists.list t s out = ok (true,out') ∧ out'.rows.val = out.rows.val ++ d ∧ out'.references.val = out.references.val ++ r

/-- This part of a list. -/
def Part {T : Type} (l : List T) (a : core.ops.range.Range Std.Usize) (p : List T) : Prop := ∃ x y, l = x ++ p ++ y ∧ a.start.val = x.length ∧ a.«end».val = x.length + p.length

theorem Part.grow {T : Type} {l p : List T} {a} (h : Part l a p) (n : List T) : Part (l ++ n) a p := by
  obtain ⟨x,y,rfl,b,c⟩ := h
  exact ⟨x,y ++ n,by simp,b,c⟩

/-- `list` only adds to what is there. -/
theorem list_adds {t : Table} {s : Sources (σ := σ)} {out out' : lists.Chunk} {b} (run : lists.list t s out = ok (b,out')) :
    out'.members = out.members ∧ (∃ d, out'.rows.val = out.rows.val ++ d) ∧ ∃ r, out'.references.val = out.references.val ++ r := by
  obtain ⟨rows,meta_,resolved⟩ := s
  unfold lists.list at run
  dsimp only at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨⟨b',v,v1⟩,h3,run⟩ := bound run
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_inj run)
  refine ⟨rfl,?_⟩
  unfold lists.list_loop at h3
  refine Gives.loops (fun st => (∃ d, st.2.1.val = out.rows.val ++ d) ∧ ∃ r, st.2.2.val = out.references.val ++ r) (post := fun z => (∃ d, z.2.1.val = out.rows.val ++ d) ∧ ∃ r, z.2.2.val = out.references.val ++ r)
    ?_ ⟨⟨[],by simp⟩,[],by simp⟩ _ h3
  rintro ⟨_,v,v1⟩ ⟨⟨d,hd⟩,r,hr⟩ res step
  dsimp only at hd hr step
  unfold lists.list_loop.body at step
  have more {T : Type} {a b : alloc.vec.Vec T} {x : T} {l e : List T} (h : a.push x = ok b) (ha : a.val = l ++ e) : ∃ e, b.val = l ++ e := ⟨e ++ [x],by rw [pushed h,ha,List.append_assoc]⟩
  obtain ⟨⟨o,it⟩,_,step⟩ := bound step
  cases o with
  | none => cases ok_inj step; exact ⟨⟨d,hd⟩,r,hr⟩
  | some p =>
    obtain ⟨c,entry⟩ := p
    simp only [uncurry] at step
    obtain ⟨o1,_,step⟩ := bound step
    obtain ⟨o2,_,step⟩ := bound step
    obtain ⟨kind,_,step⟩ := bound step
    cases kind with
    | WeakUndef => cases ok_inj step; exact ⟨⟨d,hd⟩,r,hr⟩
    | StrongUndef =>
      obtain ⟨i,_,step⟩ := bound step
      obtain ⟨w,h,step⟩ := bound step
      cases ok_inj step; exact ⟨⟨d,hd⟩,more h hr⟩
    | Def | StrongDef | Common =>
      obtain ⟨b,_,step⟩ := bound step
      obtain ⟨w,h,step⟩ := bound step
      have hw : ∃ e, w.val = out.references.val ++ e := by
        cases b
        · cases ok_inj h; exact ⟨r,hr⟩
        · obtain ⟨_,_,h⟩ := bound h; exact more h hr
      cases entry with
      | none =>
        obtain ⟨b1,_,step⟩ := bound step
        cases b1 <;> cases ok_inj step <;> exact ⟨⟨d,hd⟩,hw⟩
      | some e =>
        obtain ⟨w2,h,step⟩ := bound step
        cases ok_inj step; exact ⟨more h hd,hw⟩

section
variable {M : Type} {members : core.ops.function.Fn M Std.Usize (Option (Sources (σ := σ)))} {m : M} {t : Table}

/-- The rows of the members from `first` on are where the chunk says. -/
def Holds (members : core.ops.function.Fn M Std.Usize (Option (Sources (σ := σ)))) (m : M) (t : Table) (first : Nat) (out : lists.Chunk) : Prop :=
  ∀ (j : Nat) a b, out.members.val[j]? = some (some (a,b)) → ∃ i : Std.Usize, i.val = first + j ∧ ∃ d r, From members m t i d r ∧ Part out.rows.val a d ∧ Part out.references.val b r

theorem chunk_exact {first last : Std.Usize} {v : alloc.vec.Vec (Entry_ × State_)} {v1 : alloc.vec.Vec Std.U32} {v2} (hv : v.val = []) (hr : v1.val = []) (hm : v2.val = []) {out}
    (run : lists.MemberLists.new.closure.Insts.CoreOpsFunctionFnTupleUsizeChunk.call_loop members m t ⟨first,last⟩ v v1 v2 = ok out) : Holds members m t first.val ⟨out.1,out.2.1,out.2.2⟩ := by
  unfold lists.MemberLists.new.closure.Insts.CoreOpsFunctionFnTupleUsizeChunk.call_loop at run
  refine Gives.loops (fun st => st.1.«end» = last ∧ st.1.start.val = first.val + st.2.2.2.val.length ∧ Holds members m t first.val ⟨st.2.1,st.2.2.1,st.2.2.2⟩)
    (post := fun z => Holds members m t first.val ⟨z.1,z.2.1,z.2.2⟩) ?_ ⟨rfl,by simp [hm],fun j a b h => by simp [hm] at h⟩ _ run
  rintro ⟨⟨cur,_⟩,v,v1,v2⟩ ⟨rfl,at_,holds⟩ res step
  dsimp only at at_ holds step
  unfold lists.MemberLists.new.closure.Insts.CoreOpsFunctionFnTupleUsizeChunk.call_loop.body at step
  by_cases more : cur.val < last.val
  case neg =>
    rw [LoopRounds.noNumber _ _ more] at step
    cases ok_inj step
    exact holds
  obtain ⟨cur',next_,e⟩ := LoopRounds.number cur last more
  rw [e] at step
  simp only [uncurry,bind_ok] at step
  obtain ⟨o1,called,step⟩ := bound step
  obtain ⟨⟨listed,lt,c⟩,h1,step⟩ := bound step
  -- The member adds rows only at the end, and none if it isn't listed.
  have cases_ : (listed = false ∧ (∃ d, c.rows.val = v.val ++ d) ∧ (∃ r, c.references.val = v1.val ++ r) ∧ c.members = v2) ∨
      (listed = true ∧ c.members = v2 ∧ ∃ d r, c.rows.val = v.val ++ d ∧ c.references.val = v1.val ++ r ∧ From members m t cur d r) := by
    cases o1 with
    | none =>
      obtain ⟨rfl,h⟩ := Prod.mk.inj (ok_inj (show ok (false,(t,(⟨v,v1,v2⟩ : lists.Chunk))) = ok (listed,lt,c) from h1))
      obtain ⟨-,rfl⟩ := Prod.mk.inj h
      exact .inl ⟨rfl,⟨[],by simp⟩,⟨[],by simp⟩,rfl⟩
    | some s =>
      simp only [core.option.Option.is_some_and_mut,core.option.Option.map_or_mut_some] at h1
      change lists.MemberLists.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleTupleLazyRowsShared7SliceGsymMetaShared8SliceOptionEntryRefBool.call_once members (t,⟨v,v1,v2⟩) s = _ at h1
      unfold lists.MemberLists.new.closure.closure.Insts.CoreOpsFunctionFnOnceTupleTupleLazyRowsShared7SliceGsymMetaShared8SliceOptionEntryRefBool.call_once at h1
      obtain ⟨⟨b,c2⟩,made,h1⟩ := bound h1
      obtain ⟨rfl,h⟩ := Prod.mk.inj (ok_inj h1)
      obtain ⟨-,rfl⟩ := Prod.mk.inj h
      obtain ⟨own,⟨d,hd⟩,r,hr⟩ := list_adds made
      cases b
      · exact .inl ⟨rfl,⟨d,hd⟩,⟨r,hr⟩,own⟩
      · exact .inr ⟨rfl,own,d,r,hd,hr,s,_,_,called,made,hd,hr⟩
  rcases cases_ with ⟨rfl,⟨d,hd⟩,⟨r,hr⟩,own⟩ | ⟨rfl,own,d,r,hd,hr,from_⟩
  · simp only [Bool.false_eq_true,ite_false,alloc.vec.Vec.truncate,bind_ok,core.bool.Bool.then_some] at step
    obtain ⟨w,h2,step⟩ := bound step
    cases ok_inj step
    have h2 := pushed h2
    rw [own] at h2
    refine ⟨rfl,by dsimp only; rw [h2,List.length_append,next_,at_]; simp; omega,fun j a b h => ?_⟩
    dsimp only at h
    rw [h2,List.getElem?_append] at h
    split at h
    · obtain ⟨i,hi,d',r',f,p,q⟩ := holds j a b h
      refine ⟨i,hi,d',r',f,?_,?_⟩
      · simpa [hd] using p
      · simpa [hr] using q
    · rename_i out_
      cases e : j - v2.val.length with
      | zero => rw [e] at h; simp at h
      | succ n => rw [e] at h; simp at h
  · simp only [ite_true,bind_ok,core.bool.Bool.then_some] at step
    obtain ⟨w,h2,step⟩ := bound step
    cases ok_inj step
    have h2 := pushed h2
    rw [own] at h2
    refine ⟨rfl,by dsimp only; rw [h2,List.length_append,next_,at_]; simp; omega,fun j a b h => ?_⟩
    dsimp only at h
    rw [h2,List.getElem?_append] at h
    split at h
    · obtain ⟨i,hi,d',r',f,p,q⟩ := holds j a b h
      exact ⟨i,hi,d',r',f,by dsimp only; rw [hd]; exact p.grow d,by dsimp only; rw [hr]; exact q.grow r⟩
    · rename_i out_
      cases e : j - v2.val.length with
      | succ n => rw [e] at h; simp at h
      | zero =>
        rw [e] at h
        simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h
        obtain ⟨rfl,rfl⟩ := h
        refine ⟨cur,by omega,d,r,from_,⟨v.val,[],by simp [hd],by simp,by simp [hd]⟩,⟨v1.val,[],by simp [hr],by simp,by simp [hr]⟩⟩

/-- **What `MemberLists` returns for a member is what `list` made from its symbols.** -/
theorem lists_exact {par : bald_par.Par} {count : Std.Usize} {l : lists.MemberLists} (made : lists.MemberLists.new members par t count m = ok l) {i : Std.Usize} {d : Slice (Entry_ × State_)} {r : Slice Std.U32}
    (got : lists.MemberLists.member l i = ok (some (d,r))) : From members m t i d.val r.val := by
  unfold lists.MemberLists.new at made
  obtain ⟨n,h1,made⟩ := bound made
  obtain ⟨it,h2,made⟩ := bound made
  obtain ⟨mp,h3,made⟩ := bound made
  obtain ⟨chunks,h4,made⟩ := bound made
  cases ok_inj made
  cases ok_inj (show ok (⟨par,⟨0#usize,n⟩⟩ : rayon.range.Iter Std.Usize) = ok it from h2)
  cases ok_inj (show ok (⟨⟨par,⟨0#usize,n⟩⟩,(count,m,t)⟩ : rayon.iter.map.Map (rayon.range.Iter Std.Usize) _) = ok mp from h3)
  have each_ := ParFold.each_back (ParLaws.collect_map (ParLaws.gives_numbers par ⟨0#usize,n⟩) _ _ h4)
  unfold lists.MemberLists.member at got
  sorry
end
end ListedRows
