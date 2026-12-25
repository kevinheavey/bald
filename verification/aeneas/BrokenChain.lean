import ElfReplaceImportsKept
import Straight

/-! A section whose recorded chain broke is kept exactly if a walk backwards through references comes to a name that a
live section uses, or to a section whose own chain is intact. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_imports_kept.rescue
set_option linter.unusedSimpArgs false

/-- An object's key, its owner in the recorded chains, and a section. -/
abbrev Sec (K : Type) := K × Std.U32 × Std.Usize

/-- What the unchanged objects say, and what is known to be live. -/
structure Facts (K : Type) where
  defines : K → Std.Usize → List (alloc.vec.Vec Std.U8)
  refers : K → Std.Usize → List Std.Usize
  calls : K → Slice Std.U8 → List Std.Usize
  used : Slice Std.U8 → Bool
  naming : Slice Std.U8 → List K
  owner : K → Std.U32
  holds : Std.U32 → Std.Usize → Bool

def bytes (v : alloc.vec.Vec Std.U8) : Slice Std.U8 := alloc.vec.Vec.deref v

variable {K : Type} [DecidableEq K]

/-- The sections of one other object that refer to `term`. An object without a record has no known sections. -/
def Facts.other (g : Facts K) (key : K) (term : Slice Std.U8) (k : K) : List (Sec K) :=
  if g.owner k = core.num.U32.MAX ∨ k = key then [] else (g.calls k term).map fun a => (k,g.owner k,a)

/-- Every section that refers to this one, in its own object or by a name that it defines. -/
def Facts.callers (g : Facts K) (s : Sec K) : List (Sec K) :=
  (g.refers s.1 s.2.2).map (fun a => (s.1,s.2.1,a)) ++
    (g.defines s.1 s.2.2).flatMap fun n => (g.naming (bytes n)).flatMap (g.other s.1 (bytes n))

/-- A live section uses a name defined here, or something that refers to this section is itself kept. -/
inductive Facts.Kept (g : Facts K) : Sec K → Prop where
  | used {s n} : n ∈ g.defines s.1 s.2.2 → g.used (bytes n) = true → g.Kept s
  | intact {s t} : t ∈ g.callers s → g.holds t.2.1 t.2.2 = true → g.Kept s
  | through {s t} : t ∈ g.callers s → g.Kept t → g.Kept s

/-- The search asks for these facts. An object that cannot be read has no answer. -/
structure Asks {T : Type} (refs : References T K) (g : Facts K) : Prop where
  defined : ∀ t k a, ∃ o t', refs.defined t k a = ok (o,t') ∧ ∀ v, o = some v → v.val = g.defines k a
  «local» : ∀ t k a, ∃ o t', refs.«local» t k a = ok (o,t') ∧ ∀ v, o = some v → v.val = g.refers k a
  callers : ∀ t k n, ∃ o t', refs.callers t k n = ok (o,t') ∧ ∀ v, o = some v → v.val = g.calls k n

/-- Some object cannot be read. -/
def Missing {T : Type} (refs : References T K) : Prop :=
  ∃ t t' k a n, refs.defined t k a = ok (none,t') ∨ refs.«local» t k a = ok (none,t') ∨ refs.callers t k n = ok (none,t')

private theorem next_some {α : Type} (s : Slice α) (i : Nat) (x : α) (xs : List α) (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some x,⟨s,i + 1⟩) ∧ s.val.drop (i + 1) = xs := by
  have lt : i < s.val.length := by by_contra k; rw [List.drop_eq_nil_of_le (by omega)] at h; cases h
  rw [List.drop_eq_getElem_cons lt,List.cons.injEq] at h
  refine ⟨?_,h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next,lt]
  exact h.1

private theorem next_none {α : Type} (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (none,⟨s,i⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next,Nat.not_lt.mpr (List.drop_eq_nil_iff.mp h)]

variable {T Used Naming Recorded Holds : Type} (cp : core.marker.Copy K) (eq_ : core.cmp.PartialEq K K) (refs : References T K)
  (usedFn : core.ops.function.Fn Used (Slice Std.U8) Bool) (namingFn : core.ops.function.Fn Naming (Slice Std.U8) (Slice K))
  (ownerFn : core.ops.function.Fn Recorded K Std.U32) (holdsFn : core.ops.function.Fn Holds (Std.U32 × Std.Usize) Bool)

/-- The callbacks answer from the same facts. -/
structure Tells (ask : Questions Used Naming Recorded Holds) (g : Facts K) : Prop where
  used : ∀ n, usedFn.call ask.used n = ok (g.used n)
  naming : ∀ n, ∃ s, namingFn.call ask.naming n = ok s ∧ s.val = g.naming n
  owner : ∀ k, ownerFn.call ask.recorded k = ok (g.owner k)
  holds : ∀ o a, holdsFn.call ask.holds (o,a) = ok (g.holds o a)
  same : ∀ a b, eq_.eq a b = ok (decide (a = b))

omit [DecidableEq K] in
private theorem followed (g : Facts K) (h : Holds) (holds : ∀ o a, holdsFn.call h (o,a) = ok (g.holds o a)) (key : K) (owner : Std.U32)
    (s : Slice Std.Usize) (rest : List Std.Usize) : ∀ (i : Nat) (f : Frontier K), s.val.drop i = rest →
    f.pending.val.length + rest.length ≤ Std.Usize.max →
    ∃ b f', Frontier.follow_all_loop cp eq_ holdsFn ⟨s,i⟩ f h key owner = ok (b,f') ∧ f'.remaining = f.remaining ∧
      ((b = true ∧ ∃ a ∈ rest, g.holds owner a = true) ∨
        (b = false ∧ (∀ a ∈ rest, g.holds owner a = false) ∧ f'.pending.val = f.pending.val ++ rest.map fun a => (key,owner,a))) := by
  have unroll (iter : core.slice.iter.Iter Std.Usize) (f : Frontier K) :
      Frontier.follow_all_loop cp eq_ holdsFn iter f h key owner = (do
        let r ← Frontier.follow_all_loop.body cp eq_ holdsFn h key owner iter f
        match r with
        | cont x => Frontier.follow_all_loop cp eq_ holdsFn x.1 x.2 h key owner
        | done r => ok r) := by
    unfold Frontier.follow_all_loop
    rw [loop.eq_def]
    refine congrArg (Frontier.follow_all_loop.body cp eq_ holdsFn h key owner iter f >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  induction rest with
  | nil =>
    intro i f here _
    rw [unroll]
    simp only [Frontier.follow_all_loop.body,next_none s i here,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,_,rfl,rfl,.inr ⟨rfl,by simp,by simp⟩⟩
  | cons a rest ih =>
    intro i f here room
    obtain ⟨go,tail⟩ := next_some s i a rest here
    rw [unroll]
    simp only [Frontier.follow_all_loop.body,go,Frontier.follow,holds,uncurry,bind_ok,bind_tc_ok]
    cases live : g.holds owner a with
    | true =>
      simp only [ite_true,uncurry,bind_ok,bind_tc_ok]
      exact ⟨_,_,rfl,rfl,.inl ⟨rfl,a,by simp,live⟩⟩
    | false =>
      simp only [List.length_cons] at room
      obtain ⟨p,push,added⟩ := Straight.result (alloc.vec.Vec.push_spec f.pending (key,owner,a) (by omega))
      simp only [Bool.false_eq_true,ite_false,push,uncurry,bind_ok,bind_tc_ok]
      obtain ⟨b,f',run,same,post⟩ := ih (i + 1) { f with pending := p } tail (by simp only [added]; simp; omega)
      refine ⟨b,f',run,same,?_⟩
      rcases post with ⟨rfl,c,mem,hit⟩ | ⟨rfl,none_,all⟩
      · exact .inl ⟨rfl,c,by simp [mem],hit⟩
      · refine .inr ⟨rfl,?_,?_⟩
        · intro c mem
          rcases List.mem_cons.mp mem with rfl | mem
          · exact live
          · exact none_ c mem
        · rw [all]; simp [added]

/-- What a step of the search says about the sections `out`. -/
def Followed (refs : References T K) (g : Facts K) (f f' : Frontier K) (out : List (Sec K)) : core.result.Result Bool Incomplete → Prop
  | .Ok true => ∃ s ∈ out, g.holds s.2.1 s.2.2 = true
  | .Ok false => (∀ s ∈ out, g.holds s.2.1 s.2.2 = false) ∧ f'.pending.val = f.pending.val ++ out
  | .Err _ => Missing refs

private theorem named (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (key : K) (term : Slice Std.U8) (s : Slice K) (rest : List K) :
    ∀ (i : Nat) (f : Frontier K) (t : T), s.val.drop i = rest →
    f.pending.val.length + (rest.flatMap (g.other key term)).length ≤ Std.Usize.max →
    ∃ r f' t', Frontier.follow_name_loop cp eq_ refs ownerFn holdsFn ⟨s,i⟩ f t ask.recorded ask.holds key term = ok (r,f',t') ∧
      f'.remaining = f.remaining ∧ Followed refs g f f' (rest.flatMap (g.other key term)) r := by
  have unroll (iter : core.slice.iter.Iter K) (f : Frontier K) (t : T) :
      Frontier.follow_name_loop cp eq_ refs ownerFn holdsFn iter f t ask.recorded ask.holds key term = (do
        let r ← Frontier.follow_name_loop.body cp eq_ refs ownerFn holdsFn ask.recorded ask.holds key term iter f t
        match r with
        | cont x => Frontier.follow_name_loop cp eq_ refs ownerFn holdsFn x.1 x.2.1 x.2.2 ask.recorded ask.holds key term
        | done r => ok r) := by
    unfold Frontier.follow_name_loop
    rw [loop.eq_def]
    refine congrArg (Frontier.follow_name_loop.body cp eq_ refs ownerFn holdsFn ask.recorded ask.holds key term iter f t >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  induction rest with
  | nil =>
    intro i f t here _
    rw [unroll]
    simp only [Frontier.follow_name_loop.body,next_none s i here,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,_,_,rfl,rfl,by simp [Followed]⟩
  | cons k rest ih =>
    intro i f t here room
    obtain ⟨go,tail⟩ := next_some s i k rest here
    rw [List.flatMap_cons,List.length_append] at room
    rw [unroll]
    simp only [Frontier.follow_name_loop.body,go,tells.owner,tells.same,uncurry,bind_ok,bind_tc_ok]
    by_cases skip : g.owner k = core.num.U32.MAX ∨ k = key
    · have out : g.other key term k = [] := by rw [Facts.other,ite_eq_left skip]
      obtain ⟨r,f',t',run,same,post⟩ := ih (i + 1) f t tail (by omega)
      rw [List.flatMap_cons,out,List.nil_append]
      refine ⟨r,f',t',?_,same,post⟩
      by_cases gone : g.owner k = core.num.U32.MAX
      · simp only [gone,ite_true,bind_ok,bind_tc_ok]; exact run
      · have own : k = key := skip.resolve_left gone
        subst own
        simp only [gone,decide_true,ite_true,ite_false,bind_ok,bind_tc_ok]; exact run
    · obtain ⟨gone,own⟩ := not_or.mp skip
      have out : g.other key term k = (g.calls k term).map fun a => (k,g.owner k,a) := by rw [Facts.other,ite_eq_right skip]
      obtain ⟨o,t1,answer,known⟩ := asks.callers t k term
      simp only [gone,own,decide_false,Bool.false_eq_true,ite_false,answer,bind_ok,bind_tc_ok]
      cases o with
      | none =>
        simp only [uncurry,core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.Err (),_,_,rfl,rfl,t,t1,k,0#usize,term,.inr (.inr answer)⟩
      | some v =>
        have calls := known v rfl
        have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v = ok ⟨v,0⟩ := rfl
        rw [out,List.length_map,← calls] at room
        obtain ⟨b,f1,run1,same1,post1⟩ := followed cp eq_ holdsFn g ask.holds tells.holds k (g.owner k) v _ 0 f rfl (by rw [List.drop_zero]; omega)
        simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,Frontier.follow_all,iter,run1,uncurry,bind_ok,bind_tc_ok]
        rw [List.drop_zero] at post1
        rw [List.flatMap_cons,out,← calls]
        rcases post1 with ⟨rfl,a,mem,hit⟩ | ⟨rfl,none_,all⟩
        · simp only [ite_true,bind_ok,bind_tc_ok]
          exact ⟨_,_,_,rfl,same1,(k,g.owner k,a),List.mem_append_left _ (List.mem_map_of_mem mem),hit⟩
        · simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
          obtain ⟨r,f',t',run,same,post⟩ := ih (i + 1) f1 t1 tail (by rw [all,List.length_append,List.length_map]; omega)
          refine ⟨r,f',t',run,same.trans same1,?_⟩
          cases r with
          | Err _ => exact post
          | Ok b => cases b with
            | true => obtain ⟨x,mem,hit⟩ := post; exact ⟨x,List.mem_append_right _ mem,hit⟩
            | false =>
              refine ⟨fun x mem => ?_,by rw [post.2,all,List.append_assoc]⟩
              rcases List.mem_append.mp mem with mem | mem
              · obtain ⟨a,inside,rfl⟩ := List.mem_map.mp mem; exact none_ a inside
              · exact post.1 x mem

omit [DecidableEq K] in
private theorem uses_exact (u : Used) (usedAt : Slice Std.U8 → Bool) (tell : ∀ n, usedFn.call u n = ok (usedAt n))
    (s : Slice (alloc.vec.Vec Std.U8)) : uses_any usedFn s u = ok (s.val.any fun n => usedAt (bytes n)) := by
  have unroll (iter : core.slice.iter.Iter (alloc.vec.Vec Std.U8)) :
      uses_any_loop usedFn iter u = (do
        let r ← uses_any_loop.body usedFn u iter
        match r with
        | cont x => uses_any_loop usedFn x u
        | done r => ok r) := by
    unfold uses_any_loop
    rw [loop.eq_def]
    refine congrArg (uses_any_loop.body usedFn u iter >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  have walk (rest : List (alloc.vec.Vec Std.U8)) : ∀ i, s.val.drop i = rest →
      uses_any_loop usedFn ⟨s,i⟩ u = ok (rest.any fun n => usedAt (bytes n)) := by
    induction rest with
    | nil =>
      intro i here
      rw [unroll]
      simp only [uses_any_loop.body,next_none s i here,uncurry,bind_ok,bind_tc_ok,List.any_nil]
    | cons n rest ih =>
      intro i here
      obtain ⟨go,tail⟩ := next_some s i n rest here
      have hit : usedFn.call u (alloc.vec.Vec.deref n) = ok (usedAt (bytes n)) := tell _
      rw [unroll]
      simp only [uses_any_loop.body,go,hit,uncurry,bind_ok,bind_tc_ok,List.any_cons]
      cases usedAt (bytes n) with
      | true => simp only [ite_true,bind_ok,bind_tc_ok,Bool.true_or]
      | false => simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,Bool.false_or]; exact ih (i + 1) tail
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter s = ok ⟨s,0⟩ := rfl
  simp only [uses_any,iter,bind_ok,bind_tc_ok]
  exact walk _ 0 rfl

private theorem spread (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (key : K) (s : Slice (alloc.vec.Vec Std.U8)) (rest : List (alloc.vec.Vec Std.U8)) :
    ∀ (i : Nat) (f : Frontier K) (t : T), s.val.drop i = rest →
    f.pending.val.length + (rest.flatMap fun n => (g.naming (bytes n)).flatMap (g.other key (bytes n))).length ≤ Std.Usize.max →
    ∃ r f' t', Frontier.expand_loop cp eq_ refs namingFn ownerFn holdsFn ⟨s,i⟩ f t ask.naming ask.recorded ask.holds key = ok (r,f',t') ∧
      f'.remaining = f.remaining ∧ Followed refs g f f' (rest.flatMap fun n => (g.naming (bytes n)).flatMap (g.other key (bytes n))) r := by
  have unroll (iter : core.slice.iter.Iter (alloc.vec.Vec Std.U8)) (f : Frontier K) (t : T) :
      Frontier.expand_loop cp eq_ refs namingFn ownerFn holdsFn iter f t ask.naming ask.recorded ask.holds key = (do
        let r ← Frontier.expand_loop.body cp eq_ refs namingFn ownerFn holdsFn ask.naming ask.recorded ask.holds key iter f t
        match r with
        | cont x => Frontier.expand_loop cp eq_ refs namingFn ownerFn holdsFn x.1 x.2.1 x.2.2 ask.naming ask.recorded ask.holds key
        | done r => ok r) := by
    unfold Frontier.expand_loop
    rw [loop.eq_def]
    refine congrArg (Frontier.expand_loop.body cp eq_ refs namingFn ownerFn holdsFn ask.naming ask.recorded ask.holds key iter f t >>= ·)
      (funext fun r => ?_)
    cases r <;> rfl
  induction rest with
  | nil =>
    intro i f t here _
    rw [unroll]
    simp only [Frontier.expand_loop.body,next_none s i here,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,_,_,rfl,rfl,by simp [Followed]⟩
  | cons n rest ih =>
    intro i f t here room
    obtain ⟨go,tail⟩ := next_some s i n rest here
    rw [List.flatMap_cons,List.length_append] at room
    obtain ⟨others,find,which⟩ := tells.naming (bytes n)
    have find : namingFn.call ask.naming (alloc.vec.Vec.deref n) = ok others := find
    have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter others = ok ⟨others,0⟩ := rfl
    obtain ⟨r1,f1,t1,run1,same1,post1⟩ := named cp eq_ refs usedFn namingFn ownerFn holdsFn g asks ask tells key (bytes n) others
      _ 0 f t rfl (by rw [List.drop_zero,which]; omega)
    rw [List.drop_zero,which] at post1
    have run1 : Frontier.follow_name_loop cp eq_ refs ownerFn holdsFn ⟨others,0⟩ f t ask.recorded ask.holds key (alloc.vec.Vec.deref n) =
      ok (r1,f1,t1) := run1
    rw [unroll]
    simp only [Frontier.expand_loop.body,go,find,Frontier.follow_name,iter,run1,uncurry,bind_ok,bind_tc_ok]
    rw [List.flatMap_cons]
    cases r1 with
    | Err _ =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      exact ⟨.Err (),_,_,rfl,same1,post1⟩
    | Ok b =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      cases b with
      | true =>
        simp only [ite_true,bind_ok,bind_tc_ok]
        obtain ⟨x,mem,hit⟩ := post1
        exact ⟨.Ok true,_,_,rfl,same1,x,List.mem_append_left _ mem,hit⟩
      | false =>
        obtain ⟨none_,all⟩ := post1
        simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
        obtain ⟨r,f',t',run,same,post⟩ := ih (i + 1) f1 t1 tail (by rw [all,List.length_append]; omega)
        refine ⟨r,f',t',run,same.trans same1,?_⟩
        cases r with
        | Err _ => exact post
        | Ok b => cases b with
          | true => obtain ⟨x,mem,hit⟩ := post; exact ⟨x,List.mem_append_right _ mem,hit⟩
          | false =>
            refine ⟨fun x mem => ?_,by rw [post.2,all,List.append_assoc]⟩
            rcases List.mem_append.mp mem with mem | mem
            · exact none_ x mem
            · exact post.1 x mem

/-- One section is looked at: it is kept, or its callers are all pending, or an object is missing. -/
private theorem expanded (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (f : Frontier K) (s : Sec K) (t : T)
    (room : f.pending.val.length + (g.callers s).length ≤ Std.Usize.max) :
    ∃ r f' t', Frontier.expand cp eq_ refs usedFn namingFn ownerFn holdsFn f s t ask = ok (r,f',t') ∧ f'.remaining = f.remaining ∧
      match r with
      | .Ok true => g.Kept s
      | .Ok false => (∀ n ∈ g.defines s.1 s.2.2, g.used (bytes n) = false) ∧ (∀ c ∈ g.callers s, g.holds c.2.1 c.2.2 = false) ∧
          f'.pending.val = f.pending.val ++ g.callers s
      | .Err _ => Missing refs := by
  obtain ⟨key,owner,a⟩ := s
  rw [Facts.callers,List.length_append,List.length_map] at room
  obtain ⟨o,t1,answer,known⟩ := asks.defined t key a
  simp only [Frontier.expand,answer,uncurry,bind_ok,bind_tc_ok]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.Err (),_,_,rfl,rfl,t,t1,key,a,.from [] (by simp),.inl answer⟩
  | some v =>
  have defines : v.val = g.defines key a := known v rfl
  have view : (alloc.vec.Vec.deref v).val = v.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  have scan := uses_exact usedFn ask.used g.used tells.used (alloc.vec.Vec.deref v)
  rw [view,defines] at scan
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,scan,bind_ok,bind_tc_ok]
  cases live : (g.defines key a).any fun n => g.used (bytes n) with
  | true =>
    simp only [ite_true]
    obtain ⟨n,mem,hit⟩ := List.any_eq_true.mp live
    exact ⟨.Ok true,_,_,rfl,rfl,.used mem hit⟩
  | false =>
  have idle : ∀ n ∈ g.defines key a, g.used (bytes n) = false := by
    intro n mem
    have := List.any_eq_false.mp live n mem
    simpa using this
  obtain ⟨o,t2,answer2,known2⟩ := asks.«local» t1 key a
  simp only [Bool.false_eq_true,ite_false,answer2,uncurry,bind_ok,bind_tc_ok]
  cases o with
  | none =>
    simp only [bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    exact ⟨.Err (),_,_,rfl,rfl,t1,t2,key,a,.from [] (by simp),.inr (.inl answer2)⟩
  | some w =>
  have refers : w.val = g.refers key a := known2 w rfl
  have iter : SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter w = ok ⟨w,0⟩ := rfl
  obtain ⟨b,f1,run1,same1,post1⟩ := followed cp eq_ holdsFn g ask.holds tells.holds key owner w _ 0 f rfl
    (by rw [List.drop_zero,refers]; dsimp only at room; omega)
  rw [List.drop_zero,refers] at post1
  simp only [Frontier.follow_all,iter,run1,uncurry,bind_ok,bind_tc_ok]
  rcases post1 with ⟨rfl,c,mem,hit⟩ | ⟨rfl,none_,all⟩
  · simp only [ite_true]
    refine ⟨.Ok true,_,_,rfl,same1,.intact (t := (key,owner,c)) ?_ hit⟩
    exact List.mem_append_left _ (List.mem_map_of_mem mem)
  have start : alloc.vec.IntoIteratorSharedVec.into_iter v = ok ⟨alloc.vec.Vec.deref v,0⟩ := rfl
  simp only [Bool.false_eq_true,ite_false,start,bind_ok,bind_tc_ok]
  obtain ⟨r,f',t',run,same,post⟩ := spread cp eq_ refs usedFn namingFn ownerFn holdsFn g asks ask tells key (alloc.vec.Vec.deref v)
    _ 0 f1 t2 rfl (by rw [List.drop_zero,view,defines,all,List.length_append,List.length_map]; dsimp only at room; omega)
  rw [List.drop_zero,view,defines] at post
  refine ⟨r,f',t',run,same.trans same1,?_⟩
  cases r with
  | Err _ => exact post
  | Ok b => cases b with
    | true =>
      obtain ⟨x,mem,hit⟩ := post
      exact .intact (List.mem_append_right _ mem) hit
    | false =>
      refine ⟨idle,fun x mem => ?_,by rw [post.2,all,Facts.callers,List.append_assoc]⟩
      rcases List.mem_append.mp mem with mem | mem
      · obtain ⟨c,inside,rfl⟩ := List.mem_map.mp mem; exact none_ c inside
      · exact post.1 x mem

/-- What tells a section apart: its object's owner and its index. -/
def pair (s : Sec K) : Std.U32 × Std.Usize := s.2

/-- The first visit to a section answers yes and is remembered. -/
def Remembers {F : Type} (firstFn : core.ops.function.FnMut F (Std.U32 × Std.Usize) Bool) (seen : F → List (Std.U32 × Std.Usize)) : Prop :=
  ∀ f p, ∃ f', firstFn.call_mut f p = ok (decide (p ∉ seen f),f') ∧ ∀ q, q ∈ seen f' ↔ q = p ∨ q ∈ seen f

variable {F : Type} (firstFn : core.ops.function.FnMut F (Std.U32 × Std.Usize) Bool) (seen : F → List (Std.U32 × Std.Usize))

omit [DecidableEq K] in
/-- The next section is the last pending one that was not visited. One that was visited does not use up the budget. -/
theorem next_exact (first : Remembers firstFn seen) (stack : List (Sec K)) : ∀ (f : Frontier K) (m : F), f.pending.val = stack.reverse →
    ∃ r f' m', Frontier.next cp eq_ firstFn f m = ok (r,f',m') ∧ match r with
      | .Ok none => (∀ s ∈ stack, pair s ∈ seen m) ∧ (∀ q, q ∈ seen m' ↔ q ∈ seen m) ∧ f'.pending.val = []
      | .Ok (some s) => ∃ old rest, stack = old ++ s :: rest ∧ (∀ x ∈ old, pair x ∈ seen m) ∧ pair s ∉ seen m ∧
          (∀ q, q ∈ seen m' ↔ q = pair s ∨ q ∈ seen m) ∧ f'.pending.val = rest.reverse ∧ f'.remaining.val + 1 = f.remaining.val
      | .Err _ => f.remaining.val = 0 ∧ ∃ s ∈ stack, pair s ∉ seen m := by
  have unroll (f : Frontier K) (m : F) : Frontier.next_loop firstFn f m = (do
      let r ← Frontier.next_loop.body firstFn f m
      match r with
      | cont x => Frontier.next_loop firstFn x.1 x.2
      | done r => ok r) := by
    unfold Frontier.next_loop
    rw [loop.eq_def]
    refine congrArg (Frontier.next_loop.body firstFn f m >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  induction stack with
  | nil =>
    intro f m here
    have empty : alloc.vec.Vec.pop f.pending = ok (none,f.pending) := alloc.vec.Vec.pop_empty _ (by simpa using here)
    simp only [Frontier.next]
    rw [unroll]
    simp only [Frontier.next_loop.body,empty,uncurry,bind_ok,bind_tc_ok]
    exact ⟨_,_,_,rfl,by simp,by simp,by simpa using here⟩
  | cons s stack ih =>
    intro f m here
    obtain ⟨v,pop,left⟩ : ∃ v, alloc.vec.Vec.pop f.pending = ok (some s,v) ∧ v.val = stack.reverse := by
      obtain ⟨⟨o,v⟩,run,last,init⟩ := Straight.result (alloc.vec.Vec.pop_spec f.pending)
      dsimp only at last init
      rw [here,List.reverse_cons] at last init
      rw [List.getLast?_concat] at last
      rw [List.dropLast_concat] at init
      exact ⟨v,by rw [run,last],init⟩
    obtain ⟨m1,ask,after⟩ := first m (pair s)
    have ask : firstFn.call_mut m (s.2.1,s.2.2) = ok (decide (pair s ∉ seen m),m1) := ask
    simp only [Frontier.next]
    rw [unroll]
    simp only [Frontier.next_loop.body,pop,ask,uncurry,bind_ok,bind_tc_ok]
    by_cases old : pair s ∈ seen m
    · simp only [old,not_true,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
      obtain ⟨r,f',m',run,post⟩ := ih { f with pending := v } m1 left
      simp only [Frontier.next] at run
      have same : ∀ q, q ∈ seen m1 ↔ q ∈ seen m := fun q => (after q).trans ⟨fun h => h.elim (fun e => e ▸ old) id,.inr⟩
      refine ⟨r,f',m',run,?_⟩
      cases r with
      | Err _ => obtain ⟨z,x,mem,new⟩ := post; exact ⟨z,x,by simp [mem],fun h => new ((same _).mpr h)⟩
      | Ok o => cases o with
        | none =>
          refine ⟨fun x mem => ?_,fun q => (post.2.1 q).trans (same q),post.2.2⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact old
          · exact (same _).mp (post.1 x mem)
        | some x =>
          obtain ⟨a,b,shape,was,new,now,rest,count⟩ := post
          refine ⟨s :: a,b,by rw [shape]; rfl,fun y mem => ?_,fun h => new ((same _).mpr h),fun q => (now q).trans (or_congr Iff.rfl (same q)),rest,count⟩
          rcases List.mem_cons.mp mem with rfl | mem
          · exact old
          · exact (same _).mp (was y mem)
    · simp only [old,not_false_eq_true,decide_true,ite_true,lift,bind_ok,bind_tc_ok]
      have less := Std.U16.checked_sub_bv_spec f.remaining 1#u16
      cases sub : U16.checked_sub f.remaining 1#u16 with
      | none =>
        rw [sub] at less
        have less : f.remaining.val < 1 := less
        simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
        exact ⟨.Err (),_,_,rfl,by omega,s,by simp,old⟩
      | some left_ =>
        rw [sub] at less
        have val : f.remaining.val = left_.val + 1 := by have := less.2.1; scalar_tac
        simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
        exact ⟨.Ok (some s),_,_,rfl,[],stack,rfl,by simp,old,after,left,val.symm⟩

/-- `t` is found by going backwards from `s`. -/
def Facts.Reaches (g : Facts K) (s t : Sec K) : Prop := Relation.ReflTransGen (fun a b => b ∈ g.callers a) s t

/-- The key is that of the owner, and the object has a record. -/
def Facts.Own (g : Facts K) (s : Sec K) : Prop := s.2.1 = g.owner s.1 ∧ g.owner s.1 ≠ core.num.U32.MAX

/-- The search can meet this object: it has the start, or is listed for some name. -/
def Facts.Met (g : Facts K) (start : Sec K) (k : K) : Prop := k = start.1 ∨ ∃ n, k ∈ g.naming n

/-- The owner tells apart the objects that the search can meet. It need not do so for every key: Bald has two spellings of
the path of a codegen unit, and one owner for both. -/
def Facts.Apart (g : Facts K) (start : Sec K) : Prop :=
  ∀ a b, g.Met start a → g.Met start b → g.owner a = g.owner b → g.owner a ≠ core.num.U32.MAX → a = b

private theorem met_reach (g : Facts K) (start c : Sec K) (reach : g.Reaches start c) : g.Met start c.1 := by
  induction reach with
  | refl => exact .inl rfl
  | tail _ mem ih =>
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; exact ih
    · obtain ⟨n,_,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨k,listed,mem⟩ := List.mem_flatMap.mp mem
      unfold Facts.other at mem
      split at mem
      · cases mem
      · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
        exact .inr ⟨_,listed⟩

private theorem own_caller (g : Facts K) (s c : Sec K) (own : g.Own s) (mem : c ∈ g.callers s) : g.Own c := by
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem; exact own
  · obtain ⟨n,_,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨k,_,mem⟩ := List.mem_flatMap.mp mem
    unfold Facts.other at mem
    split at mem
    · cases mem
    · rename_i h
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
      exact ⟨rfl,fun e => h (.inl e)⟩

private theorem own_reach (g : Facts K) (s c : Sec K) (own : g.Own s) (reach : g.Reaches s c) : g.Own c := by
  induction reach with
  | refl => exact own
  | tail _ mem ih => exact own_caller g _ _ ih mem

private theorem kept_reach (g : Facts K) (s c : Sec K) (reach : g.Reaches s c) (kept : g.Kept c) : g.Kept s := by
  induction reach using Relation.ReflTransGen.head_induction_on with
  | refl => exact kept
  | head mem _ ih => exact .through mem ih

/-- What the search has established. -/
structure Search (g : Facts K) (start : Sec K) (most : Nat) (pending done : List (Sec K)) : Prop where
  once : (done.map pair).Nodup
  found : ∀ s ∈ pending ++ done, g.Reaches start s
  idle : ∀ s ∈ done, (∀ n ∈ g.defines s.1 s.2.2, g.used (bytes n) = false) ∧ ∀ c ∈ g.callers s, g.holds c.2.1 c.2.2 = false
  next : ∀ s ∈ done, ∀ c ∈ g.callers s, pair c ∈ (pending ++ done).map pair
  start : pair start ∈ (pending ++ done).map pair
  small : pending.length ≤ 1 + done.length * most

/-- Without pending sections, nothing that was found is kept. -/
private theorem finished (g : Facts K) (start : Sec K) (most : Nat) (pending done : List (Sec K)) (search : Search g start most pending done)
    (own : g.Own start) (tell : g.Apart start)
    (all : ∀ s ∈ pending, pair s ∈ done.map pair) : ¬ g.Kept start := by
  have settle (p : Std.U32 × Std.Usize) (mem : p ∈ (pending ++ done).map pair) : p ∈ done.map pair := by
    obtain ⟨s,inside,rfl⟩ := List.mem_map.mp mem
    rcases List.mem_append.mp inside with mem | mem
    · exact all s mem
    · exact List.mem_map_of_mem mem
  have visited (s : Sec K) (reach : g.Reaches start s) (mem : pair s ∈ done.map pair) : s ∈ done := by
    obtain ⟨x,mem,e⟩ := List.mem_map.mp mem
    have reachX := search.found x (List.mem_append_right _ mem)
    have ownX := own_reach g start x own reachX
    have own := own_reach g start s own reach
    have e : x.2 = s.2 := e
    have key : x.1 = s.1 := tell _ _ (met_reach g start x reachX) (met_reach g start s reach) (by rw [← ownX.1,← own.1,e]) ownX.2
    have : x = s := Prod.ext key e
    exact this ▸ mem
  have dead (s : Sec K) (kept : g.Kept s) : s ∈ done → False := by
    induction kept with
    | used mem hit => intro inside; rw [(search.idle _ inside).1 _ mem] at hit; cases hit
    | intact mem hit => intro inside; rw [(search.idle _ inside).2 _ mem] at hit; cases hit
    | through mem _ ih =>
      intro inside
      exact ih (visited _ ((search.found _ (List.mem_append_right _ inside)).tail mem) (settle _ (search.next _ inside _ mem)))
  exact fun kept => dead start kept (visited start .refl (settle _ search.start))

/-- What the walk may answer about `start`. It gives up only if an object cannot be read, or at the 257th section. -/
def Answers (refs : References T K) (g : Facts K) (start : Sec K) : core.result.Result Bool Incomplete → Prop
  | .Ok b => b = true ↔ g.Kept start
  | .Err _ => Missing refs ∨ ∃ l : List (Sec K), l.length = 257 ∧ (l.map pair).Nodup ∧ ∀ s ∈ l, g.Reaches start s

private theorem walked (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (first : Remembers firstFn seen) (start : Sec K) (own : g.Own start)
    (tell : g.Apart start) (most : Nat) (few : ∀ s, (g.callers s).length ≤ most)
    (fits : 1 + 256 * most ≤ Std.Usize.max) (n : Nat) :
    ∀ (f : Frontier K) (t : T) (m : F) (done : List (Sec K)), f.remaining.val = n → done.length + n = 256 →
      (∀ q, q ∈ seen m ↔ q ∈ done.map pair) → Search g start most f.pending.val done →
      ∃ r t', walk_loop cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn t ask m f = ok (r,t') ∧ Answers refs g start r := by
  have unroll (f : Frontier K) (t : T) (m : F) :
      walk_loop cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn t ask m f = (do
        let r ← walk_loop.body cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn ask t m f
        match r with
        | cont x => walk_loop cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn x.1 ask x.2.1 x.2.2
        | done r => ok r) := by
    unfold walk_loop
    rw [loop.eq_def]
    refine congrArg (walk_loop.body cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn ask t m f >>= ·) (funext fun r => ?_)
    cases r <;> rfl
  induction n with
  | zero | succ n ih =>
    intro f t m done budget count known search
    obtain ⟨r,f1,m1,run,post⟩ := next_exact cp eq_ firstFn seen first f.pending.val.reverse f m (by simp)
    rw [unroll]
    simp only [walk_loop.body,run,uncurry,bind_ok,bind_tc_ok]
    cases r with
    | Err _ =>
      obtain ⟨zero,s,mem,new⟩ := post
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine ⟨.Err (),_,rfl,.inr ⟨s :: done,by simp; omega,?_,fun x mem' => ?_⟩⟩
      · rw [List.map_cons,List.nodup_cons]
        exact ⟨fun h => new ((known _).mpr h),search.once⟩
      · rcases List.mem_cons.mp mem' with rfl | mem'
        · exact search.found _ (List.mem_append_left _ (List.mem_reverse.mp mem))
        · exact search.found x (List.mem_append_right _ mem')
    | Ok o => cases o with
      | none =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
        refine ⟨.Ok false,_,rfl,by simp,fun kept => ?_⟩
        exact (finished g start most _ done search own tell (fun s mem => (known _).mp (post.1 s (List.mem_reverse.mpr mem))) kept).elim
      | some s =>
        obtain ⟨old,rest,shape,was,new,now,left,less⟩ := post
        first
        | omega
        | have order : f.pending.val = rest.reverse ++ s :: old.reverse := by
            have := congrArg List.reverse shape
            simpa using this
          have reach : g.Reaches start s := search.found s (by rw [order]; simp)
          have size : f.pending.val.length = rest.length + 1 + old.length := by rw [order]; simp; omega
          have limit := search.small
          have grow : done.length * most ≤ 255 * most := Nat.mul_le_mul_right _ (by omega)
          have one := few s
          obtain ⟨r2,f2,t2,run2,same2,post2⟩ := expanded cp eq_ refs usedFn namingFn ownerFn holdsFn g asks ask tells f1 s t
            (by rw [left,List.length_reverse]; omega)
          simp only [core.result.Result.Insts.CoreOpsTry.branch,run2,uncurry,bind_ok,bind_tc_ok]
          cases r2 with
          | Err _ =>
            simp only [bind_ok,bind_tc_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
            exact ⟨.Err (),_,rfl,.inl post2⟩
          | Ok b => cases b with
            | true =>
              simp only [ite_true,bind_ok,bind_tc_ok]
              exact ⟨.Ok true,_,rfl,fun _ => kept_reach g start s reach post2,fun _ => rfl⟩
            | false =>
              obtain ⟨idle,none_,all⟩ := post2
              simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok]
              rw [left] at all
              have wider : ∀ p ∈ (f.pending.val ++ done).map pair, p ∈ (f2.pending.val ++ s :: done).map pair := by
                intro p mem
                obtain ⟨x,mem,rfl⟩ := List.mem_map.mp mem
                rw [order] at mem
                rw [all]
                simp only [List.map_append,List.map_cons,List.map_reverse,List.mem_append,List.mem_cons,List.mem_reverse] at mem ⊢
                rcases mem with (mem | e | mem) | mem
                · exact .inl (.inl mem)
                · exact .inr (.inl e)
                · obtain ⟨y,inside,e⟩ := List.mem_map.mp mem
                  exact .inr (.inr ((known _).mp (e ▸ was y inside)))
                · exact .inr (.inr mem)
              refine ih f2 t2 m1 (s :: done) (by rw [same2]; omega) (by simp; omega) (fun q => ?_) ⟨?_,?_,?_,?_,wider _ search.start,?_⟩
              · rw [now,known,List.map_cons,List.mem_cons]
              · rw [List.map_cons,List.nodup_cons]
                exact ⟨fun h => new ((known _).mpr h),search.once⟩
              · intro x mem
                rw [all] at mem
                simp only [List.mem_append,List.mem_cons,List.mem_reverse] at mem
                rcases mem with (mem | mem) | rfl | mem
                · exact search.found x (by rw [order]; simp [mem])
                · exact reach.tail mem
                · exact reach
                · exact search.found x (List.mem_append_right _ mem)
              · intro x mem
                rcases List.mem_cons.mp mem with rfl | mem
                · exact ⟨idle,none_⟩
                · exact search.idle x mem
              · intro x mem c inside
                rcases List.mem_cons.mp mem with rfl | mem
                · exact List.mem_map_of_mem (List.mem_append_left _ (by rw [all]; exact List.mem_append_right _ inside))
                · exact wider _ (search.next x mem c inside)
              · rw [all,List.length_append,List.length_reverse,List.length_cons,Nat.succ_mul]; omega

/-- A section with a broken chain counts as kept exactly if it is. The search ends for any graph, and `most` bounds how
many sections refer to one, so that the pending ones fit in memory. -/
theorem walk_exact (g : Facts K) (asks : Asks refs g) (ask : Questions Used Naming Recorded Holds)
    (tells : Tells eq_ usedFn namingFn ownerFn holdsFn ask g) (first : Remembers firstFn seen) (start : Sec K) (own : g.Own start)
    (tell : g.Apart start) (most : Nat) (few : ∀ s, (g.callers s).length ≤ most)
    (fits : 1 + 256 * most ≤ Std.Usize.max) (t : T) (m : F) (fresh : seen m = []) :
    ∃ r t', walk cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn start t ask m = ok (r,t') ∧ Answers refs g start r := by
  obtain ⟨f,made,alone,budget⟩ : ∃ f, Frontier.new cp eq_ start = ok f ∧ f.pending.val = [start] ∧ f.remaining.val = 256 := by
    simp only [Frontier.new,lift,bind_ok,bind_tc_ok]
    have single : (Array.make 1#usize [start]).to_slice.val = (Array.make 1#usize [start]).val := by simp [Array.to_slice]
    exact ⟨_,rfl,by simp only [alloc.slice.Slice.into_vec]; exact single.trans rfl,rfl⟩
  simp only [walk,made,bind_ok,bind_tc_ok]
  refine walked cp eq_ refs usedFn namingFn ownerFn holdsFn firstFn seen g asks ask tells first start own tell most few fits 256 f t m []
    budget rfl (by simp [fresh]) ⟨by simp,?_,by simp,by simp,by simp [alone],by simp [alone]⟩
  intro s mem
  rw [alone] at mem
  simp only [List.append_nil,List.mem_singleton] at mem
  exact mem ▸ .refl

#print axioms next_exact
#print axioms walk_exact
end bald_elf_replace_imports_kept.rescue
