import PeImageRelocations
import FieldPlace
import IteratorStream

/-! **Which sections are written.** `object_jobs` goes through what the image keeps of an object, once each and in order, and hands on the place of each section
that has bytes in the file. `concat` joins the lists that the workers made. See clanker-docs/pe-link-claim.md. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations
open ParseRun (tested)
namespace SectionLoop
universe u v
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {A : Type u} {B : Type v} {x : Result A} {f : A → Result B} {y : B} (h : Std.bind x f = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem ok_inj {α : Type u} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem loop_ok {α : Type u} {β : Type v} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | .cont z => loop body z = ok y | .done w => w = y := by
  rw [loop.eq_1] at h
  obtain ⟨c,hc,h⟩ := bound h
  refine ⟨c,hc,?_⟩
  cases c with
  | cont => exact h
  | done => exact ok_inj h

/-- `one` for each item in turn, from state `s` to `t`. -/
inductive Through {X : Type} {S : Type u} (one : X → S → S → Prop) : List X → S → S → Prop
  | nil {s} : Through one [] s s
  | cons {x xs s t r} (first : one x s t) (rest : Through one xs t r) : Through one (x::xs) s r

/-- A loop over an iterator, for any body that does one item or gives up. So the proof doesn't name what else the body gets. -/
theorem loop_through {R : Type v} {X E : Type} {S : Type u} {body : R × S → Result (ControlFlow (R × S) (Option (core.result.Result Unit E)))} {one : X → S → S → Prop}
    {ahead : R → List X → Prop} (last : ∀ {i s c}, ahead i [] → body (i,s) = ok c → c = .done none)
    (turn : ∀ {i x xs s c}, ahead i (x::xs) → body (i,s) = ok c →
      (∃ i' t, c = .cont (i',t) ∧ ahead i' xs ∧ one x s t) ∨ ∃ e, c = .done (some (.Err e))) :
    ∀ (xs : List X) {i s r}, ahead i xs → loop body (i,s) = ok r → (∃ e, r = some (.Err e)) ∨ r = none ∧ ∃ t, Through one xs s t := by
  intro xs
  induction xs with
  | nil =>
    intro i s r here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    cases last here run
    exact .inr ⟨rest.symm,s,.nil⟩
  | cons x xs ih =>
    intro i s r here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    rcases turn here run with ⟨i',t,rfl,left_,did⟩ | ⟨e,rfl⟩
    · rcases ih left_ rest with h | ⟨h,q,all⟩
      · exact .inl h
      · exact .inr ⟨h,q,.cons did all⟩
    · exact .inl ⟨e,rest.symm⟩

abbrev Pair := Std.Usize × bald_pe_write_plan.Placement

/-- What the loop does with a section that the image keeps, given where it goes. -/
def One {T : Type u} (each : core.ops.function.FnMut T relocations.SectionJob (core.result.Result Unit anyhow.Error)) (oi : Std.Usize) (object : bald_coff.CoffObject)
    (p : bald_pe_write_prepare.Prepared) (len : Std.Usize) (x : Pair) (s t : T) : Prop :=
  relocations.section_job oi x.1 object x.2 p len = ok (.Ok none) ∧ t = s ∨
    ∃ j, relocations.section_job oi x.1 object x.2 p len = ok (.Ok (some j)) ∧ each.call_mut s j = ok (.Ok (),t)

/-- The caller gets these jobs, one after the other, and takes them all. -/
abbrev Taken {T : Type u} (each : core.ops.function.FnMut T relocations.SectionJob (core.result.Result Unit anyhow.Error)) : List relocations.SectionJob → T → T → Prop :=
  Through fun j s t => each.call_mut s j = ok (.Ok (),t)

/-- A section that isn't written: the image doesn't keep it, or an equal one is there for it, or it has no bytes, or none in the file. -/
def Skipped (p : bald_pe_write_prepare.Prepared) (object : bald_coff.CoffObject) (x : Pair) : Prop :=
  bald_pe_write_plan.Placement.dropped x.2 = ok true ∨ x.2.folded = true ∨
    (∃ rows row data, bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok rows ∧
      Slice.index_usize rows x.1 = ok row ∧ bald_coff.CoffObject.section_data object row = ok data ∧ data.val = []) ∨
    ∃ sec, p.outsecs.val[x.2.out.val]? = some sec ∧ sec.has_raw = false

/-- The jobs of an object: each is for a section that the image keeps, and no section with bytes in the file is left out. -/
structure Jobs (p : bald_pe_write_prepare.Prepared) (object : bald_coff.CoffObject) (oi len : Std.Usize) (pairs : List Pair) (js : List relocations.SectionJob) : Prop where
  each : ∀ j ∈ js, ∃ x ∈ pairs, FieldPlace.Placed p object oi x.1 x.2 len.val j
  all : ∀ x ∈ pairs, Skipped p object x ∨ ∃ j ∈ js, FieldPlace.Placed p object oi x.1 x.2 len.val j
  /-- In the order of the sections, and one for each at most. -/
  order : ∃ ys : List Pair, ys.Sublist pairs ∧ List.Forall₂ (fun x j => FieldPlace.Placed p object oi x.1 x.2 len.val j) ys js

private theorem through_jobs {T : Type u} {each : core.ops.function.FnMut T relocations.SectionJob (core.result.Result Unit anyhow.Error)} {oi len : Std.Usize}
    {object : bald_coff.CoffObject} {p : bald_pe_write_prepare.Prepared} {pairs : List Pair} {s t : T} (h : Through (One each oi object p len) pairs s t) :
    ∃ js, Taken each js s t ∧ Jobs p object oi len pairs js := by
  induction h with
  | nil => exact ⟨[],.nil,by simp,by simp,[],.slnil,.nil⟩
  | @cons x xs s t r first _ ih =>
    obtain ⟨js,taken,every,all,ys,sub,order⟩ := ih
    rcases first with ⟨none_,rfl⟩ | ⟨j,job,call⟩
    · refine ⟨js,taken,fun j mem => ?_,fun y mem => ?_,ys,sub.cons _,order⟩
      · obtain ⟨y,hy,h⟩ := every j mem; exact ⟨y,.tail _ hy,h⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl (FieldPlace.job_none none_)
        · exact all y mem
    · have placed := FieldPlace.job_placed job
      refine ⟨j::js,.cons call taken,fun k mem => ?_,fun y mem => ?_,x::ys,sub.cons_cons _,.cons placed order⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨x,.head _,placed⟩
        · obtain ⟨y,hy,h⟩ := every k mem; exact ⟨y,.tail _ hy,h⟩
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact .inr ⟨j,.head _,placed⟩
        · rcases all y mem with h | ⟨k,hk,h⟩
          · exact .inl h
          · exact .inr ⟨k,.tail _ hk,h⟩

/-- The next of the sections that the image keeps. -/
def keptNext := core.iter.adapters.filter.Filter.next
  (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
    (core.iter.traits.iterator.IteratorFlatMap
      (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter (Std.U64 × Std.U32)))
      (core.iter.traits.collect.IntoIterator.Blanket
        (core.iter.traits.iterator.IteratorMap
          (core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator
            bald_pe_placements.Slots.sections.closure.closure.Insts.CoreOpsFunctionFnMutTupleShared2U64OptionU64)
          bald_pe_placements.Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize))
      bald_pe_placements.Slots.sections.closure.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared1PairU64U32MapSuccessorsU64closureclosure_2)
    (core.iter.traits.iterator.IteratorSliceIter bald_pe_write_plan.Placement))
  bald_pe_placements.Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool

private theorem stopped {A : Type} {e : anyhow.Error} {a : A}
    (run : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual A (core.convert.FromSame anyhow.Error) (.Err e) = ok (.Ok a)) : False := by
  obtain ⟨_,_,run⟩ := bound run
  cases ok_inj run

/-- A failure ends the loop. -/
private theorem quits {R : Type v} {T : Type u} {e : anyhow.Error} {c : ControlFlow (R × T) (Option (core.result.Result Unit anyhow.Error))}
    (run : (do
      let r ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) (.Err e)
      ok (ControlFlow.done (some r))) = ok c) : ∃ e, c = .done (some (.Err e)) := by
  obtain ⟨r,made,run⟩ := bound run
  obtain ⟨_,_,made⟩ := bound made
  cases ok_inj made
  cases ok_inj run
  exact ⟨_,rfl⟩

/-- **Each section of an object that has bytes in the file is written once,** at its place, and nothing else is. `pairs` is what the image keeps of the object. -/
theorem jobs_visited {T : Type u} {each : core.ops.function.FnMut T relocations.SectionJob (core.result.Result Unit anyhow.Error)} {oi len : Std.Usize}
    {object : bald_coff.CoffObject} {p : bald_pe_write_prepare.Prepared} {s : T} {pairs : List Pair}
    (kept : ∀ pl, p.placements.val[oi.val]? = some pl → ∃ it, bald_pe_placements.Placements.kept pl = ok it ∧ IteratorStream.Reads keptNext it pairs)
    (run : relocations.object_jobs each oi object p len s = ok (.Ok ())) :
    ∃ js t, Taken each js s t ∧ Jobs p object oi len pairs js := by
  unfold relocations.object_jobs at run
  obtain ⟨o,got,run⟩ := bound run
  obtain ⟨r,named,run⟩ := bound run
  obtain ⟨cf,tried,run⟩ := bound run
  cases o with
  | none => cases ok_inj named; cases ok_inj tried; exact (stopped run).elim
  | some pl =>
  cases ok_inj named; cases ok_inj tried
  have here : p.placements.val[oi.val]? = some pl := by
    have : some pl = (alloc.vec.Vec.deref p.placements)[oi]? := (ok_inj got).symm
    rw [this]; change _ = (alloc.vec.Vec.deref p.placements).val[oi.val]?
    simp [alloc.vec.Vec.deref]
  obtain ⟨it,same,reads⟩ := kept pl here
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  obtain ⟨_,run⟩ | ⟨_,run⟩ := tested run
  · iterate 5 obtain ⟨_,_,run⟩ := bound run
    cases ok_inj run
  obtain ⟨it',same',run⟩ := bound run
  cases ok_inj (same.symm.trans same')
  obtain ⟨o,loop_,run⟩ := bound run
  unfold relocations.object_jobs_loop at loop_
  have h := loop_through (one := One each oi object p len) (ahead := fun i xs => IteratorStream.Reads keptNext i xs)
    (by
      intro i s c here run
      cases here with
      | nil stop =>
        dsimp only at run
        unfold relocations.object_jobs_loop.body at run
        obtain ⟨x,next,run⟩ := bound run
        cases ok_inj ((show keptNext i = ok x from next).symm.trans stop)
        exact (ok_inj run).symm)
    (by
      intro i x xs s c here run
      cases here with
      | cons step left_ =>
        dsimp only at run
        unfold relocations.object_jobs_loop.body at run
        obtain ⟨y,next,run⟩ := bound run
        cases ok_inj ((show keptNext i = ok y from next).symm.trans step)
        obtain ⟨n,pl⟩ := x
        obtain ⟨r,job,run⟩ := bound run
        obtain ⟨cf,tried,run⟩ := bound run
        cases r with
        | Err => cases ok_inj tried; exact .inr (quits run)
        | Ok v =>
        cases ok_inj tried
        cases v with
        | none =>
          refine .inl ⟨_,_,(ok_inj run).symm,left_,.inl ⟨job,rfl⟩⟩
        | some j =>
          obtain ⟨⟨r,t⟩,call,run⟩ := bound run
          obtain ⟨cf,tried,run⟩ := bound run
          cases r with
          | Err => cases ok_inj tried; exact .inr (quits run)
          | Ok =>
            cases ok_inj tried
            exact .inl ⟨_,_,(ok_inj run).symm,left_,.inr ⟨j,job,call⟩⟩) pairs reads loop_
  rcases h with ⟨e,rfl⟩ | ⟨rfl,t,all⟩
  · cases ok_inj run
  · obtain ⟨js,taken,jobs⟩ := through_jobs all
    exact ⟨js,t,taken,jobs⟩

private theorem pushed {A : Type} {v w : alloc.vec.Vec A} {x : A} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · cases ok_inj h; simp
  · simp at h

abbrev Sites := alloc.vec.Vec (Std.U64 × Std.U16)

omit [Calls σ] in
private theorem flattened {par : bald_par.Par} {parts : alloc.vec.Vec Sites} {out : Sites} (run : bald_parallel_write.par_flatten par parts = ok out) :
    out.val = parts.val.flatMap (·.val) := by
  unfold bald_parallel_write.par_flatten at run
  split at run
  · cases ok_inj run; simp
  · simp at run

omit [Calls σ] in
private theorem loop_joined {par : bald_par.Par} (rs : List (core.result.Result relocations.Applied anyhow.Error)) :
    ∀ {it : alloc.vec.into_iter.IntoIter (core.result.Result relocations.Applied anyhow.Error)} {applied out : relocations.Applied} {lists : alloc.vec.Vec Sites},
      it.val = rs → relocations.concat_loop it par applied lists = ok (.Ok out) →
      ∃ parts : List relocations.Applied, rs = parts.map .Ok ∧
        out.base_relocations.val = lists.val.flatMap (·.val) ++ parts.flatMap (·.base_relocations.val) := by
  induction rs with
  | nil =>
    intro it applied out lists here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨x,next,run⟩ := bound run
    have stop : alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [here] at h; cases h
    cases ok_inj (stop.symm.trans next)
    obtain ⟨v,flat,run⟩ := bound run
    cases ok_inj run
    cases rest
    exact ⟨[],rfl,by simpa using flattened flat⟩
  | cons r rs ih =>
    intro it applied out lists here run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨x,next,run⟩ := bound run
    obtain ⟨it',step,left_⟩ : ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some r,it') ∧ it'.val = rs := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rename_i h; rw [here] at h; cases h
      · rename_i h
        rw [here] at h
        cases h
        exact ⟨_,rfl,by simp⟩
    cases ok_inj (step.symm.trans next)
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err =>
      cases ok_inj tried
      obtain ⟨r,made,run⟩ := bound run
      cases ok_inj run
      cases rest
      exact (stopped made).elim
    | Ok part =>
      cases ok_inj tried
      obtain ⟨lists',grown,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      obtain ⟨_,_,run⟩ := bound run
      cases ok_inj run
      obtain ⟨parts,rfl,joined⟩ := ih left_ rest
      exact ⟨part::parts,rfl,by rw [joined,pushed grown]; simp⟩

omit [Calls σ] in
/-- **The whole list is those of the workers,** one after the other. -/
theorem lists_joined {par : bald_par.Par} {results : alloc.vec.Vec (core.result.Result relocations.Applied anyhow.Error)} {out : relocations.Applied}
    (run : relocations.concat par results = ok (.Ok out)) :
    ∃ parts : List relocations.Applied, results.val = parts.map .Ok ∧ out.base_relocations.val = parts.flatMap (·.base_relocations.val) := by
  unfold relocations.concat at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨it,made,run⟩ := bound run
  obtain ⟨parts,all,joined⟩ := loop_joined results.val (by cases ok_inj made; rfl) run
  exact ⟨parts,all,by simpa [alloc.vec.Vec.with_capacity,alloc.vec.Vec.new] using joined⟩

#print axioms jobs_visited
#print axioms lists_joined
end SectionLoop
