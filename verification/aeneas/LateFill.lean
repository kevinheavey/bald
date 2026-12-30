import PeImageMetadata
import YieldLoop
import EditedBytes
import ThreadFill

/-! The writer of the tables for late DLLs, `write_delay_imports`: it puts five parts of the plan where the layout has them and touches nothing else. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_metadata
open PartialLoop (Gives bound)
open LinkBytes (bytes)
open PeLink.Meaning (Edited)
open ThreadFill (Prepared index_is)
open EditedBytes (range_put range_edited)
namespace LateFill
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes for a place in an output section. -/
abbrev Part := bald_pe_write_types.OutputSectionId × Std.U64 × alloc.vec.Vec Std.U8

/-- What Bald writes: read-only tables, writable ones, code, and the rows and records about it. -/
def parts (l : bald_pe_write_prepare.DelayLayout) (o : bald_pe_delay_import.Output) : List Part :=
  [(l.data,0#u64,o.data),(l.writable,l.writable_off,o.writable),(l.text,l.text_off,o.text),(l.pdata,l.pdata_off,o.pdata),(l.xdata,l.xdata_off,o.xdata)]

/-- Where a part is in the file. -/
def At (p : Prepared (σ := σ)) (q : Nat × Part) : Prop :=
  ∃ s, p.outsecs.val[UScalar.val (ty := .U32) q.2.1]? = some s ∧ q.1 = (s.file_off.val+q.2.2.1.val)%2^64

def span (q : Nat × Part) : Nat × Nat := (q.1,q.2.2.2.val.length)

/-- No two parts have a byte in common. -/
def Apart (placed : List (Nat × Part)) : Prop := placed.Pairwise fun a b => (span a).1+(span a).2 ≤ (span b).1 ∨ (span b).1+(span b).2 ≤ (span a).1

/-- These parts were written, and nothing else. -/
structure Wrote (p : Prepared (σ := σ)) (file out : List Std.U8) (placed : List (Nat × Part)) : Prop where
  at_ : ∀ q ∈ placed, At p q
  room : ∀ q ∈ placed, (span q).1+(span q).2 ≤ file.length
  edited : Edited (bytes file) (bytes out) (placed.map span)
  stored : Apart placed → ∀ q ∈ placed, ∀ i < q.2.2.2.val.length, out[q.1+i]? = q.2.2.2.val[i]?

theorem range_of {len : Std.Usize} {off : Std.U64} {w : Std.Usize} {field : Str} {r} (run : bald_pe_write_plan.output_range len off w field = ok (.Ok r)) :
    r.start.val = off.val ∧ r.end.val = off.val+w.val := by
  unfold bald_pe_write_plan.output_range at run
  obtain ⟨x,one,_,none_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec off)
  rename_i some_
  by_cases small : off.val ≤ Std.Usize.max
  · obtain ⟨start,rfl,sv⟩ := some_ small
    simp only [one,bind_ok,bind_tc_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,lift,
      core.option.Option.Insts.AnyhowContextTNever.with_context] at run
    cases sum : Usize.checked_add start w with
    | none =>
      simp only [sum,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bind_ok,bind_tc_ok] at run
      simp at run
    | some stop =>
      have ev : stop.val = start.val+w.val := by
        have := Usize.checked_add_bv_spec start w
        rw [sum] at this
        exact this.2.1
      simp only [sum,bind_ok,bind_tc_ok] at run
      split at run
      · repeat obtain ⟨_,_,run⟩ := PartialLoop.bound run
        simp at run
      · obtain rfl : (⟨start,stop⟩ : core.ops.range.Range Std.Usize) = r := by simpa using run
        exact ⟨sv,by dsimp only; omega⟩
  · obtain rfl := none_ (by omega)
    simp only [one,bind_ok,bind_tc_ok,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch] at run
    obtain ⟨m,hm,run⟩ := PartialLoop.bound run
    obtain ⟨_,_,hm⟩ := PartialLoop.bound hm
    simp only [Result.ok.injEq] at hm
    subst hm
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run


omit [Calls σ] in
theorem Wrote.more {p : Prepared (σ := σ)} {file : List Std.U8} {f : Slice Std.U8} {placed} (h : Wrote p file f.val placed) {part : Part} {s : bald_pe_write_plan.OutSec} {i2 : Std.U64}
    (here : p.outsecs.val[UScalar.val (ty := .U32) part.1]? = some s) (sum : i2.val = (s.file_off.val+part.2.1.val)%2^64) {r : core.ops.range.Range Std.Usize}
    (start : r.start.val = i2.val) (stop : r.end.val = i2.val+part.2.2.val.length) {t u : Slice Std.U8} {back}
    (cut : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) f r = ok (t,back)) (is : u.val = part.2.2.val) :
    Wrote p file (back u).val (placed ++ [(i2.val,part)]) := by
  obtain ⟨_,hi,tl,put⟩ := range_put (u := u) cut
  have len : u.val.length = t.val.length := by rw [is,tl]; omega
  have size : f.val.length = file.length := by have := h.edited.size; simpa [LinkBytes.bytes_size] using this
  have one := range_edited cut len
  rw [start,stop,Nat.add_sub_cancel_left] at one
  refine ⟨fun q mem => ?_,fun q mem => ?_,by rw [List.map_append]; exact h.edited.trans one,fun apart q mem i lt => ?_⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.at_ q mem
    · obtain rfl := List.mem_singleton.mp mem; exact ⟨s,here,sum⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact h.room q mem
    · obtain rfl := List.mem_singleton.mp mem; dsimp only [span]; omega
  · obtain ⟨before,_,cross⟩ := List.pairwise_append.mp apart
    rcases List.mem_append.mp mem with mem | mem
    · rw [← h.stored before q mem i lt]
      have := cross q mem _ (List.mem_singleton_self _)
      dsimp only [span] at this
      have stays := one.others (q.1+i) fun e own => by obtain rfl := List.mem_singleton.mp own; dsimp only; omega
      rw [EditedBytes.at_place,EditedBytes.at_place] at stays
      exact Option.map_injective (fun a b same => UScalar.eq_of_val_eq (congrArg (·.toNat) same)) stays
    · obtain rfl := List.mem_singleton.mp mem
      dsimp only at lt ⊢
      rw [put,start,List.setSlice!_getElem?_middle _ _ _ _ (by rw [is]; omega),is,Nat.add_sub_cancel_left]

/-- **What the writer does.** If it succeeds, all five parts of the plan are in the file, where the layout has them. -/
theorem late_written {file file' : Slice Std.U8} {p : Prepared (σ := σ)} {symbols addresses base r} (run : metadata.write_delay_imports file p symbols addresses base = ok (r,file')) :
    ∃ placed, Wrote p file.val file'.val placed ∧
      (∀ q ∈ placed, ∃ l a t x h o, p.delay_layout = some l ∧ bald_pe_delay_import.write p.delay_plan a t x base h = ok (.Ok o) ∧ q.2 ∈ parts l o) ∧
      ∀ v, r = .Ok v → ∀ l, p.delay_layout = some l → ∃ a t x h o, bald_pe_delay_import.write p.delay_plan a t x base h = ok (.Ok o) ∧
        placed.map (·.2) = parts l o ∧ v = o.base_relocations := by
  have none_ : Wrote p file.val file.val [] := ⟨by simp,by simp,.refl,by simp⟩
  unfold metadata.write_delay_imports at run
  cases layout : p.delay_layout with
  | none =>
    rw [layout] at run
    cases YieldLoop.same_value run
    exact ⟨[],none_,by simp,fun _ _ l h => by cases h⟩
  | some l =>
  rw [layout] at run
  dsimp only at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨found,_,run⟩ := bound run
  obtain ⟨cf,hcf,run⟩ := bound run
  cases found with
  | Err e =>
    cases YieldLoop.same_value (show ok _ = ok cf from hcf)
    dsimp only at run
    obtain ⟨r1,hr,run⟩ := bound run
    cases YieldLoop.same_value run
    refine ⟨[],none_,by simp,fun v ok_ => ?_⟩
    subst ok_
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hr
  | Ok helper =>
  cases YieldLoop.same_value (show ok _ = ok cf from hcf)
  clear hcf
  dsimp only at run
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨hv,_,run⟩ := bound run
  obtain ⟨a,_,run⟩ := bound run
  obtain ⟨b,_,run⟩ := bound run
  obtain ⟨c,_,run⟩ := bound run
  obtain ⟨x,_,run⟩ := bound run
  obtain ⟨o,made,run⟩ := bound run
  obtain ⟨cf,hcf,run⟩ := bound run
  cases o with
  | Err e =>
    cases YieldLoop.same_value (show ok _ = ok cf from hcf)
    dsimp only at run
    obtain ⟨r1,hr,run⟩ := bound run
    cases YieldLoop.same_value run
    refine ⟨[],none_,by simp,fun v ok_ => ?_⟩
    subst ok_
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hr
  | Ok o =>
  cases YieldLoop.same_value (show ok _ = ok cf from hcf)
  dsimp only at run
  obtain ⟨it,hi,run⟩ := bound run
  obtain rfl : (⟨parts l o⟩ : core.array.iter.IntoIter _ _) = it := by simpa [core.array.iter.IntoIter.into_iter,Array.make,parts] using hi
  unfold metadata.write_delay_imports_loop at run
  have all := YieldLoop.ordered (core.iter.traits.iterator.Iterator.Yields.ofArray 5#usize (parts l o)) (fun i f => (i,f))
    (fun before (f : Slice Std.U8) => ∃ placed, placed.map (·.2) = before ∧ Wrote p file.val f.val placed)
    (post := fun r => ∃ placed, Wrote p file.val r.2.val placed ∧ (∀ q ∈ placed, q.2 ∈ parts l o) ∧ ∀ v, r.1 = .Ok v → placed.map (·.2) = parts l o ∧ v = o.base_relocations)
    ?_ ?_ ⟨[],rfl,none_⟩ _ run
  · obtain ⟨placed,wrote,own,done_⟩ := all
    exact ⟨placed,wrote,fun q mem => ⟨l,_,_,_,_,o,rfl,made,own q mem⟩,fun v ok_ l' same => by cases same; exact ⟨_,_,_,_,o,made,done_ v ok_⟩⟩
  · rintro i j ⟨id,off,bs⟩ f before rest next split ⟨placed,are,wrote⟩
    dsimp only
    unfold metadata.write_delay_imports_loop.body
    change core.array.iter.IntoIter.next i = _ at next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.step fun k hk => Gives.step fun s hs => Gives.step fun i2 h2 => Gives.step fun rg hr => ?_
    have hs := PartialLoop.got s hs
    rw [index_is hk] at hs
    have sum : i2.val = (s.file_off.val+off.val)%2^64 := by first | exact ThreadFill.added h2 | exact ThreadFill.added' h2
    cases rg with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
      refine Gives.step fun r1 hr1 => Gives.ret ⟨placed,wrote,fun q mem => ?_,fun v ok_ => ?_⟩
      · rw [← split,← are]; exact List.mem_append_left _ (List.mem_map_of_mem mem)
      · dsimp only at ok_; subst ok_
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at hr1
    | Ok rg =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok]
    obtain ⟨sv,ev⟩ := range_of hr
    refine Gives.step fun ⟨t,back⟩ cut => ?_
    refine Gives.step fun u copy => Gives.ret ⟨_,rfl,placed ++ [(i2.val,id,off,bs)],by rw [List.map_append,are]; rfl,?_⟩
    have is : u.val = bs.val := by
      unfold core.slice.Slice.copy_from_slice at copy
      split at copy
      · rw [← YieldLoop.same_value copy]; simp [alloc.vec.Vec.deref]
      · simp at copy
    exact wrote.more (part := (id,off,bs)) hs sum sv (by rw [ev]; simp) cut is
  · intro i j f next ⟨placed,are,wrote⟩
    dsimp only
    unfold metadata.write_delay_imports_loop.body
    change core.array.iter.IntoIter.next i = _ at next
    simp only [next,bind_ok,bind_tc_ok,uncurry_apply_pair]
    refine Gives.ret ⟨placed,wrote,fun q mem => ?_,fun v ok_ => ⟨are,?_⟩⟩
    · rw [← are]; exact List.mem_map_of_mem mem
    · dsimp only at ok_; exact (core.result.Result.Ok.inj ok_).symm

#print axioms late_written
end LateFill
