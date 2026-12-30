import SectionLoop
import ByName
import LoopTurns

/-! **An object with two sections.** Both are four bytes in an output section at 4096 in memory and at 8 in the file. The first is at 4 in it. Another copy is there for the
second. And the lists of two workers. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations
open SectionLoop LoopTurns
namespace SectionLoopExample
universe u v
-- Each step below is needed in only one of the two overflow modes.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

by_name Foreign Unit where
  | bald_pe_placements.Placements := List bald_pe_write_plan.Placement
  | core.iter.sources.successors.Successors := fun T _ => List T
  else by intros; exact Unit

def slice {α : Type} (l : List α) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : Slice α := .from l h
def header : bald_coff_types.SectionHeader := by blank
def data : Slice Std.U8 := slice [8#u8,0#u8,0#u8,0#u8]

by_name bald_pe_image_relocations.Calls Unit where
  | bald_coff.CoffObject.section_data := fun _ _ => ok data
  | bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref := fun _ => ok (slice [header,header])
  | bald_pe_placements.Placements.len := fun _ => ok 2#usize
  -- The numbers of the sections, and with each its place.
  | bald_pe_placements.Placements.kept := fun (l : List bald_pe_write_plan.Placement) =>
      if h : l.length ≤ Std.Usize.max then ok ⟨⟨⟨none,(),some ⟨((List.range l.length).map fun n => (⟨BitVec.ofNat 64 n⟩ : Std.U64) : List Std.U64),0#usize⟩⟩,⟨.from l h,0⟩⟩,()⟩ else fail .panic
  | core.iter.sources.successors.Successors.Insts.CoreIterTraitsIteratorIterator.next := fun _ (l : List _) => ok (l.head?,l.tail)
  | bald_pe_placements.Slots.sections.closure.closure_2.Insts.CoreOpsFunctionFnMutTupleU64Usize.call_mut := fun c n => ok (UScalar.cast .Usize n,c)
  | bald_pe_placements.Placements.kept.closure.Insts.CoreOpsFunctionFnMutTupleShared2PairUsizeShared1PlacementBool.call_mut := fun c _ => ok (true,c)
  else by intros; first | (refine ok ?_; blank) | exact fail .panic

def first : bald_pe_write_plan.Placement := ⟨0#u32,0#u32,4#u64,.Retained,false,false⟩
def folded : bald_pe_write_plan.Placement := {first with folded := true}
def output_ : bald_pe_write_plan.OutSec :=
  let s : bald_pe_write_plan.OutSec := by blank
  {s with rva := 4096#u64, file_off := 8#u64, has_raw := true}
def object : bald_coff.CoffObject := by blank
def prepared : bald_pe_write_prepare.Prepared :=
  let p : bald_pe_write_prepare.Prepared := by blank
  {p with outsecs := .from [output_] (by simp; scalar_tac), placements := .from [([first,folded] : List bald_pe_write_plan.Placement)] (by simp; scalar_tac)}

def job : relocations.SectionJob := ⟨⟨0#u32,0#u32⟩,⟨12#usize,16#usize⟩,4100#u64⟩
def pairs : List Pair := [(0#usize,first),(1#usize,folded)]

/-- Bald notes the jobs. -/
def note : core.ops.function.FnMut (List relocations.SectionJob) relocations.SectionJob (core.result.Result Unit anyhow.Error) where
  FnOnceInst := ⟨fun _ _ => ok (.Ok ())⟩
  call_mut l j := ok (.Ok (),l++[j])

theorem start : core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from 12#u64 = ok (.Ok 12#usize) := by
  obtain ⟨r,go,yes,_⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec 12#u64)
  obtain ⟨v,rfl,is⟩ := yes (by simp; scalar_tac)
  have : v = 12#usize := UScalar.eq_of_val_eq (by simpa using is)
  rw [go,this]

theorem stop : Std.Usize.checked_add 12#usize (Slice.len data) = some 16#usize := by
  have spec := Std.Usize.checked_add_bv_spec 12#usize (Slice.len data)
  have four : (Slice.len data).val = 4 := by simp [data,slice]
  cases e : Std.Usize.checked_add 12#usize (Slice.len data) with
  | none => rw [e] at spec; simp only at spec; scalar_tac
  | some m =>
    rw [e] at spec
    have : m = 16#usize := UScalar.eq_of_val_eq (by rw [spec.2.1,four]; rfl)
    rw [this]

theorem stays (folded : Bool) : bald_pe_write_plan.Placement.dropped {first with folded} = ok false := by
  simp [bald_pe_write_plan.Placement.dropped,first,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_pe_write_plan.Disposition.Insts.CoreCmpPartialEqDisposition.eq]

theorem input_ : bald_pe_write_types.InputSectionRef.from_indices_unchecked 0#usize 0#usize = ok ⟨0#u32,0#u32⟩ := by
  have a : UScalar.cast .U32 0#usize = 0#u32 := UScalar.eq_of_val_eq (by simp)
  simp [bald_pe_write_types.InputSectionRef.from_indices_unchecked,bald_pe_write_types.ObjectId.from_usize_unchecked,bald_pe_write_types.InputSectionId.from_usize_unchecked,
    bald_pe_write_types.InputSectionRef.new,lift,massert,a]

theorem written : relocations.section_job 0#usize 0#usize object first prepared 16#usize = ok (.Ok (some job)) := by
  have c1 : Std.U64.checked_add 8#u64 4#u64 = some 12#u64 := by with_unfolding_all rfl
  have c5 : Std.U64.checked_add 4096#u64 4#u64 = some 4100#u64 := by with_unfolding_all rfl
  have d : bald_pe_write_plan.Placement.dropped first = ok false := stays false
  have e1 : bald_coff_index.section_headers.SectionHeaders.Insts.CoreOpsDerefDerefSliceSectionHeader.deref object.sections = ok (slice [header,header]) := by with_unfolding_all rfl
  have e2 (r) : bald_coff.CoffObject.section_data object r = ok data := by with_unfolding_all rfl
  have e3 : data.val = [8#u8,0#u8,0#u8,0#u8] := rfl
  have e4 : prepared.outsecs.val = [output_] := rfl
  have e5 : output_.has_raw = true ∧ output_.file_off = 8#u64 ∧ output_.rva = 4096#u64 := ⟨rfl,rfl,rfl⟩
  have e6 : first.folded = false ∧ first.off = 4#u64 ∧ first.out = 0#u32 := ⟨rfl,rfl,rfl⟩
  unfold relocations.section_job
  simp [d,e1,e2,e3,e4,e5,e6,lift,core.option.Option.Insts.AnyhowContextTNever.with_context,core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
    bald_pe_write_types.OutputSectionId.index,core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,Slice.index_usize,slice,c1,c5,start,stop,core.result.Result.map_err]
  rw [input_,bind_ok]
  rfl

theorem skipped : relocations.section_job 0#usize 1#usize object folded prepared 16#usize = ok (.Ok none) := by
  unfold relocations.section_job
  rw [show bald_pe_write_plan.Placement.dropped folded = ok false from stays true]
  simp [folded]

theorem step {α : Type u} {β : Type v} {x : Result α} {a : α} {f : α → Result β} {y : Result β} (h : x = ok a) (rest : f a = y) : Std.bind x f = y := by
  rw [h,bind_ok,rest]

def places : List bald_pe_write_plan.Placement := [first,folded]

/-- The image's iterator before the sections `ns`, whose places are `pls` from `k` on. -/
def before (ns : List Std.U64) (pls : Slice bald_pe_write_plan.Placement) (k : Nat) : core.iter.adapters.filter.Filter (core.iter.adapters.zip.Zip
    (core.iter.adapters.flatten.FlatMap (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter (Std.U64 × Std.U32)))
      (core.iter.adapters.map.Map (core.iter.sources.successors.Successors Std.U64 bald_pe_placements.Slots.sections.closure.closure) bald_pe_placements.Slots.sections.closure.closure_2)
      bald_pe_placements.Slots.sections.closure Std.Usize
      (core.iter.adapters.map.Map (core.iter.sources.successors.Successors Std.U64 bald_pe_placements.Slots.sections.closure.closure) bald_pe_placements.Slots.sections.closure.closure_2))
    (core.slice.iter.Iter bald_pe_write_plan.Placement)) bald_pe_placements.Placements.kept.closure :=
  ⟨⟨⟨none,(),some ⟨ns,0#usize⟩⟩,⟨pls,k⟩⟩,()⟩

theorem keeps (n : Std.U64) (ns : List Std.U64) {pls : Slice bald_pe_write_plan.Placement} {k : Nat} {pl : bald_pe_write_plan.Placement} (here : pls.val[k]? = some pl) :
    keptNext (before (n::ns) pls k) = ok (some (UScalar.cast .Usize n,pl),before ns pls (k+1)) := by
  obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp here
  unfold keptNext core.iter.adapters.filter.Filter.next
  refine loop_done (step (a := (some (UScalar.cast .Usize n,pls.val[k]),(before ns pls (k+1)).inner)) ?_ (step (a := (true,())) (by with_unfolding_all rfl) rfl))
  refine step (a := (some (UScalar.cast .Usize n),(before ns pls k).inner.fst)) (loop_done (step (a := (some (UScalar.cast .Usize n),⟨ns,0#usize⟩)) (step (a := (some n,ns)) (by with_unfolding_all rfl) (step (a := (_,0#usize)) (by with_unfolding_all rfl) rfl)) rfl)) ?_
  refine step (a := (some pls.val[k],⟨pls,k+1⟩)) ?_ rfl
  simp [before,core.slice.iter.IteratorSliceIter.next,lt]

theorem ends (pls : Slice bald_pe_write_plan.Placement) (k : Nat) : ∃ it, keptNext (before [] pls k) = ok (none,it) := by
  refine ⟨_,loop_done (step (step (a := (none,⟨none,(),none⟩)) ?_ rfl) rfl)⟩
  exact (loop_cont (z := ⟨none,(),none⟩) (step (a := (none,⟨[],0#usize⟩)) (step (a := (none,[])) (by with_unfolding_all rfl) rfl) rfl)).trans (loop_done rfl)

/-- What the image keeps of the object: both sections, with their places. -/
theorem kept : ∃ it, bald_pe_placements.Placements.kept places = ok it ∧ IteratorStream.Reads keptNext it pairs := by
  refine ⟨before [⟨BitVec.ofNat 64 0⟩,⟨BitVec.ofNat 64 1⟩] (slice places (by simp [places]; scalar_tac)) 0,dite_eq_left (show places.length ≤ Std.Usize.max by simp [places]; scalar_tac),?_⟩
  have c0 : UScalar.cast .Usize (⟨BitVec.ofNat 64 0⟩ : Std.U64) = 0#usize := UScalar.eq_of_val_eq (by simp [UScalar.val])
  have c1 : UScalar.cast .Usize (⟨BitVec.ofNat 64 1⟩ : Std.U64) = 1#usize := UScalar.eq_of_val_eq (by simp [UScalar.val])
  have k0 := keeps ⟨BitVec.ofNat 64 0⟩ [⟨BitVec.ofNat 64 1⟩] (pls := slice places (by simp [places]; scalar_tac)) (k := 0) (pl := first) rfl
  have k1 := keeps ⟨BitVec.ofNat 64 1⟩ [] (pls := slice places (by simp [places]; scalar_tac)) (k := 1) (pl := folded) rfl
  rw [c0] at k0
  rw [c1] at k1
  exact .cons k0 (.cons k1 (.nil (ends _ _).choose_spec))

theorem runs : relocations.object_jobs note 0#usize object prepared 16#usize [] = ok (.Ok ()) := by
  obtain ⟨it,made,reads⟩ := kept
  cases reads with | @cons _ i1 _ _ one reads =>
  cases reads with | @cons _ i2 _ _ two reads =>
  cases reads with | nil stop =>
  unfold relocations.object_jobs
  refine step (a := some places) (by with_unfolding_all rfl) ?_
  refine step (by with_unfolding_all rfl) ?_
  refine step (by with_unfolding_all rfl) ?_
  refine step (by with_unfolding_all rfl) ?_
  refine step (by with_unfolding_all rfl) ?_
  refine step (a := false) (by with_unfolding_all rfl) ?_
  refine step made ?_
  refine step (a := none) ?_ rfl
  unfold relocations.object_jobs_loop
  refine (loop_cont (z := (i1,[job])) ?_).trans ((loop_cont (z := (i2,[job])) ?_).trans (loop_done ?_))
  · dsimp only; unfold relocations.object_jobs_loop.body
    refine step one ?_
    exact step written (step rfl (step (a := (.Ok (),[job])) rfl (step rfl rfl)))
  · dsimp only; unfold relocations.object_jobs_loop.body
    refine step two ?_
    exact step skipped (step rfl rfl)
  · dsimp only; unfold relocations.object_jobs_loop.body
    exact step stop rfl

/-- **`SectionLoop.jobs_visited` of an object with two sections,** one of which is written. -/
theorem two_visited : ∃ js t, Taken note js [] t ∧ Jobs prepared object 0#usize 16#usize pairs js :=
  jobs_visited (fun _ here => by cases (Option.some.inj here : places = _); exact kept) runs

def listed (l : List (Std.U64 × Std.U16)) (h : l.length ≤ Std.Usize.max := by simp; scalar_tac) : relocations.Applied := ⟨.from l h,.new _,.new _⟩
def one : relocations.Applied := listed [(4096#u64,10#u16),(4104#u64,10#u16)]
def two : relocations.Applied := listed [(8192#u64,3#u16)]
def par : bald_par.Par := by with_unfolding_all exact ()
def workers : alloc.vec.Vec (core.result.Result relocations.Applied anyhow.Error) := .from [.Ok one,.Ok two] (by simp; scalar_tac)

theorem nothing {T : Type} (v : alloc.vec.Vec T) : alloc.vec.Vec.extend (core.iter.traits.collect.IntoIteratorVec T) v (.new T) = ok v :=
  step rfl (loop_done (step (a := (none,_)) rfl rfl))

theorem joins : ∃ out, relocations.concat par workers = ok (.Ok out) := by
  obtain ⟨l1,p1,e1⟩ := push_runs (.new Sites) one.base_relocations (by simp; scalar_tac)
  obtain ⟨l2,p2,e2⟩ := push_runs l1 two.base_relocations (by rw [e1]; simp; scalar_tac)
  have room : (l2.val.flatMap (·.val)).length ≤ Std.Usize.max := by rw [e2,e1]; simp [one,two,listed]; scalar_tac
  refine ⟨⟨.from _ room,.new _,.new _⟩,?_⟩
  unfold relocations.concat
  refine step (a := ⟨.new _,.new _,.new _⟩) (step (a := .new _) rfl (step (a := .new _) rfl (step (a := .new _) rfl rfl))) (step rfl ?_)
  unfold relocations.concat_loop
  refine (loop_cont (z := (.from [.Ok two] (by simp; scalar_tac),⟨.new _,.new _,.new _⟩,l1)) ?_).trans ((loop_cont (z := (.from [] (by simp),⟨.new _,.new _,.new _⟩,l2)) ?_).trans (loop_done ?_))
  · exact step rfl (step rfl (step p1 (step (nothing _) (step (nothing _) rfl))))
  · exact step rfl (step rfl (step p2 (step (nothing _) (step (nothing _) rfl))))
  · exact step rfl (step (dite_eq_left room) rfl)

/-- **`SectionLoop.lists_joined` of two workers' lists.** -/
theorem two_joined : ∃ out, relocations.concat par workers = ok (.Ok out) ∧ sites out.base_relocations = [(4096,10),(4104,10),(8192,3)] := by
  obtain ⟨out,run⟩ := joins
  obtain ⟨parts,all,joined⟩ := lists_joined run
  match parts, all with
  | [a,b], all =>
    obtain ⟨rfl,rfl⟩ : one = a ∧ two = b := by simpa [workers] using all
    exact ⟨out,run,by unfold sites; rw [joined]; rfl⟩
  | [], all | [_], all | _::_::_::_, all => simp [workers] at all

#print axioms two_visited
#print axioms two_joined
end SectionLoopExample
