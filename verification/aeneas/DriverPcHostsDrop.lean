import DriverPcWritableRoute
import SegmentNumbers

/-! Remove the empty host from the assigned order before renumbering
the LOADs. The size check in drop_empty short-circuits both calls for
nonempty hosts, so only the answer for the last ID is needed. -/
open Aeneas Aeneas.Std Result
namespace DriverPcHosts
open LoadStage bald_layout_segment_numbers

/-- The same OutputSection as seen by the two translations. -/
def numberedSection (s : Step.Section) : bald_layout_merge_types.OutputSection :=
  { «name» := s.name, flags := s.flags, sh_type := s.sh_type, script_command := s.script_command,
    align := s.align, size := s.size, entsize := s.entsize, addr := s.addr, lma := s.lma, offset := s.offset,
    rank := s.rank, mbind_node := s.mbind_node, inputs := s.inputs, script_name_primary := s.script_name_primary,
    backend_metadata := s.backend_metadata, script_input_policy := s.script_input_policy }

variable {F : Type}

private theorem one (ys : Slice Step.Section) (inst : core.ops.function.Fn F LoadBody.Id Bool)
    (kept : F) (id : LoadBody.Id) (size : Std.U64) (b : Bool)
    (h : (ys.val[LoadBody.number id]?).map (·.size) = some size)
    (test : size = 0#u64 → inst.call kept id = ok b) :
    (drop_empty.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdBool inst).call_mut
      (over numberedSection ys,kept) id =
      ok (decide (size ≠ 0#u64) || b,(over numberedSection ys,kept)) := by
  obtain ⟨s,at_,rfl⟩ := Option.map_eq_some_iff.mp h
  have here : (over numberedSection ys).val[(UScalar.cast .Usize id : Std.Usize).val]? =
      some (numberedSection s) := by
    have wide : (UScalar.cast .Usize (id : Std.U32)).val = LoadBody.number id := by simp [LoadBody.number]
    simp [over,wide,at_]
  refine (Straight.pass (rfl : bald_layout_merge_types.OutputSectionId.index id = ok _) _).trans ?_
  refine (Straight.pass (LoopRun.peek here) _).trans ?_
  by_cases z : s.size = 0#u64
  · refine (ite_eq_right (by simp [numberedSection,z])).trans ((Straight.pass (test z) _).trans ?_)
    simp [z]; rfl
  · refine (ite_eq_left (bne_iff_ne.mpr z)).trans ?_
    simp [z]; rfl

private theorem cons {T : Type} (pred : core.ops.function.FnMut F T Bool) {f : F} {x : T} {xs ys : List T}
    {b : Bool} (call : pred.call_mut f x = ok (b,f)) (rest : alloc.vec.retainList pred f xs = ok ys) :
    alloc.vec.retainList pred f (x :: xs) = ok (if b then x :: ys else ys) := by
  rw [alloc.vec.retainList,call]
  simp only [bind_ok,uncurry_apply_pair,rest]

/-- The last ID may occupy any slot in the backing slice. A retention
request for that ID keeps the complete order. -/
theorem dropWith (ys : Slice Step.Section) (ids : alloc.vec.Vec LoadBody.Id)
    (sz : ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) = [some 9#u64,some 2#u64,some 0#u64])
    (inst : core.ops.function.Fn F LoadBody.Id Bool) (kept : F) (b : Bool)
    (test : ∀ id, ids.val[2]? = some id → inst.call kept id = ok b) :
    ∃ out, drop_empty inst (over numberedSection ys) ids kept = ok out ∧
      out.val = (if b then ids.val else ids.val.take 2) ∧
      ∃ keep : LoadBody.Id → Bool, out.slice.val = ids.slice.val.filter keep := by
  obtain ⟨x,rest,order,sx,h⟩ := List.map_eq_cons_iff.mp sz
  obtain ⟨y,rest',rfl,sy,h⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨z,rest,rfl,sz,h⟩ := List.map_eq_cons_iff.mp h
  obtain rfl := List.map_eq_nil_iff.mp h
  have a := one ys inst kept x 9#u64 b sx (fun h => absurd h (by decide))
  have c := one ys inst kept y 2#u64 b sy (fun h => absurd h (by decide))
  have e := one ys inst kept z 0#u64 b sz (fun _ => test z (by rw [order]; rfl))
  let keep (id : LoadBody.Id) := (ys.val[LoadBody.number id]?).map (·.size) != some 0#u64 || b
  have eq : ids.val.filter keep = (if b then ids.val else ids.val.take 2) := by
    rw [order]
    cases b <;> simp only [List.filter_cons,keep,sx,sy,sz] <;> rfl
  have small := (List.length_filter_le keep ids.val).trans ids.property
  refine ⟨.from _ small,?_,by simpa using eq,keep,by rw [HeaderHandover.slice_val,HeaderHandover.slice_val]; simp⟩
  unfold drop_empty alloc.vec.Vec.retain
  have run : alloc.vec.retainList
      (drop_empty.closure.Insts.CoreOpsFunctionFnMutTupleShared4OutputSectionIdBool inst)
      (over numberedSection ys,kept) ids.val = ok (ids.val.filter keep) := by
    rw [eq,order]
    refine (cons _ a (cons _ c (cons _ e (xs := []) (ys := []) rfl))).trans ?_
    cases b <;> rfl
  refine (Straight.pass run _).trans ?_
  rw [dite_eq_left small]

/-- The GNU scriptless callback on an unnamed empty .bss. Its name
is outside the special array, startup and frame list in drop_empty_sections.
The enclosing caller's named bit is a separate input to that policy. -/
def unkept : core.ops.function.Fn Unit LoadBody.Id Bool where
  FnMutInst := { FnOnceInst := { call_once := fun _ _ => ok false }, call_mut := fun f _ => ok (false,f) }
  call _ _ := ok false

theorem drop (ys : Slice Step.Section) (ids : alloc.vec.Vec LoadBody.Id)
    (sz : ids.val.map (fun id => (ys.val[LoadBody.number id]?).map (·.size)) = [some 9#u64,some 2#u64,some 0#u64]) :
    ∃ out, drop_empty unkept (over numberedSection ys) ids () = ok out ∧
      out.val = ids.val.take 2 ∧
      ∃ keep : LoadBody.Id → Bool, out.slice.val = ids.slice.val.filter keep :=
  dropWith ys ids sz unkept () false (fun _ _ => rfl)

#print axioms dropWith
#print axioms drop
end DriverPcHosts
