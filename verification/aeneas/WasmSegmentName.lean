import WasmSegments

/-! The output segment of a data segment, by its name. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_segments
namespace WasmSegmentName

/-- The names that take in others. `.text` can only be the name of a data segment by a mistake. -/
def groups : List Str := [toStr ".text", toStr ".rodata", toStr ".data", toStr ".bss"]

/-- `label` is a group's name with a dot and more after it. -/
def under (label group : Str) : Bool := (group.val ++ (toStr ".").val).isPrefixOf label.val

private theorem starts_ok (label p : Str) : core.str.Str.starts_with core.str.pattern.PatternStr label p = ok (p.val.isPrefixOf label.val) := by
  unfold core.str.Str.starts_with
  congr 1
  simp only [core.str.pattern.width,Option.isSome_map,List.find?_cons,List.find?_nil]
  split <;> simp_all

private theorem test_ok (label group : Str) : (do
    let o ← core.str.Str.strip_prefix core.str.pattern.PatternStr label group
    core.option.Option.is_some_and segments.name.closure.Insts.CoreOpsFunctionFnOnceTupleShared1StrBool o ()) = ok (under label group) := by
  unfold core.str.Str.strip_prefix under
  simp only [core.str.pattern.width,List.find?_cons,List.find?_nil,bind_ok]
  cases h : group.val.isPrefixOf label.val with
  | false =>
    have : (group.val ++ (toStr ".").val).isPrefixOf label.val = false := by
      rw [Bool.eq_false_iff] at h ⊢
      exact fun g => h (List.isPrefixOf_iff_prefix.mpr ((List.prefix_append ..).trans (List.isPrefixOf_iff_prefix.mp g)))
    simp [this,core.option.Option.is_some_and]
  | true =>
    obtain ⟨rest,is⟩ := List.isPrefixOf_iff_prefix.mp h
    simp only [Option.map_some,core.option.Option.is_some_and]
    show core.str.Str.starts_with core.str.pattern.PatternStr _ (toStr ".") = _
    rw [starts_ok]
    congr 1
    rw [Bool.eq_iff_iff,List.isPrefixOf_iff_prefix,List.isPrefixOf_iff_prefix]
    have : (Str.dropBytes label group.val.length).val = rest := by
      simp [Str.dropBytes,← is]
    rw [this,← is,List.prefix_append_right_inj]

private theorem next_ok (label group : Str) (rest : List Str) : segments.name_loop.body label ⟨group::rest⟩ =
    ok (if under label group then done (some group) else cont ⟨rest⟩) := by
  have test := test_ok label group
  obtain ⟨o,h⟩ : ∃ o, core.str.Str.strip_prefix core.str.pattern.PatternStr label group = ok o := ⟨_,rfl⟩
  rw [h,bind_ok] at test
  simp only [segments.name_loop.body,core.array.iter.IntoIter.next,bind_ok,uncurry,h,test]
  cases under label group <;> rfl

/-- **The name of the output segment.** -/
theorem name_ok (label : Str) (tls merge : Bool) : segments.name label tls merge =
    ok (if tls then toStr ".tdata" else if merge then (groups.find? (under label)).getD label else label) := by
  have go : ∀ rest : List Str, segments.name_loop ⟨rest⟩ label = ok (rest.find? (under label)) := by
    intro rest
    induction rest with
    | nil =>
      rw [segments.name_loop,loop.eq_def]
      simp [segments.name_loop.body,core.array.iter.IntoIter.next]
    | cons group rest ih =>
      rw [segments.name_loop,loop.eq_def]
      rw [next_ok]
      cases h : under label group with
      | true => simp [h]
      | false =>
        rw [segments.name_loop] at ih
        simpa [h] using ih
  unfold segments.name
  cases tls with
  | true => rfl
  | false =>
    cases merge with
    | false => rfl
    | true =>
      simp only [Bool.false_eq_true,ite_false,ite_true]
      have begin_ : core.array.iter.IntoIter.into_iter (Array.make 4#usize [toStr ".text", toStr ".rodata", toStr ".data", toStr ".bss"]) = ok ⟨groups⟩ := rfl
      rw [begin_,bind_ok,go,bind_ok]
      cases groups.find? (under label) <;> rfl

/-- **A name without a dot in front stays,** as that of a section with `__start_` and `__stop_`. -/
theorem name_kept {label : Str} (plain : ¬(toStr ".").val <+: label.val) (merge : Bool) : segments.name label false merge = ok label := by
  rw [name_ok]
  have none_ : groups.find? (under label) = none := by
    refine List.find?_eq_none.mpr fun group mem => ?_
    have dotted : (toStr ".").val <+: group.val := by
      simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl | rfl | rfl | rfl <;> exact List.isPrefixOf_iff_prefix.mp (by decide +kernel)
    exact fun h => plain (dotted.trans ((List.prefix_append ..).trans (List.isPrefixOf_iff_prefix.mp h)))
  simp [none_]

/-- For one, C names the section that way whose ends `__start_counters` and `__stop_counters` are. -/
theorem counters_kept : segments.name (toStr "counters") false true = ok (toStr "counters") :=
  name_kept (fun h => absurd (List.isPrefixOf_iff_prefix.mpr h) (by decide +kernel)) true

#print axioms counters_kept
#print axioms name_ok
#print axioms name_kept
end WasmSegmentName
