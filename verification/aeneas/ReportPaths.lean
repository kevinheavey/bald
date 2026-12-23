import ArgsCommon

/-! Where a garbage collection report, a time trace and a separate debug file go. -/
open Aeneas Aeneas.Std Result
namespace bald_args_common
open side_output
set_option linter.unusedSimpArgs false
attribute [local implicit_reducible] Str

abbrev Bytes := List Std.U8

private theorem convert (file : Str) : std.path.PathBuf.Insts.CoreConvertFromShared0T.from
    Str.Insts.CoreConvertAsRefOsStr file = ok file.val := by
  simp [std.path.PathBuf.Insts.CoreConvertFromShared0T.from,Str.Insts.CoreConvertAsRefOsStr.as_ref]

/-- An empty operand turns the report off, `-` selects the default stream, and any other names a file. -/
theorem gc_operand (operand : Str) : ∃ r, GcReport.from_operand operand = ok r ∧
    r.enabled = ok (decide (operand.val ≠ [])) ∧ r.uses_default_stream = ok (decide (operand.val = [45#u8])) ∧
      r.path = ok (if operand.val = [] ∨ operand.val = [45#u8] then none else some operand.val) := by
  have none_ : (toStr "").val = [] := by decide +kernel
  have dash : (toStr "-").val = [45#u8] := by decide +kernel
  have is_ (t : Str) (l : Bytes) (h : t.val = l) : operand = t ↔ operand.val = l :=
    ⟨fun e => e ▸ h,fun e => Slice.ext _ _ (e.trans h.symm)⟩
  unfold GcReport.from_operand
  by_cases a : operand.val = []
  · exact ⟨.Disabled,by simp [is_ _ _ none_,a],by simp [GcReport.enabled,a],by simp [GcReport.uses_default_stream,a],by simp [GcReport.path,a]⟩
  by_cases b : operand.val = [45#u8]
  · exact ⟨.DefaultStream,by simp [is_ _ _ none_,is_ _ _ dash,b],by simp [GcReport.enabled,b],by simp [GcReport.uses_default_stream,b],by simp [GcReport.path,b]⟩
  · exact ⟨.File operand.val,by simp [is_ _ _ none_,is_ _ _ dash,a,b,convert],by simp [GcReport.enabled,a],
      by simp [GcReport.uses_default_stream,b],by simp [GcReport.path,a,b,std.path.PathBuf.as_path]⟩

/-- What a list of requests selects. The last one counts, and an empty name asks for the default. -/
def chosen (names : List Str) : Destination :=
  match names.getLast? with
  | none => .Disabled
  | some file => if file.val = [] then .BesideImage else .Named file.val

theorem last_name (names : List Str) :
    names.foldlM SideOutput.set_name (.Disabled : SideOutput) = ok (chosen names) ∧
      SideOutput.enabled (chosen names) = ok (!names.isEmpty) := by
  have none_ (file : Str) : core.str.Str.is_empty file = ok (decide (file.val = [])) := by
    cases h : file.val <;> simp [core.str.Str.is_empty,h]
  constructor
  · induction names using List.reverseRecOn with
    | nil => rfl
    | append_singleton names file ih =>
      rw [List.foldlM_append,ih]
      by_cases h : file.val = [] <;> simp [chosen,SideOutput.set_name,none_,h,convert]
  · unfold chosen
    cases names using List.reverseRecOn with
    | nil => simp [SideOutput.enabled]
    | append_singleton names file => by_cases h : file.val = [] <;> simp [h,SideOutput.enabled]

/-- The default name of a trace. LLVM calls the stream `-` `out`. -/
def beside (image : Bytes) : Bytes := (if image = [45#u8] then (toStr "out").val else image) ++ (toStr ".time-trace.json").val

private theorem default_is (image : Bytes) : default_trace image = ok (beside image) := by
  have dash : (toStr "-").val = [45#u8] := by decide +kernel
  unfold default_trace
  by_cases h : image = [45#u8] <;>
    simp [std.path.Path.as_os_str,std.ffi.os_str.OsStr.Insts.CoreCmpPartialEqStr.eq,dash,h,std.path.Path.new,
      Str.Insts.CoreConvertAsRefOsStr.as_ref,side_output.beside,std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
      std.ffi.os_str.OsString.push,core.convert.AsRefShared,core.convert.IntoFrom.into,
      std.path.PathBuf.Insts.CoreConvertFromOsString.from,beside]

/-- A trace is written beside the final image unless it has a name, which is borrowed and never copied. -/
theorem trace (d : SideOutput) (image : Bytes) :
    SideOutput.trace_path d image = ok (match d with
      | .Disabled => none | .BesideImage => some (.Owned (beside image)) | .Named path => some (.Borrowed path)) ∧
    SideOutput.into_trace d image = ok (match d with
      | .Disabled => none | .BesideImage => some (beside image) | .Named path => some path) := by
  cases d <;> simp [SideOutput.trace_path,SideOutput.into_trace,default_is,std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref]

/-- Only a debug file with a name is moved below the root directory, once. -/
theorem debug {F : Type} (call : core.ops.function.FnOnce F Bytes (Unit × Bytes)) (d : SideOutput) (image : Bytes) (rebase : F) :
    SideOutput.into_debug call d image rebase = match d with
      | .Disabled => ok none
      | .BesideImage => ok (some (image ++ (toStr ".dbg").val))
      | .Named path => (do
        let (_,path) ← call.call_once rebase path
        ok (some path)) := by
  cases d <;> simp [SideOutput.into_debug,std.path.Path.as_os_str,
      Str.Insts.CoreConvertAsRefOsStr.as_ref,side_output.beside,std.ffi.os_str.OsStr.Insts.AllocBorrowToOwnedOsString.to_owned,
      std.ffi.os_str.OsString.push,core.convert.AsRefShared,core.convert.IntoFrom.into,
      std.path.PathBuf.Insts.CoreConvertFromOsString.from]

#print axioms gc_operand
#print axioms last_name
#print axioms trace
#print axioms debug
end bald_args_common
