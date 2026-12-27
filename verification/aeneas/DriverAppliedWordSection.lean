import DriverAppliedWordRow
import DriverProductionApplyTablesAllocated
import DriverProductionApplyValue

/-! One row of files supplies the object and both parallel symbol arrays.
The section and resolver translations have separate Rust type universes. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_output_apply_x86_64_section.bald_output_apply_types (Job RelocationLayout)
open DriverProductionApplyTables DriverProductionApplyValue

namespace DriverAppliedWord

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {j : Job} {f : File σ}
    {opts : SystemLink.Options} {files : Slice (File σ)} {layout : RelocationLayout (σ := σ)}
    {res : bald_resolve_types.Resolution (σ := σ)} {src : Slice Std.U8}
    {S : Section (σ := σ)} {slots : Slots.FileSymbolContext}
    {obj : Slots.bald_input_types.ObjectFile} {wide : Bool}

/-- Keep the constructor inputs that Initialized does not expose. -/
private theorem step {A B : Type} {x : Result A} {k : A → Result B} {b : B}
    (h : (x >>= k) = ok b) : ∃ a, k a = ok b := by
  cases x with
  | ret a => exact ⟨a,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

set_option maxHeartbeats 2000000 in
theorem inputs {o : bald_input_types.ObjectFile (σ := σ)}
    (run : Section.new false false j o res layout src 0#usize = ok S) :
    S.obj = o ∧ S.resolution = res ∧ S.src = src := by
  unfold Section.new at run
  repeat' obtain ⟨_,run⟩ := step run
  simp only [ok.injEq] at run
  subst S
  exact ⟨rfl,rfl,rfl⟩

structure Prepared (S : Section (σ := σ)) (view : RelocationLayout (σ := σ))
    (j : Job) (f : File σ) (res : bald_resolve_types.Resolution (σ := σ))
    (src : Slice Std.U8) : Prop extends Initialized S view j f 0#usize where
  made : Section.new false false j f.obj res view src 0#usize = ok S
  object : S.obj = f.obj
  resolver : S.resolution = res
  source : S.src = src
  file : view.files.val[j.section.file.val]? = some f.obj
  dispatch : ∃ h, S.obj.sections.val[j.section.section.val]? = some h ∧
    mergeFirst view h.sh_flags = false ∧ view.lld = false

/-- allocated specializes initialized to an allocated header. Its change
of tombstone callback is invisible to the real Section.new execution. -/
theorem prepare (static : opts.static = true) (gnu : opts.lazy = false)
    (calls : Queries layout) (d : DeletionMap σ)
    (file : files.val[j.section.file.val]? = some f) {h : bald_elf_abi.Shdr}
    (header : f.obj.sections.val[j.section.section.val]? = some h)
    (alloc : h.sh_flags &&& 2#u64 ≠ 0#u64)
    (res : bald_resolve_types.Resolution (σ := σ)) (src : Slice Std.U8) :
    ∃ S, Prepared S (snapshot opts d files layout) j f res src := by
  obtain ⟨order,lld,S,made,init⟩ :=
    allocated (j := j) static gnu calls file header alloc d res src 0#usize
  obtain ⟨ob,re,so⟩ := inputs made
  exact ⟨S,init,made,ob,re,so,by simp [snapshot,project,file],h,by rw [ob]; exact header,order,lld⟩

/-- Only the output of the returning assignment is projected into the
file table. No index of that output has a stipulated symbol value. -/
structure Assignment (wide : Bool) (slots : Slots.FileSymbolContext)
    (obj : Slots.bald_input_types.ObjectFile) (j : Job) (f : File σ) : Prop where
  run : ∃ (vs : Slice Std.U64) (fs : Slice Std.U8),
    vs.val.length = obj.symbols.val.length ∧ fs.val.length = obj.symbols.val.length ∧
    Slots.assign_globals wide false (BuiltinFn _ _) slots
      (UScalar.cast .Usize j.section.file,obj) obj.first_global vs fs (fun _ => ok ()) =
        ok (f.values,f.flags)


theorem Assignment.install (run : Assignment wide slots obj j f)
    (init : Initialized S layout j f 0#usize) : Installed wide slots obj S := by
  obtain ⟨vs,fs,vl,fl,gave⟩ := run.run
  refine ⟨vs,fs,f.values,f.flags,vl,fl,by rw [init.job_eq]; exact gave,init.values,?_⟩
  rw [init.flags,List.take_of_length_le (by simp [File.values,File.flags,project])]

/-- The merge cache is bound to the same Job as the row worker. -/
def mergeJob {μ : Type} [bald_output_apply_merge.Foreign μ]
    (pack : bald_output_apply_types.OutputRange → bald_output_apply_merge.bald_output_apply_types.OutputRange (σ := μ))
    (j : Job) : bald_output_apply_merge.bald_output_apply_types.Job (σ := μ) :=
  ⟨⟨j.section.file,j.section.section⟩,pack j.output,j.addr⟩

/-- Projection of the fields consumed by this global path. The merge
catalog makes the global payload opaque. Its id table is still concrete. -/
structure Views {μ : Type} [bald_output_apply_merge.Foreign μ]
    (slots : Slots.FileSymbolContext) (obj : Slots.bald_input_types.ObjectFile)
    (j : Job) (f : File σ) (res : bald_resolve_types.Resolution (σ := σ))
    (mo : bald_output_apply_merge.bald_input_types.ObjectFile (σ := μ))
    (ml : bald_output_apply_merge.MergeLayout (σ := μ)) : Prop where
  object : slots.files.val[j.section.file.val]? = some obj
  first : f.obj.first_global = obj.first_global
  info : f.obj.symbols.val.map (·.st_info) = obj.symbols.val.map (·.st_info)
  ids : res.file_globals.val = slots.resolution.file_globals.val
  values : res.values.val = slots.resolution.values.val
  dead : res.gc_dead_globals.val = slots.resolution.gc_dead_globals.val
  mixed : slots.resolution.mixed_tls = false
  globals : ∀ (i : Nat) (s : Slots.bald_input_types.InputSymbolId), slots.resolution.globals.val[i]?.map Slots.bald_resolve_types.Global.def = some (.Section s) →
    res.globals.val[i]?.map bald_resolve_types.Global.def = some (.Section ⟨s.file,s.sym⟩)
  mergeFile : ml.files.val[j.section.file.val]? = some mo
  mergeFirst : mo.first_global = f.obj.first_global
  mergeRes : ∃ gs, ml.resolution = some gs ∧ gs.files.val = res.file_globals.val ∧
    gs.globals.val.length = res.globals.val.length

#print axioms inputs
#print axioms prepare
#print axioms Assignment.install

end DriverAppliedWord
