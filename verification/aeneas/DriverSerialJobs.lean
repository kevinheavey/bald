import DriverSerialJobsOrder
import DriverSerialCallerContents

/-! Dense allocated copies at the non-reporting x86-64 section caller.
Start at the inputs of stage_copy, after placement and folding decisions.
Use one layout, resolution and file table for the entire batch. The seed
supplies the already copied bytes, scratch and lookup state. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open bald_output_apply_x86_64_section.bald_output_apply_types (Job RelocationLayout)
open DriverProductionDeferred DriverSerialCaller
open LinkRoutes (Stores)
namespace DriverSerialJobs
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

variable {σ L : Type} [Foreign σ]

structure Context (σ L : Type) [Foreign σ] where
  offset : Std.U32 → Std.U64
  addr : Std.U32 → Std.U64
  layout : RelocationLayout (σ := σ)
  resolution : bald_resolve_types.Resolution (σ := σ)
  seed : Job → Part σ L

/-- As in make_job, the staged offset is absolute in the file. Only
the difference from the output section's offset is added to its VA. -/
def address (ctx : Context σ L) (x : Copy) :=
  let s := x.input.target
  (ctx.addr s).val + (x.input.offset.val - (ctx.offset s).val)

def job (ctx : Context σ L) (x : Copy) : Job :=
  ⟨⟨⟨BitVec.ofNat 32 x.file⟩,UScalar.cast .U32 x.input.index⟩,
    ⟨UScalar.cast .Usize x.input.offset,UScalar.cast .Usize x.input.size⟩,
    ⟨BitVec.ofNat 64 (address ctx x)⟩⟩

def prepare (ctx : Context σ L) (x : Copy) : Part σ L :=
  let j := job ctx x
  let p := ctx.seed j
  { p with job := j, layout := ctx.layout, resolution := ctx.resolution
           obj := ctx.layout.files.val[x.file]?.getD p.obj
           base := 0#usize, first := 0#usize, stop := count p.relas }

/-- Do not silently truncate a file id, a section id or an output range.
Even when a seed has a usable object, an absent file must fail this test. -/
def eligible (ctx : Context σ L) (x : Copy) : Bool :=
  let p := prepare ctx x
  decide (x.file < 2^32) &&
  decide (x.input.index.val < 2^32) &&
  decide (x.input.offset.val + x.input.size.val ≤ Std.Usize.max) &&
  decide ((ctx.offset x.input.target).val ≤ x.input.offset.val) &&
  decide (address ctx x < 2^64) &&
  decide (p.dst.val.length = x.input.size.val) &&
  decide (0 < p.stop.val) &&
  ctx.layout.files.val[x.file]?.isSome &&
  p.obj.sections.val[x.input.index.val]?.any (fun h => decide (h.sh_flags &&& 2#u64 ≠ 0#u64))

def x86 : bald_elf_types.Arch → Bool
  | .X86_64 => true
  | _ => false

/-- The GNU and diagnostics switches are layout-wide. In particular a
present diagnostics handle fails even for recover = some false. -/
def accepts (ctx : Context σ L) (chunks : Chunks) : Bool :=
  x86 ctx.layout.arch && !ctx.layout.lld && ctx.layout.report_errors.isNone && (inputs chunks).all (eligible ctx)

/-- with_error_reports maps the recovery option to a diagnostics handle.
Both Boolean payloads therefore exclude the non-reporting arm. -/
theorem mode {ctx : Context σ L} {chunks : Chunks} (recover : Option Bool)
    (diagnostics : bald_args_diagnostics.Diagnostics (σ := σ))
    (reports : ctx.layout.report_errors = recover.map (fun _ => diagnostics)) :
    accepts ctx chunks = true ↔ ctx.layout.arch = .X86_64 ∧ ctx.layout.lld = false ∧
      recover = none ∧ ∀ x ∈ inputs chunks, eligible ctx x = true := by
  have arch : x86 ctx.layout.arch = true ↔ ctx.layout.arch = .X86_64 := by
    cases ctx.layout.arch <;> simp [x86]
  cases recover <;> simp [accepts,reports,arch,and_assoc]

structure Exact (ctx : Context σ L) (x : Copy) : Prop where
  file : (job ctx x).section.file.val = x.file
  index : (job ctx x).section.section.val = x.input.index.val
  start : (job ctx x).output.start.val = x.input.offset.val
  size : (job ctx x).output.len.val = x.input.size.val
  dst : (prepare ctx x).dst.val.length = (job ctx x).output.len.val
  addr : (job ctx x).addr.val = address ctx x
  within : (ctx.offset x.input.target).val ≤ x.input.offset.val
  object : ctx.layout.files.val[(job ctx x).section.file.val]? = some (prepare ctx x).obj
  allocated : ∃ h, (prepare ctx x).obj.sections.val[(job ctx x).section.section.val]? = some h ∧
    h.sh_flags &&& 2#u64 ≠ 0#u64
  rows : 0 < (prepare ctx x).stop.val

theorem exact_job {ctx : Context σ L} {x : Copy} (ok : eligible ctx x = true) : Exact ctx x := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨fi,si⟩,room⟩,base⟩,va⟩,len⟩,rows⟩,found⟩,alloc⟩ := ok
  have file : (job ctx x).section.file.val = x.file := by
    change (BitVec.ofNat 32 x.file).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fi]
  have index : (job ctx x).section.section.val = x.input.index.val := by
    exact (UScalar.cast_val_eq ..).trans (Nat.mod_eq_of_lt si)
  have fits (v : Std.U64) (le : v.val ≤ Std.Usize.max) :
      (UScalar.cast .Usize v).val = v.val := by
    rw [UScalar.cast_val_eq,Nat.mod_eq_of_lt]
    scalar_tac
  have size : (job ctx x).output.len.val = x.input.size.val := fits _ (by omega)
  refine ⟨file,index,fits _ (by omega),size,len.trans size.symm,?_,base,?_,?_,rows⟩
  · change (BitVec.ofNat 64 (address ctx x)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt va]
  · obtain ⟨obj,hit⟩ := Option.isSome_iff_exists.mp found
    rw [file]
    simp only [prepare,hit,Option.getD_some]
  · rw [index]
    cases h : (prepare ctx x).obj.sections.val[x.input.index.val]? with
    | none => simp [h] at alloc
    | some sh => exact ⟨sh,rfl,by simpa [h] using alloc⟩

variable [hooks : Rust.Hooks σ]

/-- The two external callbacks of the whole-section path. -/
structure External (par : hooks.Par) (p : Part σ L) : Prop where
  unsplit : hooks.split par p.job (Slice.len p.dst) p.obj p.layout = ok none
  preserve : ∀ u, hooks.preserve p.job u p.obj p.layout p.src = ok (.Ok (),u)

variable {ctx : Context σ L} {chunks : Chunks} {par : hooks.Par}

theorem whole (yes : accepts ctx chunks = true) {x : Copy} (mem : x ∈ inputs chunks)
    (outside : External par (prepare ctx x)) : Whole par (prepare ctx x) := by
  simp only [accepts,Bool.and_eq_true,Bool.not_eq_true',Option.isNone_iff_eq_none,
    List.all_eq_true] at yes
  have h := exact_job (yes.2 x mem)
  exact ⟨outside.unsplit,h.allocated,yes.1.1.2,yes.1.2,rfl,rfl,⟨h.rows,rfl⟩,outside.preserve⟩

#print axioms mode
#print axioms exact_job
#print axioms whole
end DriverSerialJobs
