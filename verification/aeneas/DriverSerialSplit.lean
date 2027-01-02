import DriverSerialCallerContents
import DriverSerialSplitBody

/-! DriverSerialSplitExtract projects the translated split guards onto the
section caller. Its catalog hides the table representation and lazy target
field. Supply those views and the Rayon worker count. The table read is
independent of the scratch view, even when that view is nonempty. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage DriverProductionDeferred DriverSerialCaller

namespace DriverSerialSplit
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem shift (x z : Std.Usize) (s : Std.I32)
    (wide : 0 ≤ s.val ∧ s.toNat < UScalarTy.Usize.numBits)
    (bits : (IScalar.hcast .U32 s).val = s.toNat)
    (value : x.val <<< s.toNat = z.val) :
    x <<< s = ok z ∧ Std.Usize.wrapping_shl x (IScalar.hcast .U32 s) = z := by
  have eq : (⟨x.bv <<< s.toNat⟩ : Std.Usize) = z := by
    apply UScalar.eq_of_val_eq
    change (x.bv <<< s.toNat).toNat = _
    rw [BitVec.toNat_shiftLeft,show x.bv.toNat = x.val from rfl,value]
    exact Nat.mod_eq_of_lt z.bv.isLt
  rw [← eq]
  refine ⟨Straight.shl x s wide,?_⟩
  apply (UScalar.eq_equiv_bv_eq _ _).mpr
  exact congrArg x.bv.shiftLeft (by rw [bits,Nat.mod_eq_of_lt wide.2])

private theorem minimum : parts.split.MIN = ok 131072#usize := by
  have wide : 17 < UScalarTy.Usize.numBits := by
    show 17 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have both := shift 1#usize 131072#usize 17#i32 ⟨by decide,wide⟩ rfl
    (by simp)
  unfold parts.split.MIN
  exact both.1

private theorem limits :
    64#usize <<< 20#i32 = ok 67108864#usize ∧
    Std.Usize.wrapping_shl 64#usize (IScalar.hcast .U32 20#i32) = 67108864#usize ∧
    2#usize * 131072#usize = ok 262144#usize ∧
    Std.Usize.wrapping_mul 2#usize 131072#usize = 262144#usize := by
  have wide : 20 < UScalarTy.Usize.numBits := by
    show 20 < System.Platform.numBits
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have both := shift 64#usize 67108864#usize 20#i32 ⟨by decide,wide⟩ rfl
    (by simp)
  obtain ⟨z,m,w,v⟩ := Straight.timesSize 2#usize 131072#usize (by scalar_tac)
  have eq : z = 262144#usize := UScalar.eq_of_val_eq (by simpa using v)
  exact ⟨both.1,both.2,m.trans (congrArg ok eq),w.trans eq⟩

private theorem length (rs : bald_reloc_records.Relocations) :
    rowCount rs = ok (count rs) := by cases rs <;> rfl

/-- A positive, one-based object slot suffices for the table premise.
In particular the subtraction in the checked profile cannot fail. -/
theorem stored {t : Tables} {i : Std.Usize} {slot rows}
    (at_ : t.slots.val[i.val]? = some slot) (positive : slot.val ≠ 0)
    (table : t.tables.val[slot.val - 1]? = some rows) : t.get i = ok rows := by
  have read : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U32)
      t.slots i = ok (some slot) := congrArg ok at_
  have nz : slot ≠ 0#u32 := fun h => positive (by rw [h]; rfl)
  obtain ⟨k,sub,wrap,value⟩ := Straight.minusSize (UScalar.cast .Usize slot) 1#usize
    (by simp; omega)
  have hit : t.tables[k]? = some rows := by
    change t.tables.val[k.val]? = _
    simpa [value] using table
  have step : core.option.Option.copied core.marker.CopyU32 (some slot) = ok (some slot) := rfl
  have pick : lift (core.option.Option.unwrap_or (some slot) 0#u32) = ok slot := rfl
  have fits : UScalar.cast .Usize slot ≤ t.tables.len := by
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp table
    rw [UScalar.le_equiv,Slice.len_val]
    simp
    omega
  rw [Tables.get,read,bind_ok,step,bind_ok,pick,bind_ok,ite_eq_right nz]
  have both := And.intro sub wrap
  simp only [lift,bind_ok,fits,ite_true,both,Slice.index_usize,hit]

private theorem search {F T : Type} (cmp : core.ops.function.FnMut F T Ordering)
    (s : Slice T) (h : ∀ f x, ∃ p, cmp.call_mut f x = ok p) :
    ∀ (size : Nat) {f base bound}, ∃ a,
      core.slice.Slice.binary_search_by.search cmp s f base size bound = ok a := by
  intro size
  induction size using Nat.strongRecOn with
  | _ size ih =>
    intro f base bound
    rw [core.slice.Slice.binary_search_by.search]
    split
    · obtain ⟨⟨o,g⟩,run⟩ := h f (getElem s.val (base + size / 2) (by omega))
      simp only [run,bind_tc_ok]
      exact ih (size - size / 2) (by omega)
    · split
      · obtain ⟨⟨o,g⟩,run⟩ := h f (getElem s.val base (by omega))
        simp only [run,bind_tc_ok]
        cases o <;> exact ⟨_,rfl⟩
      · exact ⟨_,rfl⟩

variable {σ L : Type} [Foreign σ] [ForeignCalls σ] [hooks : Rust.Hooks σ]
  {p : Part σ L} {r : Reads σ}

@[instance_reducible] def guarded (r : Reads σ) : Rust.Hooks σ :=
  { hooks with split := split r }

/-- The allocated arm has a second row threshold, twice MIN. No
assumption about lazy membership, the row encodings or the field widths. -/
def SerialGuard (r : Reads σ) (p : Part σ L) (flags : Std.U64) (n : Nat) : Prop :=
  r.workers.val < 4 ∨ p.dst.val.length < 67108864 ∨ n < 262144 ∨
    flags &&& 4#u64 = 0#u64 ∨ p.layout.noinhibit_exec = true

theorem unsplit (par : hooks.Par) {sh rs vs flags}
    (at_ : p.obj.sections.val[p.job.section.section.val]? = some sh)
    (alloc : sh.sh_flags &&& 2#u64 ≠ 0#u64)
    (read : (r.unpack p.obj.relas).get (UScalar.cast .Usize p.job.section.section) = ok rs)
    (t : Apply.Tables p.job p.obj p.layout vs flags)
    (strict : p.layout.report_errors = none)
    (small : SerialGuard r p sh.sh_flags (count rs).val) :
    split r par p.job (Slice.len p.dst) p.obj p.layout = ok none := by
  have index : Slice.index_usize p.obj.sections (UScalar.cast .Usize p.job.section.section) = ok sh := by
    have hit : p.obj.sections[(UScalar.cast .Usize p.job.section.section : Std.Usize)]? = some sh := by
      change p.obj.sections.val[(UScalar.cast .Usize p.job.section.section : Std.Usize).val]? = _
      simpa using at_
    simp only [Slice.index_usize,hit]
  have flip := t.flip
  unfold std.collections.hash.map.HashMap.get at flip
  have lazyRead (i : Std.U32) : ∃ a, core.slice.Slice.binary_search_by_key
      (key r) core.cmp.OrdU32 p.obj.lazy_relas i () = ok a := by
    exact search (core.slice.Slice.binary_search_by_key.compare (key r) core.cmp.OrdU32 i)
      p.obj.lazy_relas (fun _ x => ⟨(compare (r.target x).val i.val,()),by
        simp [key,core.cmp.impls.OrdU32.cmp,liftFun2]⟩) _
  obtain ⟨a,found⟩ := lazyRead (UScalar.cast .U32 (UScalar.cast .Usize p.job.section.section))
  have mask : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; rfl
  have exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; rfl
  simp only [split,bald_input_types.InputSectionId.impl.section,bald_input_types.SectionId.index,
    bind_ok,read,length,index,minimum,strict,core.option.Option.is_some,Option.isSome_none,
    Bool.false_eq_true,ite_false,t.whole,ite_true,std.collections.hash.map.HashMap.contains_key,
    flip,bind_tc_ok,lift,found]
  split
  · rfl
  cases a with
  | Ok => simp only [core.result.Result.is_ok,bind_ok,ite_true]
  | Err =>
    have steps := And.intro limits (And.intro mask exec)
    simp only [core.result.Result.is_ok,steps,bind_ok,Bool.false_eq_true,ite_false,
      bne_iff_ne,ne_eq,alloc,not_false_eq_true,ite_true,parts.split.SHARES,UScalar.lt_equiv,Slice.len_val,Slice.length,
      UScalar.ofNatCore_val_eq]
    unfold SerialGuard at small
    split_ifs <;> try rfl
    rcases small with h | h | h | h | h <;> contradiction

/-- The conditions still supplied by the job producer. Ready already
provides the deletion and flip lookups, GNU mode and the scratch view's endpoints. -/
structure Direct (r : Reads σ) (p : Part σ L) : Prop where
  strict : p.layout.report_errors = none
  base : p.base = 0#usize
  nonempty : 0 < p.stop.val
  source : ∃ sh rows,
    p.obj.sections.val[p.job.section.section.val]? = some sh ∧
    sh.sh_flags &&& 2#u64 ≠ 0#u64 ∧
    (r.unpack p.obj.relas).get (UScalar.cast .Usize p.job.section.section) = ok rows ∧
    SerialGuard r p sh.sh_flags (count rows).val
  preserve : ∀ u, hooks.preserve p.job u p.obj p.layout p.src = ok (.Ok (),u)

variable {τ : Type} [bald_output_apply_types.Foreign τ] {files : List (Parsed τ)} {fs : Fields}

theorem whole (par : hooks.Par) (ready : Ready files p fs) (direct : Direct r p) :
    @Whole σ L _ (guarded r) par p := by
  obtain ⟨sh,rs,at_,alloc,read,declines⟩ := direct.source
  obtain ⟨vs,flags,t⟩ := ready.tables
  refine @Whole.mk σ L _ (guarded r) par p (unsplit par at_ alloc read t direct.strict declines)
    ⟨sh,at_,alloc⟩ t.gnu direct.strict direct.base
    (UScalar.eq_of_val_eq ready.first) ⟨direct.nonempty,?_⟩ direct.preserve
  · obtain ⟨obj,_,view,stop,_⟩ := ready.rows
    apply UScalar.eq_of_val_eq
    rw [stop]
    unfold View at view
    cases rel : p.relas <;> rw [rel] at view <;> simp only [count,Slice.len_val,Slice.length]
    · simp [view]
    · simpa using congrArg List.length view

/-- Use the same split implementation for every job. No success
hypothesis on the walk, on an individual section or on a field test. -/
theorem serial (par : hooks.Par) (speaks : Apply.Speaks σ) (notes acc : LinkRoutes.Stores)
    {ps : List (Part σ L)} {plans : List Fields}
    (ready : List.Forall₂ (Ready files) ps plans) (direct : ∀ q ∈ ps, Direct r q) :
    @walk σ L _ _ (guarded r) par notes acc ps = ok (reference notes acc ps plans) := by
  refine (@serialRust σ L _ _ (guarded r) par notes acc ps ?_).trans (computed speaks notes acc ready)
  intro q mem
  obtain ⟨plan,matched⟩ : ∃ plan, Ready files q plan := by
    clear direct
    induction ready with
    | nil => simp at mem
    | cons head _ ih =>
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ⟨_,head⟩
      · exact ih tail
  exact whole par matched (direct q mem)

#print axioms stored
#print axioms unsplit
#print axioms whole
#print axioms serial
end DriverSerialSplit
