import DriverAppliedWord
import DriverProductionApplyTablesControls
import FieldsExample

/-! Witness the projected interface independently of binding and driver
reachability. Both tables are populated, the constructor really runs,
and the copy starts at a nonzero file offset. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionApplyTables DriverProductionApplyValue
open DriverProductionApplyTables.Controls (Model maps)
namespace DriverAppliedWord.Controls

attribute [-instance] FieldsExample.instForeignCallsUnit_fieldsExample FieldsExample.instForeignUnit_fieldsExample
attribute [local instance] DriverProductionApplyTables.Controls.instForeignModel
  DriverProductionApplyTables.Controls.instForeignCallsModel

local instance : bald_output_apply_merge.Foreign Model := by constructor <;> exact Unit
local instance : bald_output_content_validate.Foreign Model := by constructor <;> exact Unit

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def src : Slice Std.U8 :=
  .from [72#u8,141#u8,5#u8,0#u8,0#u8,0#u8,0#u8,195#u8] (by simp; scalar_tac)

def r : bald_elf_abi.Rela := ⟨3#u64,0x200000002#u64,(-4)#i64⟩

noncomputable def site : CopySite Model :=
  ⟨⟨⟨0#u32,1#u32⟩,⟨4096#usize,8#usize⟩,0x401000#u64⟩,
    {(by fill : Copy.Output (σ := Model)) with
      offset := 4080#u64, addr := 0x400ff0#u64, size := 32#u64},
    ⟨4112#usize⟩,16#u64,8#u64⟩

theorem placed : bald_output_content_validate.placed_job site.job.section site.off site.size
    site.output site.out = ok (.Ok site.job) := by
  have narrow (v : Std.U64) (i : Std.Usize) (eq : v.val = i.val) :
      core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from v = ok (.Ok i) := by
    obtain ⟨_,run,fits,_⟩ := Straight.result
      (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec v)
    obtain ⟨x,rfl,is⟩ := fits (by rw [eq]; scalar_tac)
    rwa [show x = i from UScalar.eq_of_val_eq (is.trans eq)] at run
  have sum : Usize.checked_add 4096#usize 8#usize = some 4104#usize := by
    have h := Usize.checked_add_bv_spec 4096#usize 8#usize
    cases eq : Usize.checked_add 4096#usize 8#usize with
    | none => rw [eq] at h; scalar_tac
    | some v =>
      rw [eq] at h
      exact congrArg some (UScalar.eq_of_val_eq (h.2.1.trans (by simp)))
  open bald_output_content_validate in
    simp only [site,placed_job,bald_address_domains.FileOffset.checked_add,lift,bind_ok,
      show U64.checked_add 16#u64 8#u64 = some 24#u64 by rfl,
      show U64.checked_add 4080#u64 16#u64 = some 4096#u64 by rfl,
      show U64.checked_add 0x400ff0#u64 16#u64 = some 0x401000#u64 by rfl,
      core.option.Option.Insts.Bald_errorInternalErrorExt.internal_context,
      core.result.Result.Insts.CoreOpsTry.branch,
      show ¬ 24#u64 > 32#u64 by decide,ite_false,ValidatedOutput.range,
      Usize.Insts.CoreConvertTryFromFileOffsetTryFromIntError.try_from,
      narrow 4096#u64 4096#usize (by simp),narrow 8#u64 8#usize (by simp),
      core.result.Result.map_err,bald_output_content_validate.bald_output_apply_types.OutputRange.within,
      sum,show 4104#usize ≤ 4112#usize by scalar_tac,ite_true]

noncomputable def layout : bald_output_apply_types.RelocationLayout (σ := Model) := by fill
noncomputable def res : bald_resolve_types.Resolution (σ := Model) := by fill

def header : bald_elf_abi.Shdr := {(by fill : bald_elf_abi.Shdr) with sh_flags := 6#u64,sh_size := 8#u64}

noncomputable def obj : bald_input_types.ObjectFile (σ := Model) :=
  {(by fill : bald_input_types.ObjectFile (σ := Model)) with
    data := src, sections := .from [by fill,header] (by simp; scalar_tac)
    first_global := 2#usize
    symbols := .from [by fill,by fill,⟨0#u32,16#u8,0#u8,1#u16,8#u64,0#u64⟩] (by simp; scalar_tac)}

noncomputable def target := core.num.U64.wrapping_add site.job.addr site.size

noncomputable def file (flag : Std.U8) : File Model :=
  ⟨obj,.from [(0#u64,0#u8),(site.job.addr,0#u8),(target,flag)] (by simp; scalar_tac)⟩

noncomputable def files (flag : Std.U8) : Slice (File Model) := .from [file flag] (by simp; scalar_tac)

def look : Lookups Unit where
  merges := fun _ _ => fail .panic
  merged := fun _ _ _ => fail .panic
  twin := fun _ _ _ => fail .panic

def cache (_ : Unit) : bald_output_apply_merge.Cache (σ := Model) false :=
  ⟨bald_output_apply_merge.CachedSection.EMPTY,none,0#u64,
    bald_output_apply_merge.CachedSymbol.EMPTY,0#u64,none⟩

theorem ready (flag : Std.U8) :
    ∃ S, Prepared S (snapshot {} maps (files flag) layout) (Copy.job site.job) (file flag) res src :=
  prepare (opts := {}) (files := files flag) (j := Copy.job site.job) (f := file flag)
    rfl rfl ⟨⟨false,rfl⟩,⟨(),rfl⟩⟩ maps (by simp [files,Copy.job,site])
    (h := header) (by simp [file,obj,Copy.job,site]) (by decide +kernel) res src

local instance : bald_layout_assign_symbols.Foreign Model := by constructor <;> exact Unit
local instance : bald_layout_assign_symbols.ForeignCalls Model := by
  constructor <;> (intros; exact fail .panic)

def sym : SymbolValues.Sym := ⟨0#u32,16#u8,0#u8,1#u16,8#u64,0#u64⟩

noncomputable def host : bald_layout_assign_symbols.bald_layout_merge_types.OutputSection (σ := Model) :=
  {(by fill : bald_layout_assign_symbols.bald_layout_merge_types.OutputSection (σ := Model)) with
    addr := site.output.addr, size := site.output.size}

noncomputable def provider : Site Model where
  obj := {(by fill : bald_layout_assign_symbols.bald_input_types.ObjectFile (σ := Model)) with
    elf32 := false, symbols := .from [by fill,by fill,sym] (by simp; scalar_tac)}
  id := ⟨0#u32,2#u32⟩
  sym := sym
  p := ⟨0xffffffff#u32,site.off⟩
  outs := .from [host] (by simp; scalar_tac)
  merge := .from [] (by simp)
  del := ⟨⟨[]⟩,⟨[]⟩⟩

theorem computed : provider.run = ok (.Ok target) := by
  obtain ⟨v,run,is⟩ := SymbolValues.placed provider.obj provider.id provider.sec provider.p
    provider.outs provider.merge provider.del (sym := sym)
    (by simp [provider]) (by simp [sym]) rfl
    (by simp [provider,bald_layout_assign_symbols.bald_layout_placement.Deletions.moves_symbols,
      std.collections.hash.map.HashMap.len,std.collections.hash.set.HashSet.len])
    (o := 0#u32) (by
      unfold bald_layout_assign_symbols.bald_layout_placement.PlacementTarget.output_section
        bald_layout_assign_symbols.bald_layout_placement.PlacementTarget.MERGE
      simp only [provider,show 0xffffffff#u32 > 2#u32 by decide,ite_true,lift,bind_ok,
        bald_layout_assign_symbols.bald_layout_merge_types.OutputSectionId.from_u32]
      rfl) (s := host) (by simp [provider])
  have eq : v = target := UScalar.eq_of_val_eq is
  subst v
  exact run

theorem live :
    ∃ S u, Prepared S (snapshot {} maps (files 0#u8) layout) (Copy.job site.job)
      (file 0#u8) res src ∧ Written (viaCache look cache) () S r 2#u32 target src u ∧
      src.val[3]? = some 0#u8 ∧ u.val[3]? = some 1#u8 := by
  obtain ⟨S,made⟩ := ready 0#u8
  have plain : Apply.Plainly (viaCache look cache) () S 2#u32 target := by
    refine ⟨?_,⟨0#u8,?_,by decide +kernel⟩,?_,?_⟩
    · rw [made.values]; rfl
    · rw [made.flags]; rfl
    · exact fresh (i := UScalar.cast .Usize 2#u32) (c := cache ()) (by rfl) (by rw [Apply.number]; scalar_tac)
    · exact fun h => absurd (congrArg UScalar.val h) (by decide +kernel)
  have dist : displacement S r target = 1 := by rw [displacement,made.job_eq]; rfl
  obtain ⟨u,out⟩ := write made.toSettled plain made.base_eq (decode r 2#u32 rfl rfl)
    (src := src) (by decide +kernel) (by simp [src]; scalar_tac) (by rw [dist]; decide)
  refine ⟨S,u,made,out,rfl,?_⟩
  rw [out.bytes,dist]
  rfl

/-- Keep the word and change only its flag. A swept symbol cannot
silently take this path even with an otherwise usable nonzero value. -/
theorem special :
    ∃ S, Prepared S (snapshot {} maps (files 2#u8) layout) (Copy.job site.job)
      (file 2#u8) res src ∧ S.values.val[2]? = some target ∧
      ∀ w, ¬ Apply.Plainly (viaCache look cache) () S 2#u32 w := by
  obtain ⟨S,made⟩ := ready 2#u8
  refine ⟨S,made,by rw [made.values]; rfl,?_⟩
  intro w plain
  obtain ⟨flag,read,free⟩ := plain.flag
  rw [made.flags] at read
  have eq : 2#u8 = flag := Option.some.inj read
  subst flag
  exact absurd free (by decide +kernel)

open LinkRoutes DriverJobJoin DriverProductionPublish DriverSharedDispatch

/-- Exercise a real four-byte store at 4096 + 3, after a nonzero
intra-output placement. No schedule or answer about the file is given. -/
theorem scheduled (initial : ByteArray) (room : 4104 ≤ initial.size) :
    ∃ S u ts log out,
      let one : Content := ⟨contribution 4096 src (fieldPiece 3 u),[]⟩
      Prepared S (snapshot {} maps (files 0#u8) layout) (Copy.job site.job) (file 0#u8) res src ∧
      Written (viaCache look cache) () S r 2#u32 target src u ∧
      DriverAppliedJobs.applyJobs (queue one [] [] []) initial ts = some (log,out) ∧
      published (stages one [] [] []) initial = .ok out.data.toList ∧
      [4099,4100,4101,4102].map (Relr.Elf.bytes out) = [1,0,0,0] := by
  obtain ⟨S,u,made,writes,_,_⟩ := live
  have off : S.job.output.start.val = 4096 := by rw [made.job_eq]; simp [Copy.job,site]
  have size : u.val.length = 8 := writes.stores.size
  have dist : displacement S r target = 1 := by rw [displacement,made.job_eq]; rfl
  obtain ⟨ts,log,out,run,_,done,read⟩ :=
    writes.possible initial (by rw [off]; exact room)
  rw [off] at run done read
  refine ⟨S,u,ts,log,out,made,writes,run,done,?_⟩
  have byte (i : Nat) (lt : i < 8) :
      Relr.Elf.bytes out (4096+i) =
        (src.val.setSlice! 3 (Apply.little 4 1))[i].val := by
    rw [read i (by omega)]
    have eq : u.val = src.val.setSlice! 3 (Apply.little 4 1) := by rw [writes.bytes,dist]; rfl
    simp only [eq]
    rfl
  change [Relr.Elf.bytes out (4096+3),Relr.Elf.bytes out (4096+4),
    Relr.Elf.bytes out (4096+5),Relr.Elf.bytes out (4096+6)] = _
  rw [byte 3 (by decide),byte 4 (by decide),byte 5 (by decide),byte 6 (by decide)]
  rfl

#print axioms scheduled
#print axioms placed
#print axioms ready
#print axioms computed
#print axioms live
#print axioms special
end DriverAppliedWord.Controls
