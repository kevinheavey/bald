import DriverAppliedWordSection
import DriverProductionApplyTablesPlaced

/-! Source and destination share one BaldStage layout. A small interval
covering their output sections suffices even for different output bases. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionApplyTables DriverProductionApplyValue
open BaldStage (Addresses Sections)

namespace DriverAppliedWord

def rela (r : SharedTypes.bald_elf_abi.Rela) : bald_elf_abi.Rela :=
  ⟨r.r_offset,r.r_info,r.r_addend⟩

set_option linter.unusedSimpArgs false in
theorem decode (r : bald_elf_abi.Rela) (n : Std.U32)
    (code : r.r_info.val % 2^32 = 2) (index : r.r_info.val / 2^32 = n.val) :
    r.rtype = ok 2#u32 ∧ r.sym = ok n := by
  have narrow (v : Std.U64) (i : Std.U32) (eq : v.val = i.val) :
      core.convert.num.TryFromU32U64.try_from v = ok (.Ok i) := by
    obtain ⟨_,run,fits,_⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
    obtain ⟨x,rfl,is⟩ := fits (by rw [eq]; scalar_tac)
    rwa [show x = i from UScalar.eq_of_val_eq (is.trans eq)] at run
  have low : (r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = (2#u32).val := by
    rw [UScalar.val_and]
    exact (Nat.and_two_pow_sub_one_eq_mod r.r_info.val 32).trans code
  have shift : r.r_info >>> 32#i32 = ok ⟨r.r_info.bv >>> 32⟩ := Straight.shr r.r_info 32#i32 (by decide)
  have high : (⟨r.r_info.bv >>> 32⟩ : Std.U64).val = n.val := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    exact index
  constructor
  · simp only [bald_elf_abi.Rela.rtype,lift,bind_ok,narrow _ _ low,core.result.Result.expect,bind_tc_ok]
  · simp only [bald_elf_abi.Rela.sym,shift,Straight.shrU64 _ 32#i32 (by decide),
      show (32#i32).toNat = 32 from rfl,narrow _ _ high,core.result.Result.expect,lift,bind_ok,bind_tc_ok]

/-- The bound includes the entire output sections, independently of the
selected symbol and field. Allow a signed addend with explicit headroom. -/
structure Window (lo hi : Nat) (add : Int) : Prop where
  positive : 0 < lo
  limit : hi < 2^64
  lower : (lo : Int) + add - hi ≥ -2^31
  upper : (hi : Int) + add - lo < 2^31

variable {β : Type} [bald_output_content_validate.Foreign β]

structure CopySite (β : Type) [bald_output_content_validate.Foreign β] where
  job : Copy.Job
  output : Copy.Output (σ := β)
  out : Copy.Buffer
  off : Std.U64
  size : Std.U64

variable {σ α : Type} [Foreign σ] [SharedTypes.Foreign α]
  {a : Addresses} {s : Sections} {lo hi : Nat} {site : CopySite β}
  {src : Slice Std.U8} {f : File σ} {n : Std.U32} {r : bald_elf_abi.Rela}
  {us : List (BaldStage.Parsed α)}

/-- An uncompressed, whole-section copy. Connect the source row, file
and header to the job key. The four bytes must be present on input. -/
structure Source (site : CopySite β) (s : Sections) (a : Addresses) (lo hi : Nat)
    (us : List (BaldStage.Parsed α)) (f : File σ) (src : Slice Std.U8)
    (r : bald_elf_abi.Rela) (n : Std.U32) : Prop where
  placed : bald_output_content_validate.placed_job site.job.section site.off site.size
    site.output site.out = ok (.Ok site.job)
  spot : ∃ p i o, s.placements site.job.section.file.val site.job.section.section.val = some p ∧
    p.out_sec.output_section = ok (some i) ∧ p.offset = site.off ∧ a.outputs[i.val]? = some o ∧
    o.addr = site.output.addr ∧ o.offset = site.output.offset ∧ o.size = site.output.size
  window : lo ≤ site.output.addr.val ∧ site.output.addr.val + site.output.size.val ≤ hi
  mapped : site.out.len.val ≤ Std.Usize.max / 2
  header : ∃ h, f.obj.sections.val[site.job.section.section.val]? = some h ∧
    h.sh_flags &&& 2#u64 ≠ 0#u64 ∧ h.sh_size = site.size ∧
    src.val = (f.obj.data.val.drop h.sh_offset.val).take h.sh_size.val ∧
    h.sh_offset.val + h.sh_size.val ≤ f.obj.data.val.length
  parsed : ∃ u, ∃ i : Nat, ∃ raw, us[site.job.section.file.val]? = some u ∧
    u.file.first_global = f.obj.first_global ∧ (u.rows site.job.section.section.val)[i]? = some raw ∧
    r = rela raw
  code : r.r_info.val % 2^32 = 2
  index : r.r_info.val / 2^32 = n.val
  last : ∃ byte, src.val[r.r_offset.val + 3]? = some byte

structure Bounds (j : Copy.Job) (out : Copy.Buffer) (src : Slice Std.U8)
    (r : bald_elf_abi.Rela) (lo hi : Nat) : Prop where
  length : j.output.len.val = src.val.length
  file : j.output.start.val + src.val.length ≤ out.len.val
  inside : r.r_offset.val + 4 ≤ src.val.length
  field : j.output.start.val + r.r_offset.val + 4 ≤ out.len.val
  alloc : src.val.length ≤ Std.Usize.max / 2
  start : lo ≤ j.addr.val
  stop : j.addr.val + src.val.length ≤ hi

theorem Source.bounds (h : Source site s a lo hi us f src r n) :
    Bounds site.job site.out src r lo hi ∧
    site.job.addr.val = site.output.addr.val + site.off.val ∧
    site.job.output.start.val = site.output.offset.val + site.off.val := by
  obtain ⟨_,start,count,part,fits,addr⟩ := ContentPlaced.placed h.placed
  change site.job.output.start.val + site.job.output.len.val ≤ site.out.len.val at fits
  obtain ⟨sh,_,_,sz,bytes,valid⟩ := h.header
  have len : src.val.length = site.size.val := by
    rw [bytes,List.length_take,List.length_drop,← sz]
    omega
  obtain ⟨b,read⟩ := h.last
  have present := (List.getElem?_eq_some_iff.mp read).1
  have bound := h.mapped
  obtain ⟨low,high⟩ := h.window
  refine ⟨?_,addr,start⟩
  constructor <;> omega

theorem Bounds.reach {S : Section (σ := σ)} {w : Std.U64}
    (bounds : Bounds site.job site.out src r lo hi) (job : S.job = Copy.job site.job)
    (window : Window lo hi r.r_addend.val) (word : lo ≤ w.val ∧ w.val ≤ hi) :
    -2^31 ≤ displacement S r w ∧ displacement S r w < 2^31 := by
  have a := bounds.start
  have b := bounds.stop
  have c := bounds.inside
  have d := window.lower
  have e := window.upper
  rw [displacement,DriverFieldTransfer.delta,job,Copy.job]
  dsimp only
  omega

#print axioms decode
#print axioms Source.bounds
#print axioms Bounds.reach

end DriverAppliedWord
