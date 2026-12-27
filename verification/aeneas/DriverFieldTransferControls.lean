import DriverFieldTransferSection
import DriverPositiveExampleView
import FieldsExample

/-! The live lea of a.o in the driver's PC example. Use its input bytes,
its relocation and the actual File.open result. The destination includes
both the three-byte prefix and the following ret. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open SystemLink SystemLink.Meaning FieldsWritten
open LinkReference.Equivalence.DriverPositiveExample

namespace DriverFieldTransfer.Controls

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000

def rel : Reloc := {offset := 3, code := 2, symbol := 2, addend := -4}
noncomputable def text : Contribution := PC.case.data 0

theorem input :
    text.relocs = #[rel] ∧
    (List.range 8).map (Relr.Elf.bytes text.data) = [72,141,5,0,0,0,0,195] ∧
    PC.case.link.place (PC.case.link.key 0 2) = .inside 1 1 0 := by
  exact ⟨by decide_cbv, by decide_cbv, by kernel_rfl⟩

theorem target : FieldMeans.Reaches PC.case 0 text rel 0x401008 := by
  unfold FieldMeans.Reaches
  split
  · rename_i branch
    exact absurd branch (by decide_cbv)
  · exact ⟨by decide_cbv, by decide_cbv⟩

theorem located : SectionMeans.Placed PC.case (PC.case.data 0) 0x401000 4096 := by
  refine ⟨by decide_cbv, by decide_cbv, by decide_cbv, by decide_cbv, ?_, by decide_cbv, .inr (.inl (by decide_cbv))⟩
  intro tls
  exact absurd tls (by decide_cbv)

theorem quiet : PC.case.view.writes PC.case.bytes = [] := by decide_cbv

/-- The only external operation needed by this row is the query for
an empty deletion map. All other callbacks fail if reached. -/
local instance : ForeignCalls Unit := by
  constructor
  case function20 => exact fun _ => ok true
  all_goals intros; exact fail .panic

def lookup : Lookups Unit where
  merges := fun _ _ => ok false
  merged := fun _ _ _ => fail .panic
  twin := fun _ _ _ => fail .panic

def record : bald_elf_abi.Rela where
  r_offset := 3#u64
  r_info := 0x200000002#u64
  r_addend := (-4)#i64

-- Charon emits a checked shift in one mode and wrapping_shr in the other.
theorem decoded : record.rtype = ok 2#u32 ∧ record.sym = ok 2#u32 := by
  have narrow (v : Std.U64) (two : v.val = 2) :
      core.convert.num.TryFromU32U64.try_from v = ok (.Ok 2#u32) := by
    obtain ⟨_, run, fits, _⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
    obtain ⟨x, rfl, is⟩ := fits (by rw [two]; scalar_tac)
    rw [show x = 2#u32 from (UScalar.eq_equiv _ _).mpr (is.trans two)] at run
    exact run
  constructor
  · simp only [bald_elf_abi.Rela.rtype, lift, bind_ok]
    rw [narrow _ (by rfl), bind_ok]
    rfl
  · unfold bald_elf_abi.Rela.sym
    change Std.bind (ok 2#u64) _ = _
    rw [bind_ok]
    rw [narrow _ (by rfl), bind_ok]
    rfl

def src : Slice Std.U8 :=
  .from [72#u8,141#u8,5#u8,0#u8,0#u8,0#u8,0#u8,195#u8] (by simp; scalar_tac)

noncomputable def sec : bald_output_apply_x86_64_section.Section (σ := Unit) :=
  {(by fill : bald_output_apply_x86_64_section.Section (σ := Unit)) with
   job := {FieldsExample.input.job with addr := 0x401000#u64}
   layout := FieldsExample.input.layout
   base := 0#usize
   src := src
   values := Slice.from [0#u64,0x401000#u64,0x401008#u64] (by simp; scalar_tac)
   symbol_flags := Slice.from [0#u8,0#u8,0#u8] (by simp; scalar_tac)}

theorem settled : Apply.Settled sec := by constructor <;> rfl

theorem ordinary : Apply.Plainly lookup () sec 2#u32 0x401008#u64 := by
  refine ⟨?_, ⟨0#u8, ?_, ?_⟩, rfl, by decide⟩
  · simp [sec]
  · simp [sec]
  · simp

theorem localIndex : localOff record sec.base = 3#usize := by
  apply (UScalar.eq_equiv _ _).mpr
  rw [offset _ _ (by simp [record,sec]) (by rw [UScalar.size_def]; simp [record]; scalar_tac)]
  simp [record,sec]

def resultBytes : List Std.U8 :=
  [72#u8,141#u8,5#u8,1#u8,0#u8,0#u8,0#u8,195#u8]

theorem copied : Stored PC.case 0x401000 resultBytes := by
  refine ⟨4096, by decide_cbv, ?_⟩
  intro i lt
  change i < 8 at lt
  interval_cases i <;> decide_cbv

/-- No assumption about the field read. Use the translated caller's
returned slice for the copy and the opened example for the mapping. -/
theorem live (M I : Bool) :
    File.open PC.file PC.image.startup = .ok PC.opened ∧
    ∃ u : Slice Std.U8,
      row.Section.row M false I lookup sec () false src record = ok (.Ok false, (), false, u) ∧
      u.val = resultBytes ∧ Stored PC.case 0x401000 u.val ∧
      PC.case.number 0x401003 4 = some 1 ∧ PC.case.field 0x401000 0 text rel pc = some (3,4) ∧
      PC.case.holds 0 0x401000 = true := by
  have h := transfer M false I false src settled ordinary (r := record)
    decoded.1 decoded.2 (by simp [record,sec]) (by rw [UScalar.size_def]; simp [sec,src]; scalar_tac)
    (by simp [record,src,sec]) (by simp [src]; scalar_tac) (by decide +kernel)
  dsimp only at h
  rw [localIndex] at h
  obtain ⟨u, _, run, _, _, _, out, read⟩ := h
  have bytes : u.val = resultBytes := by
    rw [out]
    simp only [src, Slice.from_val, UScalar.ofNatCore_val_eq]
    rfl
  have copy : Stored PC.case 0x401000 u.val := bytes.symm ▸ copied
  have addr : sec.job.addr.val + sec.base.val = 0x401000 := by simp [sec]
  rw [addr] at read
  obtain ⟨value, field⟩ := read PC.case copy
  refine ⟨PC.opensFile, u, run, bytes, copy, value, ?_⟩
  simp only [UScalar.ofNatCore_val_eq] at field
  have accepted : PC.case.field 0x401000 0 text rel pc = some (3,4) :=
    field 0 text target (by decide_cbv)
  refine ⟨accepted, single (s := src.val) (bs := Apply.little 4 1) located quiet input.1 rfl ?_ rfl ?_ ?_⟩
  · rw [show (PC.case.data 0).size = 8 by decide_cbv]
    change (List.range 8).map (Relr.Elf.bytes text.data) = _
    rw [input.2.1]
    simp [src]
  · rw [out] at copy
    simp only [UScalar.ofNatCore_val_eq] at copy
    exact copy
  · rw [show PC.case.program.atoms[0]!.file = 0 by decide_cbv]
    exact accepted

/-- One byte short fails the translated checked addition test. The
same row fits exactly at the end of a share starting two bytes in. -/
theorem bounds :
    row.fits (Slice.from [0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac))
      (localOff record 2#usize) 4#usize = ok false ∧
    row.fits (Slice.from [0#u8,0#u8,0#u8,0#u8,0#u8] (by simp; scalar_tac))
      (localOff record 2#usize) 4#usize = ok true := by
  have off := offset record 2#usize (by simp [record]) (by rw [UScalar.size_def]; simp [record]; scalar_tac)
  simp only [Apply.fits_any, off]
  simp [record]

/-- The actual PC32 shortcut rejects a partial word without writing
even its first byte, in either overflow mode. -/
theorem short (s : Slice Std.U8) (k : Std.Usize) (v a p : Std.I64)
    (big : Apply.Roomy s) (last : k.val + 3 = s.val.length) :
    scalar.write s k v a p = ok (.Err .Bounds, s) := by
  unfold Apply.Roomy at big
  obtain ⟨m, add, wrap, is⟩ := Straight.plusSize k 4#usize (by simp; omega)
  have lifted : lift (Std.Usize.wrapping_add k 4#usize) = ok m := by rw [wrap]; rfl
  have inside : ¬ k > Slice.len s := by simp [UScalar.lt_equiv]; omega
  have past : m > Slice.len s := by simp [UScalar.lt_equiv] at is ⊢; omega
  clear wrap
  simp only [scalar.write, *, bind_ok, ite_false, ite_true]

theorem wrongTarget : ¬ FieldMeans.Reaches PC.case 0 text rel 0x401009 := by
  unfold FieldMeans.Reaches
  split
  · rename_i branch
    exact absurd branch (by decide_cbv)
  · rintro ⟨_, wrong⟩
    exact absurd wrong (by decide_cbv)

theorem stale : ¬ Stored PC.case 0x401000 src.val := by
  rintro ⟨p, near, same⟩
  have good : PC.case.near 0x401000 8 = some 4096 := by decide_cbv
  simp only [src, Slice.from_val, List.length_cons, List.length_nil] at near
  rw [good] at near
  cases near
  have byte := same 3 (by simp [src])
  have changed : Relr.Elf.bytes PC.case.bytes (4096+3) = 1 := by decide_cbv
  rw [changed] at byte
  simp [src] at byte

#print axioms input
#print axioms live
#print axioms short
#print axioms bounds
#print axioms wrongTarget
#print axioms stale
end DriverFieldTransfer.Controls
