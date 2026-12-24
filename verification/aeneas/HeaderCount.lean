import Straight
import LayoutSegments
import DynHeadersRust

/-! The program headers that layout leaves room for, besides the LOADs: whether the image has PT_INTERP and
PT_PHDR, and how many rows there are, by the model of the finished table (`DynHeaders.counted`). -/
open Aeneas Aeneas.Std Result bald_layout_segments
open Relr.Dynamic.Headers (Features)
namespace HeaderCount
set_option linter.unusedSimpArgs false

abbrev Magic := bald_args_elf.Magic

def mode (f : Features) : Magic → Features
  | .Normal => { f with normal := true, nmagic := false }
  | .NMagic => { f with normal := false, nmagic := true }
  | .OMagic => { f with normal := false, nmagic := false }

/-- An interpreter section gets its header by the model's rule. -/
theorem interp_exact (f : Features) (m : Magic) (there : f.interp = true) :
    headers.has_interp_header f.lld m f.headerless = ok (Relr.Dynamic.Headers.interpreter (mode f m)) := by
  cases m <;> cases hl : f.lld <;> cases hh : f.headerless <;>
    simp [headers.has_interp_header, mode, there, hl, hh, bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq,
      Discriminant.read_discriminant, bald_args_elf.Magic.read_discriminant, Relr.Dynamic.Headers.interpreter]

/-- PT_PHDR, once the rule for PT_INTERP has been applied. -/
theorem phdr_exact (f : Features) (m : Magic) :
    headers.has_phdr_header (Relr.Dynamic.Headers.interpreter (mode f m)) f.lld m f.headerless =
      ok (Relr.Dynamic.Headers.advertise (mode f m)) := by
  cases m <;> cases hl : f.lld <;> cases hh : f.headerless <;> cases hi : f.interp <;>
    simp [headers.has_phdr_header, headers.has_interp_header, mode, hl, hh, hi,
      bald_args_elf.Magic.Insts.CoreCmpPartialEqMagic.eq, Discriminant.read_discriminant,
      bald_args_elf.Magic.read_discriminant, Relr.Dynamic.Headers.interpreter, Relr.Dynamic.Headers.advertise]

/-- What the model calls the facts that layout collects. `interp` and `phdr` are the answers of the rules above. -/
structure Meets (e : headers.ExtraHeaders) (f : Features) : Prop where
  mbind : e.mbind.val = f.mbind.length
  attributes : e.attributes.val = f.riscv
  notes : e.notes.val = f.notes
  spare : e.spare.val = f.spare
  stack : e.stack = f.stack
  pgste : e.s390_pgste = f.pgste
  nobtcfi : e.openbsd_nobtcfi = f.nobtcfi
  wxneeded : e.openbsd_wxneeded = f.wxneeded
  tls : e.tls = f.tls
  eh_frame : e.eh_frame = f.eh_frame
  property : e.property = f.property
  sframe : e.sframe = f.sframe
  relro : e.relro = f.relro
  exidx : e.exidx = f.exidx
  dynamic : e.dynamic = f.dynamic
  interp : e.interp = Relr.Dynamic.Headers.interpreter f
  phdr : e.phdr = Relr.Dynamic.Headers.advertise f

/-- One more term of a sum that fits. -/
theorem more (x y : Std.U64) (h : x.val + y.val < 2 ^ 64) :
    ∃ z, x + y = ok z ∧ Std.U64.wrapping_add x y = z ∧ z.val = x.val + y.val := by
  have run := Straight.add x y (by scalar_tac)
  have := UScalar.add_equiv x y
  rw [run] at this
  exact ⟨_,run,rfl,this.2.1⟩

/-- One more row if this flag is set. -/
theorem one (x : Std.U64) (b : Bool) (h : x.val + 1 < 2 ^ 64) :
    ∃ z, x + UScalar.cast_fromBool .U64 b = ok z ∧ Std.U64.wrapping_add x (UScalar.cast_fromBool .U64 b) = z ∧
      z.val = x.val + Relr.Dynamic.Headers.bit b ∧ z.val ≤ x.val + 1 := by
  have flag : (UScalar.cast_fromBool .U64 b).val = Relr.Dynamic.Headers.bit b := by cases b <;> rfl
  have le : Relr.Dynamic.Headers.bit b ≤ 1 := by cases b <;> decide
  obtain ⟨z,run,wrap,sum⟩ := more x (UScalar.cast_fromBool .U64 b) (by omega)
  exact ⟨z,run,wrap,by omega,by omega⟩

/-- Layout leaves room for exactly the rows of the model's table that are no LOADs, or reports that the
number of spare rows is too large. -/
theorem planned (e : headers.ExtraHeaders) (f : Features) (h : Meets e f)
    (small : e.mbind.val + e.attributes.val + e.notes.val < 2 ^ 63) :
    ∃ o, e.count = ok o ∧ (∀ z, o = some z → z.val = Relr.Dynamic.Headers.count f 0) ∧
      (o = none → 2 ^ 64 ≤ Relr.Dynamic.Headers.count f 0) := by
  obtain ⟨x1,r1,w1,v1⟩ := more e.mbind e.attributes (by omega)
  obtain ⟨x2,r2,w2,v2⟩ := more x1 e.notes (by omega)
  obtain ⟨x3,r3,w3,v3⟩ := one x2 e.stack (by omega)
  obtain ⟨x4,r4,w4,v4⟩ := one x3 e.s390_pgste (by omega)
  obtain ⟨x5,r5,w5,v5⟩ := one x4 e.openbsd_nobtcfi (by omega)
  obtain ⟨x6,r6,w6,v6⟩ := one x5 e.openbsd_wxneeded (by omega)
  obtain ⟨x7,r7,w7,v7⟩ := one x6 e.tls (by omega)
  obtain ⟨x8,r8,w8,v8⟩ := one x7 e.eh_frame (by omega)
  obtain ⟨x9,r9,w9,v9⟩ := one x8 e.property (by omega)
  obtain ⟨x10,r10,w10,v10⟩ := one x9 e.sframe (by omega)
  obtain ⟨x11,r11,w11,v11⟩ := one x10 e.relro (by omega)
  obtain ⟨x12,r12,w12,v12⟩ := one x11 e.exidx (by omega)
  obtain ⟨x13,r13,w13,v13⟩ := one x12 e.dynamic (by omega)
  obtain ⟨x14,r14,w14,v14⟩ := one x13 e.interp (by omega)
  obtain ⟨x15,r15,w15,v15⟩ := one x14 e.phdr (by omega)
  have total : e.spare.val + x15.val = Relr.Dynamic.Headers.count f 0 := by
    simp only [Relr.Dynamic.Headers.count,← h.mbind,← h.attributes,← h.notes,← h.spare,← h.stack,← h.pgste,← h.nobtcfi,
      ← h.wxneeded,← h.tls,← h.eh_frame,← h.property,← h.sframe,← h.relro,← h.exidx,← h.dynamic,← h.interp,← h.phdr]
    omega
  refine ⟨U64.checked_add e.spare x15,?_,?_⟩
  · simp only [headers.ExtraHeaders.count,lift,bind_ok,r1,w1,r2,w2,r3,w3,r4,w4,r5,w5,r6,w6,r7,w7,r8,w8,r9,w9,r10,w10,r11,w11,r12,w12,r13,w13,r14,w14,r15,w15]
  · have spec := U64.checked_add_bv_spec e.spare x15
    cases run : U64.checked_add e.spare x15 with
    | none => rw [run] at spec; simp only at spec; exact ⟨by simp,fun _ => by scalar_tac⟩
    | some z => rw [run] at spec; simp only at spec; exact ⟨fun _ is => by cases is; omega,by simp⟩

#print axioms interp_exact
#print axioms phdr_exact
#print axioms planned
end HeaderCount
