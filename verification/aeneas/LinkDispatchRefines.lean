import LinkDispatchLookup
import LinkDispatchAbsolute
import LinkDispatchSigned
import LinkDispatchRelative

/-! The full Rust dispatcher on ordinary static x86-64 input. The binding
phase supplies the winning address. The SIZE query reads the file and
global tables. File indexing must succeed even with PLT routing disabled. -/
open Aeneas Aeneas.Std Result bald_output_apply_util
open LinkLayout LinkRepair.Extracted LinkReference.Fresh
namespace LinkReference.Dispatch
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option linter.concreteInstances false

structure Static [op : Direct.Calls] (k : Kind) (i : Direct.ApplyInput)
    (base off : Std.U64) (t : bald_elf_replace_reloc.Target) (n : Std.U32) : Prop where
  tag : i.rtype = code k
  symbol : i.symbol = UScalar.hcast .I64 t.address
  place : i.place = UScalar.hcast .I64 (core.num.U64.wrapping_add base off)
  index : i.sym_idx = UScalar.cast .Usize n
  shared : i.layout.shared = false
  pie : i.layout.pie = false
  lld : i.layout.lld = false
  dynamic : i.layout.dynamic = none
  unapplied : i.layout.unapplied = none
  sharedDyn : i.shared_dyn = none
  branches : i.branch_routes = none
  present : FilePresent i
  tables : k = .size32 ∨ k = .size64 →
    Sizes.Site i.layout i.obj i.job.section.section ∧
    @Sizes.Tables op i.layout i.obj i.resolution ⟨i.job.section.file,n⟩ t.size

variable [Direct.Calls] {k : Kind} {i : Direct.ApplyInput} {base off : Std.U64}
  {t : bald_elf_replace_reloc.Target} {n : Std.U32}

private theorem loadSize (h : Static k i base off t n) (tag : k = .size32 ∨ k = .size64) :
    Direct.basic.size i = ok (some t.size) :=
  (size i n h.index).trans (Sizes.selected (h.tables tag).1 (h.tables tag).2)

theorem basic (h : Static k i base off t n) (ordinary : WordField k) (s : Buffer) :
    Direct.basic.apply false s i (route k) =
      respond s .range (operation k s i.off base off t i.addend) := by
  cases k with
  | literal | abs8 | abs16 | pc8 | pc16 => exact False.elim (by revert ordinary; unfold WordField; decide)
  | abs64 => exact abs64 i s t.address h.symbol h.unapplied
  | pc64 => exact pc64 i s t.address base off h.symbol h.place h.sharedDyn
  | abs32 => exact abs32 i s t.address n h.index h.pie h.symbol
  | signed32 => exact signed32 i s t.address h.symbol
  | pc32 | plt32 =>
    exact pc32Body i s t.address base off h.symbol h.place h.present h.dynamic
      h.shared h.sharedDyn h.branches
  | size32 => exact size32Body i s t.size (loadSize h (.inl rfl)) h.lld
  | size64 => exact size64Body i s t.size (loadSize h (.inr rfl))

theorem apply (h : Static k i base off t n) (ordinary : WordField k) (s : Buffer)
    (small : s.val.length + 8 ≤ Std.Usize.max) :
    Direct.apply false s i =
      respond s (if i.off.val + k.form.width ≤ s.val.length then .range else .bounds)
        (project k s i.off base off t i.addend) := by
  obtain ⟨b,checked,width⟩ := returns (Fresh.bounds k ordinary.1 s i.off small)
  have run := gate k ordinary.1 s i h.tag base off t checked (fun _ => basic h ordinary s)
  simpa only [width,decide_eq_true_eq] using run

end LinkReference.Dispatch
