import DriverHeaderFormationExtracted
import DriverHeaderShape

/-! The normal MIR calculation on the no-section-suppression path.
See driver_header_formation.py for closure captures, successful Try
edges, field origins and the scope of the allocation continuation. -/
open Aeneas Aeneas.Std Result
namespace DriverHeaderFormation
open DriverProductionExtent DriverHeaderShape bald_output_section_headers
set_option maxHeartbeats 1400000

variable {r : Request} {z : Sized}

/-- No addition, multiplication, narrowing or division needs overflow
semantics on this domain. For stripped links there are no sums. -/
theorem safety (h : r.Limits) : safe r := by
  have small := h.small
  have index := h.index
  cases e : r.strip <;>
    simp [safe,safeFull,safeStripped,Request.last,Request.symbols,Request.strings,Request.first,e]
      at small index ⊢ <;> omega

/-- A library sum of nonnegative byte counts cannot overflow partway. -/
theorem sums (h : r.Limits) (on_ : r.strip = false) {local_ global_ : List Nat}
    (l : local_.Sublist r.localNames) (g : global_.Sublist r.globalNames) :
    local_.sum + global_.sum < 2^64 := by
  have small := h.small
  simp [Request.last,Request.symbols,Request.strings,on_] at small
  have sub {xs ys : List Nat} (s : xs.Sublist ys) : xs.sum ≤ ys.sum := by
    induction s <;> simp_all only [List.sum_nil,List.sum_cons] <;> omega
  have := sub l
  have := sub g
  omega

private theorem unbind {α β : Type} {x : Result α} {f : α → Result β} {b : β}
    (h : (x >>= f) = ok b) : ∃ a, x = ok a ∧ f a = ok b := by
  cases x <;> simp_all

/-- Agreement with the extent adapter, including the extra width call
on the unstripped arm, the real division, the accessor, and the extent
copied to the mapping request. Neither headers nor file_size is replaced
by a mathematical prediction. -/
theorem agrees (h : r.Limits) (plain : r.tail.emit_relocs.val = [])
    (call : run r = ok z) :
    form r = ok (z,z.plan.shoff,z.size) := by
  have small := h.small
  have lo : r.dataEnd.val ≤ r.start := (RunPacking.up_spec (by decide : 0 < 8) _).1
  unfold Request.last at small
  have width : bald_layout_placement.sym_size r.tail.arch = ok 24#u64 := by
    simp [h.arch,bald_layout_placement.sym_size,bald_elf_types.Arch.is_32bit]
  have align := aligned r.dataEnd (by omega)
  let base := word r.start
  let t := tables r base 24#u64
  have bv : base.val = r.start := val_word (by omega)
  have sy : t.symtab_size.val = r.symbols * 24 := val_word (n := r.symbols * 24) (by omega)
  have st : t.strtab_off.val = base.val + r.symbols * 24 :=
    val_word (n := base.val + r.symbols * 24) (by omega)
  have ns : t.strtab_size.val = r.strings := val_word (by omega)
  have last : t.strtab_off + t.strtab_size = ok (word (base.val + r.symbols * 24 + r.strings)) := by
    obtain ⟨v,add,_,val⟩ := Straight.plus64 t.strtab_off t.strtab_size
      (by rw [st,ns,Std.U64.max_eq]; omega)
    rw [add]
    congr 1
    apply UScalar.eq_of_val_eq
    rw [val,st,ns,val_word (n := base.val + r.symbols * 24 + r.strings) (by omega)]
  unfold run at call
  obtain ⟨names,named,rest⟩ := unbind call
  simp only [width,align,bind_ok] at rest
  change (do
    let end_ ← t.strtab_off + t.strtab_size
    let p ← SectionNames.headers names end_ (word (t.symtab_size.val / 24)) false
    let c ← SectionHeaderPlan.count p (Slice.len r.tail.order)
    let size ← SectionHeaderPlan.file_size p r.tail.arch base (Slice.len r.tail.order)
    ok (Sized.mk t p c size)) = ok z at rest
  simp only [last,bind_ok,sy] at rest
  obtain ⟨p,hp,rest⟩ := unbind rest
  obtain ⟨count,hc,rest⟩ := unbind rest
  obtain ⟨size,hs,eq⟩ := unbind rest
  obtain rfl := Result.ok_injective eq
  change bald_output_notes.bald_arithmetic.align_up_pow2 r.dataEnd 8#u64 = ok base at align
  cases e : r.strip <;>
    simp only [Request.headers,Request.symbols,Request.strings,e,plain,List.isEmpty_nil,
      Bool.not_true,Bool.not_false,Bool.true_or,Bool.false_or,ite_true,Bool.false_eq_true,ite_false]
      at named hp <;>
    simp only [form,e,ite_true,Bool.false_eq_true,ite_false,mirFull,mirStripped,
      plain,List.isEmpty_nil,Bool.not_true,named,bind_ok,width,align]
  · rw [show (24#u64 : Std.U64).val = 24 from rfl]
    simp only [hp,hc,hs,bind_ok]
    simp only [t,tables,Request.symbols,Request.strings,Request.first,e,Bool.false_eq_true,ite_false]
    rfl
  · rw [show (24#u64 : Std.U64).val = 24 from rfl]
    simp only [hp,hc,hs,bind_ok]
    simp only [t,tables,Request.symbols,Request.strings,Request.first,e,ite_true]
    rfl

/-- No required success equation. The layout bounds supply one run. -/
theorem formed {a : BaldStage.Addresses} (h : r.Ready a) (plain : r.tail.emit_relocs.val = []) :
    safe r ∧ ∃ z, form r = ok (z,z.plan.shoff,z.size) ∧ run r = ok z ∧
      Exact r z ∧ extent r = some z.size.val := by
  obtain ⟨z,call,info,ext,_⟩ := measured h
  exact ⟨safety h.toLimits,z,agrees h.toLimits plain call,call,info,ext⟩

#print axioms safety
#print axioms sums
#print axioms agrees
#print axioms formed
end DriverHeaderFormation
