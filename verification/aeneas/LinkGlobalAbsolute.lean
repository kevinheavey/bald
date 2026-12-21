import LinkGlobalRow

/-! On the general assignment path the translated section value
routine reads absolute definitions directly from the input file. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def absolute (map : Native.SectionMap) (l : Layout) (x : Winning.Row) : Result Std.U64 := do
  let ctx := LocalValue.layoutFor map l x.file x.obj
  let obj := LocalValue.source x.bytes x.obj
  let id : InputSymbolId := ⟨0#u32, UScalar.cast .U32 (scalar x.index : Std.Usize)⟩
  let del ← Deletions.Insts.CoreDefaultDefault.default
  let answer ← bald_layout_assign_symbols.section_sym_value obj id none ctx.outsecs ctx.merge del
  match answer with
  | .Ok v => ok v
  | .Err _ => fail .panic

variable {x : Winning.Row} {s : Binding.Sym} {spelling : Binding.Bytes}

theorem Input.position (h : Input x s spelling) :
    (scalar x.index : Std.Usize).val = x.index := by
  have fits := (Nat.lt_min.mp h.valid).1
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by scalar_tac))

theorem fixed (map : Native.SectionMap) (l : Layout) (h : Input x s spelling) (abs : s.shndx.val = shnAbs) :
    absolute map l x = ok s.value := by
  let n : Std.Usize := scalar x.index
  have small : n.val ≤ Std.U32.rMax := by rw [show n.val = _ from h.position]; exact Nat.le_of_lt_succ h.narrow
  have slot : (LocalValue.source x.bytes x.obj).symbols.val[n.val]? = some (LocalValue.symbol s) := by
    rw [show n.val = _ from h.position]
    exact LocalValue.loaded h.read h.valid
  have sectionId : (LocalValue.symbol s).st_shndx = 65521#u16 := by
    apply UScalar.eq_of_val_eq
    simp [LocalValue.symbol,abs,shnAbs]
  simp only [absolute,Deletions.Insts.CoreDefaultDefault.default,bind_ok]
  rw [LocalValue.fixed slot sectionId small,bind_ok]
  rfl

end LinkReference.GlobalValue
