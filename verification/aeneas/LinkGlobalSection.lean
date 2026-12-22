import LinkGlobalGeneral

/-! Apply the general section lookup to the winning row with the same
section table used for ordinary local definitions. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def sectionValue (map : Native.SectionMap) (l : Layout) (x : Winning.Row) (s : Binding.Sym) : Result Std.U64 := do
  let ctx := LocalValue.layoutFor map l x.file x.obj
  let obj := LocalValue.source x.bytes x.obj
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  let ps ← Slice.index_usize ctx.placements 0#usize
  let p ← Slice.index_usize ps (UScalar.cast .Usize s.shndx)
  let del ← Deletions.Insts.CoreDefaultDefault.default
  let answer ← bald_layout_assign_symbols.section_sym_value obj id (some (s.shndx,p)) ctx.outsecs ctx.merge del
  match answer with
  | .Ok v => ok v
  | .Err _ => fail .panic

variable {map : Native.SectionMap} {l : Layout} {x : Winning.Row} {s : Binding.Sym} {key : Binding.Bytes}

theorem Input.index (h : Input x s key) : (scalar x.index : Std.U32).val = x.index :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h.narrow)

theorem location (valid : map.Valid l) (ord : Ordinary l x s) :
    LocalValue.Placed (LocalValue.layoutFor map l x.file x.obj) 0#usize s.shndx.val (base l x s.shndx.val) := by
  have limit := ord.small
  exact LocalValue.placed valid ord.slot (Nat.lt_trans ord.inside (by decide))
    (by dsimp [base] at limit; omega)

theorem sectionValue_ok (valid : map.Valid l) (h : Input x s key) (ord : Ordinary l x s) :
    ∃ v, sectionValue map l x s = ok v ∧ v.val = base l x s.shndx.val + s.value.val := by
  obtain ⟨ps,p,out,table,cell,live,placed,total⟩ := location valid ord
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  have row : (LocalValue.source x.bytes x.obj).symbols.val[id.sym.val]? = some (LocalValue.symbol s) := by
    simp only [id,h.index]
    exact LocalValue.loaded h.read h.valid
  have inside : (LocalValue.symbol s).st_shndx.val < 0xff00 := by
    have lt := Nat.lt_trans ord.slot ord.inside
    simp [LocalValue.symbol]
    omega
  have run := general rfl row inside live placed (del := ⟨⟨0#usize⟩,⟨[]⟩⟩) rfl s.shndx
    (LocalValue.layoutFor map l x.file x.obj).merge
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add out.addr p.offset) s.value,?_,?_⟩
  · change (LocalValue.layoutFor map l x.file x.obj).placements.val[0]? = some ps at table
    simp [sectionValue,Slice.index_usize,table,cell,Deletions.Insts.CoreDefaultDefault.default]
    rw [run,bind_ok]
    rfl
  · have small := ord.small
    simp [Std.U64.size, Std.U64.numBits]
    omega

end LinkReference.GlobalValue
