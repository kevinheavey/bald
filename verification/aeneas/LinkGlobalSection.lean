import LinkGlobalPlacement

/-! Apply the general section lookup to the winning row with the same
section table used for ordinary local definitions. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def sectionValue (map : Native.SectionMap) (l : Layout) (x : Winning.Row) : Result Std.U64 := do
  let ctx := LocalValue.layoutFor map l x.file x.obj
  let obj := LocalValue.source x.bytes x.obj
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  let placed ← placement obj id ctx
  let del ← Deletions.Insts.CoreDefaultDefault.default
  let answer ← bald_layout_assign_symbols.section_sym_value obj id placed ctx.outsecs ctx.merge del
  match answer with
  | .Ok v => ok v
  | .Err _ => fail .panic

variable {map : Native.SectionMap} {l : Layout} {x : Winning.Row} {s : Binding.Sym} {key : Binding.Bytes}

theorem Input.index (h : Input x s key) : (scalar x.index : Std.U32).val = x.index :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h.narrow)

variable {sec : Nat}

theorem location (valid : map.Valid l) (ord : Ordinary l x s sec) :
    LocalValue.Placed (LocalValue.layoutFor map l x.file x.obj) 0#usize sec (base l x sec) := by
  have limit := ord.small
  exact LocalValue.placed valid ord.slot ord.inside
    (by dsimp [base] at limit; omega)

theorem sectionValue_ok (valid : map.Valid l) (h : Input x s key) (ord : Ordinary l x s sec) :
    ∃ v, sectionValue map l x = ok v ∧ v.val = base l x sec + s.value.val := by
  obtain ⟨ps,p,out,table,cell,live,placed,total⟩ := location valid ord
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  have row : (LocalValue.source x.bytes x.obj).symbols.val[id.sym.val]? = some (LocalValue.symbol s) := by
    simp only [id,h.index]
    exact LocalValue.loaded h.read h.valid
  have field : Binding.SectionField (LocalValue.source x.bytes x.obj).shndx_ext id.sym.val s.shndx.val sec := by
    simp only [id,h.index]
    exact ord.field
  obtain ⟨lookup,notAbs⟩ := placement_ok (id := id) (ctx := LocalValue.layoutFor map l x.file x.obj)
    row field ord.positive (Nat.lt_trans ord.slot ord.inside) table
  rw [cell,Option.map_some] at lookup
  have run := general rfl row notAbs live placed (del := ⟨⟨[]⟩,⟨[]⟩⟩) ⟨rfl,Nat.zero_le _⟩ (scalar sec)
    (LocalValue.layoutFor map l x.file x.obj).merge
  refine ⟨core.num.U64.wrapping_add (core.num.U64.wrapping_add out.addr p.offset) s.value,?_,?_⟩
  · unfold sectionValue
    dsimp only
    rw [lookup,bind_ok,Deletions.Insts.CoreDefaultDefault.default,bind_ok,run,bind_ok]
    rfl
  · have small := ord.small
    simp [Std.U64.size, Std.U64.numBits]
    omega

end LinkReference.GlobalValue
