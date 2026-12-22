import LinkResolverChoice

/-! Probe the translated symbol and section slices before selecting
the fast or general call. An absolute input has no real section,
even if its raw number is in range of the placement table. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open Locals Locals.bald_input_types Locals.bald_layout_placement
open LinkObjects LinkPlan
namespace LinkReference.Resolver
open GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

def readPlacement (map : Native.SectionMap) (l : Layout) (x : Winning.Row) :=
  placement (LocalValue.source x.bytes x.obj) ⟨0#u32,scalar x.index⟩
    (LocalValue.layoutFor map l x.file x.obj)

def observe (map : Native.SectionMap) (l : Layout) (x : Winning.Row)
    (s : Binding.Sym) (emit : Bool) : Result View := do
  let placed ← readPlacement map l x
  ok ⟨s.shndx.val,s.info.val % 16,placed.map (fun p => p.2.out_sec.val),emit⟩

variable {map : Native.SectionMap} {l : Layout} {x : Winning.Row} {s : Binding.Sym} {input : Binding.Bytes}

theorem ordinary (emit : Bool) (valid : map.Valid l) (h : Input x s input)
    {sec : Nat} (ord : Ordinary l x s sec) :
    ∃ v, observe map l x s emit = ok v ∧ v.ordinary ∧ v.number = s.shndx.val := by
  obtain ⟨ps,p,out,table,cell,live,_⟩ := location valid ord
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  have row : (LocalValue.source x.bytes x.obj).symbols.val[id.sym.val]? = some (LocalValue.symbol s) := by
    simp only [id,h.index]
    exact LocalValue.loaded h.read h.valid
  have field : Binding.SectionField (LocalValue.source x.bytes x.obj).shndx_ext id.sym.val s.shndx.val sec := by
    simp only [id,h.index]
    exact ord.field
  have bound := Nat.lt_trans ord.slot ord.inside
  obtain ⟨lookup,_⟩ := placement_ok (id := id) (ctx := LocalValue.layoutFor map l x.file x.obj)
    row field ord.positive bound table
  rw [cell,Option.map_some] at lookup
  obtain ⟨nz,nabs,_⟩ := ord.field.physical ord.positive bound
  refine ⟨⟨s.shndx.val,s.info.val % 16,some p.out_sec.val,emit⟩,?_,⟨nz,nabs,h.kind,p.out_sec.val,rfl,live⟩,rfl⟩
  unfold observe readPlacement
  rw [lookup,bind_ok]; rfl

theorem absent (map : Native.SectionMap) (l : Layout) (h : Input x s input)
    (abs : s.shndx.val = shnAbs) : readPlacement map l x = ok none := by
  let i : Std.U32 := scalar x.index
  let n : Std.Usize := UScalar.cast .Usize i
  have ix : n.val = x.index := by simp [n,i,h.index]
  have row : (LocalValue.source x.bytes x.obj).symbols.val[n.val]? = some (LocalValue.symbol s) := by
    rw [ix]
    exact LocalValue.loaded h.read h.valid
  have field : (LocalValue.symbol s).st_shndx = 65521#u16 := by
    apply UScalar.eq_of_val_eq
    simp [LocalValue.symbol,abs,shnAbs]
  have miss : ObjectFile.impl.sym_real_section (LocalValue.source x.bytes x.obj) n = ok none := by
    simp [ObjectFile.impl.sym_real_section,Slice.index_usize,row,field,bald_elf_types.SHN_UNDEF,
      bald_elf_types.SHN_XINDEX,bald_elf_types.SHN_LORESERVE]
  unfold readPlacement placement
  rw [SymbolId.impl.index,bind_ok,miss,bind_ok]

theorem absolute (emit : Bool) (map : Native.SectionMap) (l : Layout) (h : Input x s input)
    (abs : s.shndx.val = shnAbs) :
    (∃ v, observe map l x s emit = ok v ∧ v.absolute) ∧ sectionValue map l x = ok s.value := by
  have miss := absent map l h abs
  constructor
  · refine ⟨⟨s.shndx.val,s.info.val % 16,none,emit⟩,?_,abs,h.kind,rfl⟩
    rw [observe,miss,bind_ok]; rfl
  · unfold readPlacement at miss
    unfold sectionValue
    dsimp only
    rw [miss,bind_ok]
    have eq : UScalar.cast .U32 (scalar x.index : Std.Usize) = (scalar x.index : Std.U32) := by
      apply UScalar.eq_of_val_eq
      simp [h.index,h.position]
      exact h.narrow
    have typed := fixed map l h abs
    unfold GlobalValue.absolute at typed
    rw [eq] at typed
    exact typed

end LinkReference.Resolver
