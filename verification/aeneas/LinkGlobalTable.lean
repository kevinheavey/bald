import LinkGlobalFast
import LinkGlobalSection

/-! Project the decoded file and the placement table into the types
of resolve_fast. The projected file slot is zero. The output index
and contribution offset come from the same map as the local lookup. -/
open Aeneas Aeneas.Std Result
open Globals Globals.bald_input_types Globals.bald_elf_abi Globals.bald_layout_placement
open Globals.bald_layout_merge_types Globals.bald_resolve_types
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 9000000

open Relr.Extracted.Reader LinkLayout LinkPlan
open alloc.vec

structure Base where
  context : GlobalResolveContext
  file : ObjectFile
  output : OutputSection
  global : Global

def Base.example : Base := by
  repeat' first | exact none | exact default | exact ⟨0⟩ | exact Nat.zero_le _ | constructor!

private def sym (r : Locals.bald_elf_abi.Sym) : Sym :=
  ⟨r.st_name,r.st_info,r.st_other,r.st_shndx,r.st_value,r.st_size⟩

private def piece (p : Locals.bald_layout_placement.Placement) : Globals.bald_layout_placement.Placement :=
  ⟨p.out_sec,p.offset⟩

private def output (b : Base) (o : Locals.bald_layout_merge_types.OutputSection) : OutputSection :=
  { b.output with addr := o.addr }

private def mapSlice {α β} (f : α → β) (s : Slice α) : Slice β :=
  .from (s.val.map f) (by simp)

private def packed (rows : Locals.bald_layout_placement.Placements) : Globals.bald_layout_placement.Placements :=
  ⟨mapSlice (fun p => ⟨p.out_sec,p.low⟩) rows.slots,rows.wide⟩

private theorem packed_rows (rows : Slice Locals.bald_layout_placement.Placement) :
    packed (Locals.bald_layout_placement.Placements.pack rows) =
      Globals.bald_layout_placement.Placements.pack (mapSlice piece rows) := by
  simp only [packed, Locals.bald_layout_placement.Placements.pack, Globals.bald_layout_placement.Placements.pack,
    LinkReference.CompactPlacement.wide, mapSlice, Slice.from_val, List.map_map, List.any_map]
  rfl

private def file (b : Base) (x : Winning.Row) : ObjectFile :=
  let input := LocalValue.source x.bytes x.obj
  { b.file with elf32 := false, shndx_ext := input.shndx_ext, symbols := mapSlice sym input.symbols }

private def one {α} (x : α) : Slice α := ⟨1,.cons x .nil,by scalar_tac⟩

def context (map : Native.SectionMap) (b : Base) (l : Layout) (x : Winning.Row) : GlobalResolveContext :=
  let layout := LocalValue.layoutFor map l x.file x.obj
  let labels := List.range layout.outsecs.val.length
  let parts := { b.context.layout.sections with
    placements := ⟨mapSlice packed layout.placements⟩
    outsecs := ⟨mapSlice (output b) layout.outsecs⟩ }
  { b.context with
    files := one (file b x)
    layout := { b.context.layout with sections := parts }
    prep := { b.context.prep with
      sec_shndx := .from (labels.map (fun i => scalar (i+1))) (by simp [labels]) } }

def winning (b : Base) (x : Winning.Row) (key : Binding.Bytes) : Global :=
  { b.global with
    «def» := .Section ⟨0#u32,scalar x.index⟩
    «name» := ⟨key,scalar key.val.length⟩ }

def viaFastAt (map : Native.SectionMap) (b : Base) (l : Layout) (x : Winning.Row) (key : Binding.Bytes)
    (index : Std.Usize) (old : Std.U64) :
    Result (Std.U64 × Std.U64) := do
  let (result,_,value) ← GlobalResolveContext.impl.resolve_fast false
    (context map b l x) index (winning b x key,old)
  match result with
  | .Ok (some record) => ok (value,record.symbol.st_size)
  | _ => fail .panic

/-- The name read from the resolved global need not be the spelling
of the physical input row. The caller also supplies the actual global
index and value left by setup. -/
theorem fastPathAt (b : Base) (index : Std.Usize) (old : Std.U64)
    {x : Winning.Row} {l : Layout} {s : Binding.Sym} {input key : Binding.Bytes}
    {map : Native.SectionMap} (valid : map.Valid l)
    (h : Input x s input) (ord : Ordinary l x s s.shndx.val)
    (inside : s.shndx.val < 0xff00) (len : key.val.length < 2^32) :
    ∃ v, viaFastAt map b l x key index old = ok (v,s.size) ∧ v.val = base l x s.shndx.val + s.value.val := by
  obtain ⟨ps,p,out,table,cell,live,placed,total⟩ := location valid ord
  let c := context map b l x
  let g := winning b x key
  let id : InputSymbolId := ⟨0#u32,scalar x.index⟩
  let entry := sym (LocalValue.symbol s)
  have entryAt : (file b x).symbols.val[(uindex id.sym).val]? = some entry := by
    simp [id,uindex,h.index,file,mapSlice,LocalValue.loaded h.read h.valid,entry]
  have sect : entry.st_shndx.val = s.shndx.val := by simp [entry,sym,LocalValue.symbol]; omega
  have kind : entry.st_info.val &&& 15 ≤ 3 := by
    have eq : s.info.val &&& 15 = s.info.val % 16 := Nat.and_two_pow_sub_one_eq_mod _ 4
    exact eq.le.trans h.kind
  have tableAt : c.layout.sections.placements.val[(uindex id.file).val]? = some (Globals.bald_layout_placement.Placements.pack (mapSlice piece ps)) := by
    change (LocalValue.layoutFor map l x.file x.obj).placements.val[0]? = some (Locals.bald_layout_placement.Placements.pack ps) at table
    rw [← packed_rows]
    simp [c,context,Vec.val,mapSlice,id,uindex,table]
  have cellAt : (mapSlice piece ps).val[entry.st_shndx.val]? = some (piece p) := by
    simp [mapSlice,sect,cell]
  have outAt : c.layout.sections.outsecs.val[(uindex (~~~ (piece p).out_sec)).val]? =
      some (output b out) := by
    simp [c,context,Vec.val,mapSlice,piece,uindex,placed]
  have number : c.prep.sec_shndx.val[(uindex (~~~ (piece p).out_sec)).val]? =
      some (scalar ((~~~ p.out_sec).val+1)) := by
    have bound := (List.getElem?_eq_some_iff.mp placed).choose
    simp [c,context,Vec.val,Vec.from,piece,uindex,bound]
  have readName : Global.impl.name g = ok key := by
    have fit : (scalar key.val.length : Std.U32).val = key.val.length :=
      (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt len)
    simp [Global.impl.name,bald_global_name.ShortBytes.impl.get,g,winning,fit]
  obtain ⟨record,run,_,size,_⟩ :=
    fast (g := g) (id := id) (c := c) (obj := file b x) rfl
      (by simp [c,context,one,id,uindex];rfl) rfl entryAt
      (by rw [sect]; exact Nat.ne_of_gt ord.positive) (by rw [sect]; exact inside)
      (by omega) (by omega) tableAt cellAt live outAt number readName index old
  refine ⟨address (output b out) (piece p) entry,?_,?_⟩
  · unfold viaFastAt
    rw [run,bind_ok]
    change ok (_,record.symbol.st_size) = _
    rw [size]; rfl
  · have small := ord.small
    simp [address,output,piece,entry,sym,LocalValue.symbol,Std.U64.size,Std.U64.numBits]
    omega

def viaFast (map : Native.SectionMap) (b : Base) (l : Layout) (x : Winning.Row) (key : Binding.Bytes) :=
  viaFastAt map b l x key 0#usize 0#u64

theorem fastPath (b : Base) {x : Winning.Row} {l : Layout} {s : Binding.Sym} {key : Binding.Bytes}
    {map : Native.SectionMap} (valid : map.Valid l)
    (h : Input x s key) (ord : Ordinary l x s s.shndx.val)
    (inside : s.shndx.val < 0xff00) (len : key.val.length < 2^32) :
    ∃ v, viaFast map b l x key = ok (v,s.size) ∧ v.val = base l x s.shndx.val + s.value.val :=
  fastPathAt b 0#usize 0#u64 valid h ord inside len

end LinkReference.GlobalValue
