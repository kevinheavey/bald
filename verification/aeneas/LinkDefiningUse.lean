import LinkDefiningIds

/-! Recover the use-site ID in the compact file table. Check the
nonlocal boundary of that same object and read its suffix slot.
This supplies all three indices used by Rust's symbol_size. -/
open Aeneas Aeneas.Std Result LinkObjects LinkResolve
open LinkReference.Batch LinkReference.Dispatch.Sizes
open Direct.bald_input_types Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {packed : List PackedFile} {ps : List NamePart} {lld : Bool} {addr : NameAddress}
    {seed : ObjectFile} {fs : Slice ObjectFile} {ids : Vectors} {gs : Slice Global}
    {x : InputRow} {pos : Std.U32}

theorem Loaded.useSlot (table : Loaded seed r j fs) (fits : FitsFiles j)
    (mem : x ∈ activeRows r j) (slot : PhysicalSlot r x pos) :
    let id := idOf j x.file pos.val
    sourceId j x.file pos.val = ok id ∧ (files j)[id.file.val]? = some x.file ∧ id.sym = pos ∧
      ∃ obj, fs.val[id.file.val]? = some obj ∧ pos.val = obj.first_global.val + x.index := by
  intro id
  obtain ⟨create,_,hit,num⟩ := identify fits (active_file mem) pos.bv.isLt
  obtain ⟨ms,b,f,archive,member,read,offset,_⟩ := slot
  refine ⟨create,hit,UScalar.eq_of_val_eq num,_,table.entry _ _ _ _ _ hit archive member read,?_⟩
  have bound : firstNonlocal f < 2^32 := by
    have hp : pos.val < 2^32 := pos.bv.isLt
    omega
  rw [projectFile,Keys.host_index (fits_host bound)]
  exact offset

structure Use (r : Request) (j : Job) (addr : NameAddress) (fs : Slice ObjectFile)
    (res : NativeTable) (x : InputRow) (gi : GlobalId) (id : SourceId.InputSymbolId)
    (obj : ObjectFile) (word : Binding.Bytes) (g : Global) : Prop where
  read : symbolIndex r x = ok id.sym
  physical : PhysicalSlot r x id.sym
  number : sourceId j x.file id.sym.val = ok id
  selected : (files j)[id.file.val]? = some x.file
  loaded : fs.val[id.file.val]? = some obj
  spelling : spellingOf word = x.spelling.bytes
  chosen : Chosen r j addr word g
  row : Row obj res (direct id) gi g

theorem Resolved.use (h : Resolved lld r j addr ps total gs) (fits : FitsFiles j)
    (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (parts : NameParts d n r j flags packed ss bs t ps) (dir : Batch.Directory ss d n r j total bs t)
    (table : Loaded seed r j fs) (rows : Indexed ss (d.route n) r j ids)
    (res : NativeTable) (mem : x ∈ activeRows r j) :
    let gi := Keys.idFor ss (d.route n x.spelling.bytes)
    ∃ id obj word g, Use r j addr fs (install res gs ids) x gi id obj word g := by
  intro gi
  obtain ⟨pos,read,slot⟩ := absolute_slot ready host mem
  let id := idOf j x.file pos.val
  obtain ⟨made,hit,num,obj,atObj,offset⟩ := table.useSlot fits mem slot
  obtain ⟨row,atFile,same⟩ := rows.slot _ _ hit
  obtain ⟨word,atName,bytes,_⟩ := parts.row dir mem
  obtain ⟨g,atGlobal,_,chosen⟩ := h.slot gi.val word atName
  refine ⟨id,obj,word,g,?_,?_,?_,hit,atObj,bytes,chosen,?_,⟨row,?_,?_⟩,?_⟩
  · rw [show id.sym = _ from num]; exact read
  · rw [show id.sym = _ from num]; exact slot
  · rw [show id.sym = _ from num]; exact made
  · rw [Keys.wide,show (direct id).sym = _ from num,offset]
    omega
  · rw [Keys.wide]; exact atFile
  · rw [Keys.wide,show (direct id).sym = _ from num,offset,Nat.add_sub_cancel_left,same]
    exact (dir.row mem).1
  · rw [Keys.wide]; exact atGlobal

end LinkReference.Defining
