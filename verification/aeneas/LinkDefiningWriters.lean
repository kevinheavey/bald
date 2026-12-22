import LinkDefiningSupply

/-! Run the translated fresh writer with the shared resolution.
The physical SIZE lookup fixes the file-global slice. Any address
table that provides the corresponding values can serve the fresh
writer. Both writers produce the full loaded section. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkRepair.Extracted Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Binding
open Direct.bald_input_types
namespace LinkReference.Defining
set_option maxHeartbeats 4500000
set_option maxRecDepth 16384

def Writes (ss : List Keys.Shard) (route : Router) (choose : SelectorFn)
    (r : Request) (j : Job) (l : Layout) (out : ByteArray)
    (fs : Slice ObjectFile) (res : NativeTable) :=
  ∃ ms, r.members = .ok ms ∧
    ∀ p ∈ j.parts, (p.zeroFill ∧ ZeroStorage l out p) ∨
      ∃ idx b f sec, Origin (r.regular ++ ms) p idx b f sec ∧
        p.zeroFill = false ∧ LinkArrays.initialized sec.kind ∧
        ∃ (size : b.size ≤ Std.Usize.max) (fits : sec.size ≤ Std.Usize.max),
          ∀ g, ∃ s : Symbols, SameRows s (collect choose j l g idx b f) ∧
            res.file_globals.val[(fileId j idx).val]? = some s.row ∧
            Reads ss (labelsFor route r idx) idx f choose j l g s ∧
            ∃ dst : Buffer, dst.val.length = p.size ∧
              (contents dst).map some = memory out (atId l p.block.id).address p.size ∧
              runRows (.repair s) l p.block.id (sec.flags &&& 4 != 0) idx b f size
                (rowOffsets f sec) (table b sec fits) = ok (some dst) ∧
              ∀ flags, StaticFlags res flags → ∀ ambient values, SuppliesValues s values →
                runRows (.fresh (applyInput ambient fs res flags j idx sec) values)
                  l p.block.id (sec.flags &&& 4 != 0) idx b f size
                  (rowOffsets f sec) (table b sec fits) = ok (some dst)

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {l : Layout} {out : ByteArray}
    {seed : ObjectFile} {fs : Slice ObjectFile} {res base : NativeTable}
    {ws : List Keys.Work} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {ps : List NamePart} {addr : NameAddress} {lld : Bool} {choose : SelectorFn}

theorem Reader.writes (h : Reader lld r j addr ps (ws.map Keys.Work.shard) (d.route n)
      total seed base fs res)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (dir : Batch.Directory (ws.map Keys.Work.shard) d n r j total bs t)
    (written : WritesFrom ws (labelsFor (d.route n) r) choose r j l out total bs t) :
    Writes (ws.map Keys.Work.shard) (d.route n) choose r j l out fs res := by
  obtain ⟨ms,archive,parts⟩ := written
  refine ⟨ms,archive,?_⟩
  intro p mem
  rcases parts p mem with zero | ⟨idx,b,f,sec,src,data,kind,xs,routed,size,enough,write⟩
  · exact .inl zero
  refine .inr ⟨idx,b,f,sec,src,data,kind,size,enough,?_⟩
  intro g
  obtain ⟨s,same,_,store,_,read,dst,run,len,bytes⟩ := write g
  have pos : (Defining.files j)[(fileId j idx).val]? = some idx :=
    (identify (index := 0) fits (active_part ready mem src) (by decide)).2.2.1
  obtain ⟨row,slot,ids⟩ := h.slots.slot _ _ pos
  have equal : row = s.row := by
    apply Slice.ext
    exact ids.trans (dir.writer routed store).symm
  refine ⟨s,same,by rw [← equal]; exact slot,read,dst,len,bytes,run _ .repair,?_⟩
  intro flags static ambient values supplied
  have provided : Provides j l idx f s (applyInput ambient fs res flags j idx sec) :=
    h.provides ready image host fits archive mem data src static ambient s
  exact (run.supplied provided supplied).1

end LinkReference.Defining
