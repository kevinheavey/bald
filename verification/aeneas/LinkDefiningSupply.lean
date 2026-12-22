import LinkDefiningGlobal

/-! Supply the full translated writer with the physical resolution,
including the original local and global symbol indices. The layout
is fixed before walking the section's relocation records. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects LinkRepair.Extracted
open LinkReference.Batch LinkReference.Dispatch LinkReference.Dispatch.Sizes
open Direct.bald_input_types
namespace LinkReference.Defining
set_option maxHeartbeats 4400000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo}
    {sec : Section} {ms : List ByteArray} {x : Action} {a : LinkPlan.Site}
    {seed : ObjectFile} {fs : Slice ObjectFile} {res base : NativeTable}
    {ss : List Keys.Shard} {route : Router} {total : Std.U32} {ps : List NamePart}
    {addr : NameAddress} {lld : Bool} {l : Layout} {out : ByteArray} {flags : Slice Std.U8}

theorem split_input (src : Origin ms p idx b f sec) (size : b.size ≤ Std.Usize.max)
    (indexed : x.indexed idx f) :
    Partitioned f ∧ (projectFile seed b f).first_global.val = firstNonlocal f := by
  obtain ⟨_,_,_,st,_,_,_,_,limit,_,_,_,total,_⟩ := tables src.2.1
  obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have present : f.table ≠ 0 := by
    intro none
    have := (anonymous_table src.2.1 none).1
    have inside := indexed.1
    simp [count,this] at inside
  have part := (declarations parsed).partition present
  have small : firstNonlocal f ≤ Std.Usize.max := by
    have := part.bound
    split at total <;> omega
  exact ⟨part,Keys.host_index small⟩

theorem Reader.tables (h : Reader lld r j addr ps ss route total seed base fs res)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (archive : r.members = .ok ms) (mem : p ∈ j.parts)
    (data : p.zeroFill = false) (src : Origin (r.regular ++ ms) p idx b f sec)
    (static : StaticFlags res flags) (ambient : Direct.ApplyInput)
    (live : a ∈ sites j.source (oracle j.source.input)) (den : x.denotes a) (indexed : x.indexed idx f) :
    @Sizes.Tables queries (profile (applyInput ambient fs res flags j idx sec).layout)
      (projectFile seed b f) res ⟨fileId j idx,x.row.sym⟩ (sizeAt j a) := by
  let _ := queries
  by_cases loc : x.row.sym.val < firstNonlocal f
  · have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)
    obtain ⟨part,first⟩ := split_input (seed := seed) src size indexed
    obtain ⟨_,parsed,_⟩ := src.2.2.2.2.2.2.2.1
    refine .fromLocal ?_ (local_entry ready image archive src.1 src.2.1 size (declarations parsed)
      part live den indexed loc seed _)
    change (index x.row.sym).val < (projectFile seed b f).first_global.val
    rwa [Keys.wide,first]
  obtain ⟨gi,g,row,winner⟩ :=
    h.global_entry ready host fits archive mem data src den indexed (Nat.le_of_not_gt loc)
  refine .fromGlobal row winner h.aliases ⟨?_⟩
  exact static _ _ row.winner

theorem Reader.provides (h : Reader lld r j addr ps ss route total seed base fs res)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (archive : r.members = .ok ms) (mem : p ∈ j.parts)
    (data : p.zeroFill = false) (src : Origin (r.regular ++ ms) p idx b f sec)
    (static : StaticFlags res flags) (ambient : Direct.ApplyInput) (s : Symbols) :
    Provides j l idx f s (applyInput ambient fs res flags j idx sec) := by
  have useSite := h.files.atSection h.slots ready fits mem archive src ambient flags
  intro a live x den indexed t _ addressed
  refine ⟨⟨_,useSite.present,?_⟩,rfl⟩
  intro tag
  rw [useSite.obj,required_size den addressed tag]
  exact ⟨useSite.site,h.tables ready image host fits archive mem data src static ambient live den indexed⟩

end LinkReference.Defining
