import LinkDefiningLocal

/-! Identify the use-site file, symbol and global number from
a live nonlocal relocation and the files selected by extraction.
The row and the SIZE winner then refer to the shared resolution. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects
open LinkReference.Batch LinkReference.Dispatch LinkReference.Dispatch.Sizes
open Direct.bald_input_types Direct.bald_resolve_types
namespace LinkReference.Defining
set_option maxHeartbeats 3800000
set_option maxRecDepth 16384

variable {r : Request} {j : Job} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo}
    {sec : Section} {ms : List ByteArray} {x : Action} {a : LinkPlan.Site}

theorem global_action (ready : prepare r = .ok j) (host : Binding.InMemory r)
    (archive : r.members = .ok ms) (mem : p ∈ j.parts) (data : p.zeroFill = false)
    (src : Origin (r.regular ++ ms) p idx b f sec)
    (den : x.denotes a) (indexed : x.indexed idx f) (gl : firstNonlocal f ≤ x.row.sym.val) :
    ∃ y ∈ activeRows r j, y.file = idx ∧ symbolIndex r y = ok x.row.sym ∧
      a.key = some (key y.spelling.bytes) := by
  let i := x.row.sym.val - firstNonlocal f
  have atSym : x.row.sym.val = firstNonlocal f + i := (Nat.add_sub_of_le gl).symm
  have inside : i < (names f).length := by
    have := indexed.1
    simp only [count,names,List.length_map,List.length_drop,Array.length_toList] at this ⊢
    omega
  have hit := List.getElem?_eq_getElem inside
  let y : InputRow := ⟨idx,i,(names f)[i]⟩
  have pos : (inputNames r idx)[i]? = some y.spelling := by
    simp only [inputNames,archive,src.1,src.2.1]; exact hit
  have active : y ∈ activeRows r j := by
    have same := origin_index src
    rw [← same] at pos
    have row := used_row ready mem data pos
    rw [same] at row
    exact row
  obtain ⟨n,run,other,bytes,obj,seen,get,read,offset,_,query⟩ := absolute_slot ready host active
  cases Except.ok.inj (seen.symm.trans archive)
  cases Option.some.inj (get.symm.trans src.1)
  cases Except.ok.inj (read.symm.trans src.2.1)
  have same : n = x.row.sym := UScalar.eq_of_val_eq (offset.trans atSym.symm)
  refine ⟨y,active,rfl,by rw [← same]; exact run,?_⟩
  change symbolAt idx f n.val = y.spelling.query at query
  rw [same,indexed.2] at query
  exact den.2.2.2.2.2.1.symm.trans (congrArg Prod.fst query)

variable {seed : ObjectFile} {fs : Slice ObjectFile} {res base : NativeTable}
    {ss : List Keys.Shard} {route : Router} {total : Std.U32} {ps : List NamePart}
    {addr : NameAddress} {lld : Bool} {l : Layout} {out : ByteArray}

theorem Reader.global_entry (h : Reader lld r j addr ps ss route total seed base fs res)
    (ready : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (fits : FitsFiles j) (archive : r.members = .ok ms) (mem : p ∈ j.parts)
    (data : p.zeroFill = false) (src : Origin (r.regular ++ ms) p idx b f sec)
    (live : a ∈ sites j.source (oracle j.source.input)) (den : x.denotes a)
    (indexed : x.indexed idx f) (gl : firstNonlocal f ≤ x.row.sym.val) :
    ∃ gi g, Row (projectFile seed b f) res ⟨fileId j idx,x.row.sym⟩ gi g ∧
      @Winner queries fs res gi g.def (sizeAt j a) := by
  obtain ⟨y,active,file,symbol,named⟩ := global_action ready host archive mem data src den indexed gl
  obtain ⟨id,obj,word,g,used,_⟩ := h.use y active
  have atId := Result.ok_injective (used.read.symm.trans symbol)
  have same : id.file = fileId j idx := by
    have made := (identify fits (active_file active) id.sym.bv.isLt).1
    rw [← file]
    exact congrArg SourceId.InputSymbolId.file (Result.ok_injective (used.number.symm.trans made))
  have hit := used.selected
  rw [file] at hit
  have atObj := h.files.entry _ _ _ _ _ hit archive src.1 src.2.1
  have copied := Option.some.inj (used.loaded.symm.trans atObj)
  refine ⟨Keys.idFor ss (route y.spelling.bytes),g,?_,?_⟩
  · rw [← copied,← atId,← same]
    exact used.row
  · have view := used.chosen.winner
    rw [used.spelling] at view
    rw [sizeAt,named,Option.bind_some]
    exact view.size rfl ready image host fits h.files live named h.empty

end LinkReference.Defining
