import LinkReadyTarget

/-! For a slot that either ELF writer can inspect, evaluating the
physical name from the joined array gives exactly the destination
used in the eager address loop and the size reader. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader Relr.Elf Relr.Elf.Objects
open LinkObjects LinkLayout LinkPlan LinkResolve
open bald_resolve_binding.bald_resolve_types
namespace LinkReference.Batch
set_option maxHeartbeats 3700000
set_option maxRecDepth 8192

variable {d : NameData} {n : Std.Usize} {r : Request} {j : Job} {flags : InputRow → Std.U32}
    {ss : List Keys.Shard} {total : Std.U32} {bs : Keys.Bases} {t : Keys.Table}
    {fs : List PackedFile} {ps : List NamePart} {choose : SelectorFn} {l : Layout}
    {ms : List ByteArray} {p : Part} {idx : Nat} {b : ByteArray} {f : FileInfo} {sec : Section}
    {g : Global} {s : Symbols} {id : Std.U32}

theorem NameParts.destination (h : NameParts d n r j flags fs ss bs t ps)
    (dir : Directory ss d n r j total bs t) (ready : prepare r = .ok j)
    (fixed : StableTarget choose j l) (addr : NameAddress)
    (archive : r.members = .ok ms) (mem : p ∈ j.parts) (data : p.zeroFill = false)
    (src : Origin (r.regular ++ ms) p idx b f sec)
    (reads : Reads ss (labelsFor (d.route n) r idx) idx f choose j l g s) (seen : id ∈ s.row.val) :
    (nameTargets ps choose r j l addr)[id.val]? =
      (destinations ss (meaning (d.route n) r j) choose j l g)[id.val]? := by
  obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp seen
  obtain ⟨q,_,atRow,lookup,_⟩ := reads i id slot
  have lt := (List.getElem?_eq_some_iff.mp lookup).1
  rw [Keys.sequence_length,← dir.alloc.count] at lt
  obtain ⟨word,y,live,_,atName,eq,atLabel⟩ := h.inverse dir lt
  cases Option.some.inj (lookup.symm.trans atLabel)
  rw [labelsFor,input_names archive src,List.getElem?_map] at atRow
  obtain ⟨x,hit,route⟩ := Option.map_eq_some_iff.mp atRow
  have selected : spellingOf word ∈ spellings r j := by rw [eq]; exact List.mem_map_of_mem live
  have present := participates archive mem data src (List.mem_of_getElem? hit)
  have query := name_query ready dir.faith present route selected
  simp only [nameTargets,destinations,List.getElem?_map,atName,atLabel,Option.map_some,query]
  rw [fixed _ g]

def Supplies (ps : List NamePart) (ss : List Keys.Shard) (route : Router) (choose : SelectorFn)
    (r : Request) (j : Job) (l : Layout) (addr : NameAddress) :=
  ∀ ms, r.members = .ok ms → ∀ p ∈ j.parts, p.zeroFill = false →
    ∀ idx b f sec, Origin (r.regular ++ ms) p idx b f sec →
      ∀ g s, Reads ss (labelsFor route r idx) idx f choose j l g s →
        ∀ id ∈ s.row.val, ∃ o m, (nameTargets ps choose r j l addr)[id.val]? = some o ∧
          s.owners.val[id.val]? = some m ∧ Fields s id m (o.getD Binding.nullTarget)

theorem NameParts.supplies {ws : List Keys.Work} {out : ByteArray}
    (h : NameParts d n r j flags fs (ws.map Keys.Work.shard) bs t ps)
    (dir : Directory (ws.map Keys.Work.shard) d n r j total bs t) (ready : prepare r = .ok j)
    (fixed : StableTarget choose j l)
    (img : ScannedImage ws emptyBases (d.route n) choose r j l out) (addr : NameAddress) :
    Supplies ps (ws.map Keys.Work.shard) (d.route n) choose r j l addr := by
  intro ms archive p mem data idx b f sec src g s reads id seen
  rw [h.destination dir ready fixed addr archive mem data src reads seen]
  exact (img.shared ms archive p mem data idx b f sec src).2 g s reads id seen

end LinkReference.Batch
