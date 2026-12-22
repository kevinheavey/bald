import LinkEagerContext

/-! Invert a file-global ID to locate both a selected definition
and its computed value. The addresses agree even if the old
file-local view picked a different representative of that name. -/
open Aeneas Aeneas.Std Result LinkObjects LinkLayout LinkPlan LinkResolve
open LinkReference.Batch LinkReference.Defining
open _root_.Slots _root_.Slots.bald_input_types _root_.Slots.bald_resolve_types
namespace LinkReference.Eager
set_option maxRecDepth 16384
set_option maxHeartbeats 4100000

variable {r : Request} {j : Job} {l : Layout} {fs : Slice InputFile}
    {addr : NameAddress} {ps : List NamePart} {res : NativeTable}
    {choose : SelectorFn} {b : Slots.Base} {place : Placements} {c : FileSymbolContext}
    {s : Symbols} {n id m : Std.U32} {o v : Option Destination}

theorem agrees (base : Slots.Base) (fields : Fields s id m (v.getD Binding.nullTarget))
    (owner : s.owners.val[id.val]? = some m) (found : s.rows[m.val]? = some o) :
    address v = address o := by
  obtain ⟨_,old,_⟩ := fields.1 base
  have eq := old.address
  change (s.byGlobal (fun k => (s.rows[k.val]?.join.getD Binding.nullTarget).address)).val[
    (Slots.index id).val]?.getD 0#u64 = _ at eq
  simpa [address,Symbols.byGlobal,Slots.index,owner,found] using eq.symm

def Values (ps : List NamePart) (choose : SelectorFn) (r : Request) (j : Job)
    (l : Layout) (addr : NameAddress) (s : Symbols) :=
  ∀ id ∈ s.row.val, ∃ v m, (nameTargets ps choose r j l addr)[id.val]? = some v ∧
    s.owners.val[id.val]? = some m ∧ Fields s id m (v.getD Binding.nullTarget)

theorem Tables.live (h : Tables b place fs res ps choose r j l addr c)
    (values : Values ps choose r j l addr s)
    (hit : s.rows[n.val]? = some o) (gl : s.firstGlobal.val ≤ n.val) :
    ∃ g, Slots.Live c (s.redirect n) g (address o) ∧ Slots.StaticDefinition c g.def := by
  obtain ⟨v,m,atVal,owner,fields⟩ := values _ (List.mem_of_getElem? (Symbols.globalId hit gl))
  obtain ⟨k,chosen,found⟩ := s.preserves hit gl
  cases Option.some.inj (chosen.symm.trans owner)
  have same := agrees b fields chosen found
  have inside : (s.redirect n).val < res.globals.slice.val.length := by
    change (s.redirect n).val < res.globals.val.length
    rw [← h.count,h.values,List.length_map]
    exact (List.getElem?_eq_some_iff.mp atVal).choose
  obtain ⟨g,atGlobal,copy⟩ := h.globals.slot _ _ (List.getElem?_eq_getElem inside)
  have valid := copy.valid b.file c h.files
  refine ⟨g,⟨?_,?_,?_,valid.resolved⟩,valid⟩
  · simp [Slots.swept,h.kept]
  · rw [Keys.wide]
    exact atGlobal
  · rw [Keys.wide,h.values,List.getElem?_map,atVal,Option.map_some]
    exact same

end LinkReference.Eager
