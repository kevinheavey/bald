import DriverBindingOffersHome
import DriverRepeatedPaths

/-! Direct file positions. The reference prepends one synthetic command
object. It contributes no physical slot or occurrence of an input path. -/
namespace DriverResolvedHome
open DriverBindingOffers BaldStage LinkObjects SystemLink SystemLink.Meaning SystemLink.Stages
variable {α : Type} [bald_output_apply_types.Foreign α]
  {d : Demand} {raw : List ByteArray} {us : List (Parsed α)} {m : Match}
  {i : LinkResolve.Input} {ps : List LinkObjects.Part} {opt : LinkOptions}

/-- The entire selected sequence, including the synthetic object. No
condition about selection order or uniqueness is needed from the caller. -/
theorem slots (a : Direct d raw us m) (ordinary : d.mode = .ordinary)
    (decoded : Decoded d opt i ps) (empty : i.archive = []) :
    (LinkResolve.select i).map LinkResolve.Object.fileSlot = none :: m.slots.map some := by
  obtain ⟨ms,ys,members,ok⟩ := decoded.read
  obtain ⟨ms',members',rfl⟩ := a.contents
  obtain rfl := Except.ok.inj (members.symm.trans members')
  have reading : d.reading = .reference := by rw [LinkReference.Equivalence.Demand.reading,ordinary]
  rw [reading] at ok
  obtain ⟨os,front,back,len,rows⟩ := decode_sources ok
  have all := List.take_append_drop d.request.regular.length os
  rw [← back,empty,List.append_nil] at all
  rw [LinkResolve.select,empty,List.length_nil,LinkResolve.drain,front,all,a.slots,← a.length]
  change none :: os.map LinkResolve.Object.fileSlot = none :: _
  congr 1
  apply List.ext_getElem?
  intro f
  rw [List.getElem?_map,List.getElem?_map]
  by_cases lt : f < (d.request.regular ++ ms).length
  · obtain ⟨o,_,obj,_,_,decl,_⟩ := rows f _ (List.getElem?_eq_getElem lt)
    rw [obj,List.getElem?_range lt,Option.map_some,Option.map_some,decl.fileSlot]
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by rw [List.length_range]; omega)]
    rfl

/-- Labels are computed from the input paths in direct order. Repeated
paths get distinct ordinals, even when the file contents coincide. -/
def labels (paths : List String) : Labels := fun f => (Chosen.numbered paths)[f]!

theorem label {paths suffix : List String} {p : Selection}
    (order : (p.link.source.files.map (·.path)).toList = paths ++ suffix)
    {f : Nat} (lt : f < paths.length) : labels paths f = Chosen.called p f := by
  have within : f < (paths ++ suffix).length := by simp; omega
  have hit := Chosen.numbered_get (paths ++ suffix) f within
  rw [List.getElem_append_left lt,List.take_append_of_le_length (Nat.le_of_lt lt),
    ← Chosen.numbered_get paths f lt] at hit
  have valid : f < (Chosen.numbered paths).length := by rwa [Chosen.numbered_length]
  rw [List.getElem?_eq_getElem valid] at hit
  obtain ⟨ok,same⟩ := Array.getElem?_eq_some_iff.mp
    (show (Chosen.units p)[f]? = some (Chosen.numbered paths)[f] from by
      rw [Chosen.units,List.getElem?_toArray,order,hit])
  rw [labels,Chosen.called,getElem!_pos (Chosen.numbered paths) f valid,getElem!_pos (Chosen.units p) f ok,same]

#print axioms slots
#print axioms label
end DriverResolvedHome
