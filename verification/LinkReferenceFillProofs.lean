import LinkReferenceRuntime

/-! The canonical image and every accepted alternate mapping supply
each patterned byte through the loader, even without a section table. -/
namespace LinkReference.ScriptFill
open LinkObjects Packing Relr.Dynamic.Script Relr.Elf Relr.Mapping LinkPlan

theorem loaded {j : Job} {l : Layout} {b : ByteArray} {machine : Nat}
    (ok : Mapping j l b machine) {src : String} (script : j.options.script = some src)
    {p : Plan j.parts} (replayed : ScriptLayout.replay src j (ScriptLayout.tableSize b) = some p)
    {g : Group} (group : g ∈ p.groups) {x : Fill.Span} (gap : x ∈ g.fills)
    {i : Nat} (lt : i < x.size) :
    loadedByte (segments b) (bytes b) (x.addr+i) = some (Fill.byte x.pattern i) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,filled⟩ := ok.1
  obtain ⟨h,mem,kind,_,lo,hi,read⟩ := filled src script p replayed g group x gap
  have safe := mapped ok
  have range : mapRange (segments b) b.size x.addr x.size =
      some (h.segment.offset + (x.addr-h.segment.vaddr)) :=
    (certified_iff safe).mpr
      ⟨h.segment,List.mem_map_of_mem mem,kind,lo,by omega,hi,rfl⟩
  exact (loaded_range safe range (bytes b) i lt).2.trans
    (congrArg some (read i (List.mem_range.mpr lt)))

end LinkReference.ScriptFill
