import DriverPairPages
import DriverImageOpen

/-! The GNU pair at the projected header stores. All premises concern
placement, the writer inputs or the size of the buffer before the stores.
The output bytes, table readback and successful opening are conclusions. -/
namespace LinkReference.Equivalence.DriverPairPages
open SystemLink.Meaning DriverImageOpen LinkRoutes

theorem installed {α : Type} {gs : List α} {d : Fields α}
    (shape : gs.map d.span = [(1,0,4),(0,0,5),(1,2,6)])
    (filed : ∀ g ∈ gs, 0 < d.filesz g ∧
      (d.raw g = 0 ∨ Relr.Dynamic.Place.valid (d.raw g) = true))
    (same : ∀ h ∈ gs.map d.program,
      h.segment.offset % max 1 h.align = h.segment.vaddr % max 1 h.align)
    {h : Front} {finish : Nat} (sites : Sited ⟨h.entry,finish,gs.map d.program⟩)
    {stack : SystemLink.Segment} (kind : stack.kind = 0x6474e551)
    (rows : h.rows = (gs.map d.program).map loadRow ++ [stack])
    (fixed : h.pie = false) (arch : h.machine = 62) (width : h.entry < 256^8)
    (fits : ∀ s ∈ h.rows, DriverReadPages.Fits s)
    (reserved : 288 ≤ finish) (split : finish ≤ h.shoff)
    (ordinary : 0 < h.shnum ∧ h.shnum < 0xff00)
    (old : ByteArray) (directory : h.shoff + 64*h.shnum = old.size)
    (mapped : old.size ≤ Relr.Mapping.limit)
    (p : Selection) (w : SystemLink.Meaning.Places) {point : Nat} (empty : w.startup = some (point,point)) :
    let b := write old (DriverWriters.emit 0 h.front)
    (LinkReference.loads b).filter (·.segment.kind == 1) = gs.map d.program ∧
    DriverProtectPair.wx (DriverLoadAlign.rows b) = true ∧
    ∃ f, File.open b w.startup = .ok f ∧ f.bytes = b ∧
      (Case.mk p w f).stepped = true ∧ (Case.mk p w f).pages = true := by
  intro b
  have three : gs.length = 3 := by simpa using congrArg List.length shape
  have four : h.rows.length = 4 := by simp [rows,three]
  have prod : Produced ⟨h.entry,finish,gs.map d.program⟩ h old.size := by
    refine ⟨fixed,arch,rfl,width,by rw [four]; decide,fits,?_,by rw [four]; exact reserved,
      split,ordinary,directory,mapped⟩
    refine ⟨?_,[],[stack],by simp [Other],?_,rows⟩
    · exact List.forall_mem_map.mpr (fun _ _ => rfl)
    · simp [Other,kind]
  have read := DriverImageOpen.readback sites prod old rfl
  obtain ⟨rest,bytes⟩ := h.installed old (by rw [four]; omega)
  have allRows : LinkReference.loads b = gs.map d.program ++ [Front.project stack] := by
    unfold b
    rw [(Front.table bytes (by rw [four]; decide) fits).2.2.2,rows,
      List.map_append,List.map_map,List.map_cons,List.map_nil,List.map_map]
    rfl
  obtain ⟨count,tls,loaded⟩ := table shape (stack := Front.project stack) kind allRows
  obtain ⟨wx,both⟩ := ofPass shape filed same sites.low sites.order read.headers read.kind
    count tls loaded p w empty
  obtain ⟨f,opened,eq,_⟩ := read.headers.opened point
  rw [← empty] at opened
  exact ⟨loaded,wx,f,opened,eq,both f opened⟩

#print axioms installed
end LinkReference.Equivalence.DriverPairPages
