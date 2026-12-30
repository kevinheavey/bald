import LinkReferenceScriptProofs
import LinkReferenceRuntime

/-! Relate script execution to the load map of a candidate ELF file.
The producer can choose its own segment boundaries and file offsets,
and the section directory can be absent. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects LinkPlan Relr.Dynamic Relr.Mapping Relr.Elf

def MappedPiece (l : Layout) (b : ByteArray) (x : Piece) (shared : Bool := false) : Prop :=
  let base := atId l x.part.block.id
  base.address = x.addr ∧ Placement (roles shared (loads b)) x.part base ∧
  ∀ i < x.part.size,
    let pos := x.addr + i
    if x.part.zeroFill then
      offsetOf (segments b) pos = none ∧ loadedByte (segments b) (bytes b) pos = some 0
    else
      offsetOf (segments b) pos = some (base.file + i) ∧
      loadedByte (segments b) (bytes b) pos = some (bytes b (base.file + i))

variable {j : Job} {l : Layout} {b : ByteArray} {machine : Nat}

private theorem mapped_piece (ok : Mapping j l b machine) {x : Piece} (m : x.part ∈ j.parts)
    (pos : (atId l x.part.block.id).address = x.addr) : MappedPiece l b x j.options.sharedCode := by
  unfold MappedPiece
  intro base
  have houses := ok.2.2.2.2 x.part m
  refine ⟨pos,houses,?_⟩
  intro i inside
  have positive : 0 < x.part.size := by omega
  obtain ⟨h,mem,load,_,lo,span,_⟩ := houses.load positive
  dsimp only
  rw [← pos]
  split
  · rename_i zero
    rw [ite_eq_left zero] at span
    exact bss (mapped ok) (segment_roles mem) load
      (Nat.le_trans span.1 (Nat.le_add_right ..))
      (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) span.2.1) _
  · rename_i file
    rw [ite_eq_right file,coordinate,ite_eq_right (Nat.ne_of_gt positive)] at span
    apply loaded_range (mapped ok) _ (bytes b) i inside
    exact (certified_iff (mapped ok)).mpr
      ⟨h.segment,segment_roles mem,load,lo,by omega,span.1,span.2.symm⟩

/-- Across all supported machines, a script accepted by the load audit
executes with the candidate's header size. Every selected input maps at
its scripted address with the required permissions and alignment. Each
byte is either backed at its assigned file offset or supplied as zero. -/
theorem audited_placement (ok : Mapping j l b machine) {src : String}
    (source : j.options.script = some src) :
    ∃ cs, ∃ out : Plan j.parts, Script.script src = some cs ∧
      replay src j (tableSize b) = some out ∧
      (let ctx := globals j cs
       let cmds := placedCommands j cs
       Execution ctx (checkedEnv ctx (initial ctx src (tableSize b)) j.parts cmds out)
         (orderedInputs j.parts cmds) cmds out.groups out.symbols) ∧
      ∀ g ∈ out.groups, ∃ a, g.requested = some a ∧
        ∀ x ∈ place a g.parts g.padding, MappedPiece l b x j.options.sharedCode := by
  have atScript := ok.2.1.2.2.2 src source
  obtain ⟨out,replayed⟩ := Option.isSome_iff_exists.mp atScript.1
  have positions := atScript.2 out replayed
  have run := replayed
  simp only [replay,Script.bind_ok] at run
  obtain ⟨cs,parsed,_,_,_,walked,_,_,eq⟩ := run
  cases eq
  obtain ⟨_,fixed,steps⟩ := planned (strict_execution walked)
  refine ⟨cs,out,parsed,replayed,steps,?_⟩
  intro g mem
  obtain ⟨a,req⟩ := Option.isSome_iff_exists.mp (fixed g mem)
  refine ⟨a,req,?_⟩
  intro x part
  apply mapped_piece ok _ (positions g mem a req x part)
  apply out.perm.mem_iff.mp
  refine List.mem_flatMap.mpr ⟨g,mem,?_⟩
  rw [← preserved a g.parts g.padding]
  exact List.mem_map_of_mem part

end LinkReference.Packing.ScriptLayout
