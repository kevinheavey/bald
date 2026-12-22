import LinkReferenceInput

/-! Sizing a script during construction and replaying it during audit
use exactly the same program header count for a canonical image. -/
namespace LinkReference.Packing.ScriptLayout
open LinkObjects LinkPlan Relr.Dynamic

theorem solved {extra : Nat} {ctx : Globals} {src : String} {ps : List Part} {cmds : List Script.Command} {out : Plan ps}
    (ok : solve ctx src ps cmds extra = some out) :
    execute ctx (initial ctx src (headerSize ((runs out.groups).length + extra))) ps cmds = some out := by
  unfold solve at ok
  split at ok
  · rename_i used
    obtain ⟨n,_,accepted⟩ := List.exists_of_findSome?_eq_some ok
    obtain ⟨p,run,accepted⟩ := Script.bind_ok.mp accepted
    obtain ⟨_,same,accepted⟩ := Script.bind_ok.mp accepted
    obtain ⟨_,_,accepted⟩ := Script.bind_ok.mp accepted
    cases accepted
    have size : (runs out.groups).length = n := eq_of_beq (Script.guard_ok same)
    simpa only [initial,used,ite_true,size] using run
  · rename_i unused
    simpa only [initial,ite_eq_right unused] using ok

/-- Recover the exact size used in the script from e_ehsize,
e_phentsize and e_phnum in the emitted image. -/
theorem read_header_size {j : Job} {b : ByteArray} {machine flags : Nat} (image : Executable j b machine flags) :
    headerSize ((runs (design j).groups).length + j.extraHeaders + noteCount j) =
      Relr.Elf.number b 52 2 + Relr.Elf.number b 54 2 * Relr.Elf.number b 56 2 := by
  have eh : Relr.Elf.number b 52 2 = 64 :=
    headRead (c := ⟨52,2,64⟩) image (by simp [elfHeader])
  have ent : Relr.Elf.number b 54 2 = 56 :=
    headRead (c := ⟨54,2,56⟩) image (by simp [elfHeader])
  have ph : Relr.Elf.number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) image (by simp [elfHeader])
  rw [eh,ent,ph,program_count]
  rfl

theorem replayed_size {j : Job} {b : ByteArray} {src : String}
    (size : headerSize ((runs (design j).groups).length + j.extraHeaders + noteCount j) = tableSize b)
    (fit : ScriptFit j) (source : j.options.script = some src) :
    replay src j (tableSize b) = some (design j) := by
  obtain ⟨p,pass⟩ := Option.isSome_iff_exists.mp fit.1
  have same : design j = p := by simp [design,pass]
  rw [proposed,source] at pass
  simp only [plan,Script.bind_ok] at pass
  obtain ⟨_,_,cs,parsed,_,valid,_,run,_,arrays,eq⟩ := pass
  cases eq
  have noNotes : noteCount j = 0 := by simp [noteCount,source]
  rw [← size,same,noNotes,Nat.add_zero]
  have walked := solved run
  simp only [Nat.zero_add] at walked
  simp [replay,parsed,walked,Script.guard_ok valid,Script.guard_ok arrays,guard]

theorem replayed {j : Job} {b : ByteArray} {src : String}
    {machine flags : Nat} (image : Executable j b machine flags) (fit : ScriptFit j) (source : j.options.script = some src) :
    replay src j (tableSize b) = some (design j) :=
  replayed_size (read_header_size image) fit source

theorem positions {j : Job} {b : ByteArray} {machine flags : Nat} (image : Executable j b machine flags) (fit : ScriptFit j) :
    ScriptAt j (layout j) (tableSize b) := by
  intro src source
  simp only [replayed image fit source,Option.isSome_some,true_and,Option.mem_some_iff,
    forall_eq']
  intro g mem a req x inside
  rw [← output_groups] at mem
  obtain ⟨s,row,rfl⟩ := List.mem_map.mp mem
  have start := fit.2.1 s row a req
  rw [← start] at inside
  obtain ⟨i,h,rfl⟩ := List.getElem_of_mem row
  have atRow : (i,(outputs j)[i]) ∈ (outputs j).indexed :=
    List.mk_mem_indexed_iff_getElem?.mpr (List.getElem?_eq_getElem h)
  have slot : (⟨i,(outputs j)[i],x⟩ : Slot) ∈ slots j :=
    List.mem_flatMap.mpr ⟨_,atRow,List.mem_map_of_mem inside⟩
  exact congrArg Base.address (address image.2.placed slot)

end LinkReference.Packing.ScriptLayout
