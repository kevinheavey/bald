import LinkPicImageProofs
import LinkReferencePool

/-! A static PIE needs one more program header than a fixed link.
Read both views of the selected GNU properties from the completed
file, using the observed program table to locate their bytes. -/
namespace LinkReference.Pic
open LinkLayout LinkObjects Relr.Elf Relr.Mapping

def PropertyMapped (data : List Nat) (b : ByteArray) :=
  let pos := 64 + 56 * (loads b).length
  let n := data.length
  Program.linear ⟨4,pos,origin+pos,n,n⟩ 4 8 ∈ loads b ∧
  Program.linear ⟨0x6474e553,pos,origin+pos,n,n⟩ 4 8 ∈ loads b ∧
  ∀ i x, data[i]? = some x → bytes b (pos+i) = x

theorem property_written {j : Job} {entry dyn size} {b : ByteArray}
    (file : (pieDirectory j entry dyn size).Present b)
    (nonempty : j.propertyBytes.isEmpty = false) : PropertyMapped j.propertyBytes b := by
  let pos := noteStart j + 56
  let t := outputTables j pos
  have ph : loads b = programs j pos ++ [Program.linear ⟨2,dyn.file,dyn.address,size,size⟩ 6 8] :=
    read_programs_as (kind := 3) (machine := 62) (flags := 0) (osabi := t.osabi)
      (entryPoint := entry) (off := t.shoff) (count := t.allocated.length+4) fun c m =>
        file.2 c (List.mem_append_left _ (List.mem_append_left _ m))
  have off : 64 + 56 * (loads b).length = pos := by
    rw [ph]
    simp [programs,propertyPrograms,nonempty,pos,noteStart,phCount,Job.propertyCount,region_count,section_note_count]
    omega
  unfold PropertyMapped
  rw [off,ph]
  refine ⟨List.mem_append_left _ (List.mem_append_right _ ?_),
    List.mem_append_left _ (List.mem_append_right _ ?_),?_⟩
  · simp [propertyPrograms,nonempty]
  · simp [propertyPrograms,nonempty]
  exact fun _ _ atByte => literal_read (Present.append (Present.append file.2).1).2 atByte

private theorem planned {j : Job} {relax pack : Bool} {plan : Plan} {fs : Manifest}
    (ok : piePlan j relax pack = .ok (plan,fs)) :
    ∃ out e d n, plan.dir = pieDirectory out e d n ∧ out.source = j.source := by
  obtain ⟨_,_,more⟩ := bind_read ok
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,more⟩ := bind_read more
  obtain ⟨_,_,last⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  refine ⟨_,_,_,_,rfl,?_⟩
  change (withGot j relax).source = j.source
  unfold withGot
  dsimp only
  split <;> rfl

theorem link_property {opts : Options} {r : Request} {b : ByteArray}
    (ok : link opts r = .ok b) (pie : opts.pie = true) :
    ∃ j, input r = .ok j ∧ (j.propertyBytes.isEmpty = false → PropertyMapped j.propertyBytes b) := by
  obtain ⟨x,ready,_⟩ := bind_read ok
  have checked := link_correct ok
  simp only [check,ready,Bool.and_eq_true] at checked
  have valid := ((check_iff ..).mp checked.1).1
  obtain ⟨j,relax,inputs,_,made⟩ := prepared ready
  refine ⟨j,inputs,?_⟩
  simp only [produce,pie,ite_true] at made
  obtain ⟨⟨plan,fs⟩,p,done⟩ := bind_read made
  simp only [pure,Except.pure,Except.ok.injEq] at done
  subst x
  obtain ⟨out,entry,dyn,n,dir,source⟩ := planned p
  change plan.dir.Present b at valid
  rw [dir] at valid
  have same : out.propertyBytes = j.propertyBytes :=
    congrArg (fun s : LinkPlan.Source => LinkProperty.encode (LinkProperty.merged s.input)) source
  rw [← same]
  exact property_written valid

end LinkReference.Pic
