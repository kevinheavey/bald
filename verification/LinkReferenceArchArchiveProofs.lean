import LinkReferenceArchArchive
import LinkReferenceSequenceProofs

namespace LinkReference.Arch
open LinkObjects LinkResolve Relr.Elf

/-- The same indexed member order supplies both winner selection and
the object bytes ultimately passed to instruction relaxation. -/
theorem advance_exact {arch opt reg libs out} :
    advance arch opt reg libs = .ok out ↔
    ∃ files units i parts abs picked added,
      archiveGroup reg.length libs .reference (reader arch opt) = .ok files ∧
      (reg ++ files).indexed.mapM (fun (idx,b) => reader arch opt idx b .reference) = .ok units ∧
      assemble reg.length opt .reference units = .ok (i,parts,abs) ∧
      (Got.supply i).extraction ((Got.supply i).regular ++ picked) ∧
      Sequence.Copies reg.length files picked added ∧
      out = reg ++ added := by
  constructor
  · intro ok
    obtain ⟨files,read,more⟩ := bind_read ok
    obtain ⟨units,parsed,more⟩ := bind_read more
    obtain ⟨⟨i,parts,abs⟩,assembled,next⟩ := bind_read more
    obtain ⟨added,bytes,done⟩ := bind_read next
    cases done
    obtain ⟨picked,e,_⟩ := Sequence.suffix ((select_exact (Got.supply i) _).mp rfl)
    refine ⟨files,units,i,parts,abs,picked,added,read,parsed,assembled,
      (select_exact _ _).mp e,Sequence.copies_exact.mp ?_,rfl⟩
    simpa [e] using bytes
  · rintro ⟨files,units,i,parts,abs,picked,added,read,parsed,assembled,trace,bytes,rfl⟩
    simp [advance,search,read,parsed,assembled,(select_exact _ _).mpr trace,
      Sequence.copies_exact.mpr bytes,Bind.bind,Except.bind,pure,Except.pure]

/-- Each newly extracted file comes from a physical archive member,
with its own input number, and passed the selected machine's decoder. -/
theorem advance_physical {arch opt reg libs out k b}
    (ok : advance arch opt reg libs = .ok out) (data : out[reg.length+k]? = some b) :
    ∃ a ∈ libs, ∃ r, a.Physical false r b ∧
      ∃ idx u, reader arch opt idx b .reference = .ok u := by
  obtain ⟨files,_,_,_,_,_,_,read,_,_,_,copies,rfl⟩ := advance_exact.mp ok
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left] at data
  obtain ⟨_,_,_,_,slot⟩ := copies.backed data
  obtain ⟨_,a,_,_,r,mem,_,directory,_,localSlot⟩ := archive_slot read slot
  obtain ⟨physical,u,parsed⟩ := Archive.occurrence directory localSlot
  exact ⟨a,List.mem_of_getElem? mem,r,physical,_,u,parsed⟩

end LinkReference.Arch
