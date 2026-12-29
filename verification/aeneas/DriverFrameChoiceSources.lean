import DriverDomainNamesSelection

/-! The binner visits the whole directory, before consulting the discard mask.
Strengthen DriverDomainNames.selected to include unallocated and masked rows.
In particular, do not use Live.candidate to justify the name at this point. -/
namespace DriverFrameChoice
open SystemLink SystemLink.Meaning LinkReference LinkReference.Equivalence DriverGnuDomain

def Directory (r : Resolved) : Prop :=
  ∀ f i, Live.Place r f i →
    (Live.at' r f i).kind = 0 ∨ (Live.at' r f i).name ∈ DriverDomainNames.permitted

private theorem large {b : ByteArray} (h : regular b = true) : 64 < b.size := by
  simp only [regular, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨_,_,_,_,_,_,_,_,lo,hi,index,_⟩ := h
  omega

theorem directory {disk : CoreLink.Files} {args : List String} {p : Selection}
    (asks : AsksSystemFor inv disk args p)
    (direct : ∀ file ∈ p.link.source.files, Direct disk file.path ∧ disk.read file.path = some file.bytes) :
    Directory p.link.source := by
  obtain ⟨_,opened,run,covers,_⟩ := asks
  unfold System.program at run
  obtain ⟨⟨_,_,_⟩,again,run⟩ := System.snap_ok.mp run
  cases opened.symm.trans again
  obtain ⟨own,_,run⟩ := CoreLink.bind_ok.mp (System.lift_ok.mp run)
  obtain ⟨⟨fate,index⟩,settled,run⟩ := CoreLink.bind_ok.mp run
  obtain ⟨⟨last,atoms⟩,trim,run⟩ := CoreLink.bind_ok.mp run
  cases run
  obtain ⟨_,_,t⟩ := trim_exact trim
  simp only [Covers, Bool.and_eq_true, beq_iff_eq] at covers
  have machine : own.machine = .x86 := by
    rw [← covers.1,t.options]
    exact (settled_options settled).1.symm
  have come := settleNames_come machine settled
  rw [← t.files] at come
  obtain ⟨r,_,inputs⟩ := System.opened_inputs opened
  intro f n place
  let file := last.link.source.files[f]!
  have mem : file ∈ last.link.source.files := by
    unfold file
    rw [getElem!_pos last.link.source.files f place.1]
    exact Array.getElem_mem _
  obtain ⟨d,bytes⟩ := direct file mem
  obtain ⟨_,_,fromDisk,reg⟩ := d.read
  cases fromDisk.symm.trans bytes
  have big := large reg
  rcases come file mem with ⟨empty,_⟩ | ⟨g,m,x86,h,tidy,like⟩
  · omega
  cases (show g = h from Except.ok.inj ((Short.tidy_x86 x86).symm.trans tidy))
  rw [like.bytes] at big reg
  rcases inputs g m with ⟨path,hide,b,_,edit⟩ | ⟨mach,text,pkg⟩
  · obtain ⟨bytes,o,_,read,rfl⟩ := System.Opened.edited edit
    obtain ⟨_,seen⟩ := ObjectFile.read_reads read
    unfold Finish.slim at big reg like
    split at big
    · simp only [ByteArray.size_extract] at big
      omega
    · rename_i full
      rw [ite_eq_right full] at reg like
      have raw : regular bytes = true := by
        unfold Finish.bound Resolved.plain at reg
        split at reg <;> split at reg <;> exact seen.bytes ▸ reg
      have same : last.link.source.files[f]!.sections = o.sections := by
        unfold Finish.bound Resolved.plain at like
        split at like <;> split at like <;> exact like.sections
      have lt := place.2
      unfold Live.at'
      rw [same] at lt ⊢
      exact (DriverDomainNames.sectionName raw read n lt).imp_left (fun h => h.2.1)
  · simp only [System.package, Input.objects, List.mem_singleton] at pkg
    rw [pkg] at big
    exact (Nat.not_lt_zero 64 big).elim

#print axioms directory
end DriverFrameChoice
