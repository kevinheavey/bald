import LiveExtra
import LinkPreparedRows

/-! In a link that the reference makes, each relocation of a loaded section of Bald's files has a type that a linker of static programs knows, or
belongs to a thread-local access that becomes shorter. So the scan has no reason to refuse one. -/
namespace BaldStage
open bald_output_apply_types LinkObjects LinkPlan LinkReference Relr.Elf Relr.Elf.Objects
open LinkResolve hiding Demand
variable {σ : Type} [Foreign σ]

/-- The types that the reference reads in such a program. R_X86_64_NONE marks a place without a field. -/
def Plain (code : Nat) : Prop := code = 0 ∨ code ∈ ordinaryCodes

private theorem special_called {b : ByteArray} {f : FileInfo} {s : Objects.Section} : specialNote b f s = (Edited.called b f s).any Edited.madeNote := by
  unfold specialNote Edited.called Edited.madeNote
  cases f.sections[sectionNames b]? <;> rfl

/-- The reader refuses a table of another form and a row of another type. -/
theorem part_formed {mode : ReadMode} (static : Targets.Static mode) {idx : Nat} {b : ByteArray} {f : FileInfo} {md : Metadata} {s : Objects.Section}
    {r : Option (Part × List SizeSite)} (ok : readPart idx b mode f md s = .ok r) (counts : Edited.Counts b f s) : Edited.Formed Plain b f s := by
  obtain ⟨loaded,full,_,_⟩ := Edited.patched_facts counts.patched
  have never : (mode == .certificate) = false := by rcases static with rfl | rfl <;> rfl
  have note : (s.kind == 7 && s.flags == 2 && specialNote b f s) = false := by
    rw [special_called]
    cases h : (s.kind == 7 && s.flags == 2 && (Edited.called b f s).any Edited.madeNote) with
    | false => rfl
    | true =>
      simp only [Bool.and_eq_true,beq_iff_eq] at h
      exact absurd ⟨h.1.1,h.1.2,h.2⟩ counts.note
  unfold readPart partFrom at ok
  split at ok
  · rename_i skipped
    simp only [note,excluded,counts.stays,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,loaded,counts.filled,false_and,or_false,ne_eq,
      not_true_eq_false,Bool.false_eq_true,and_false] at skipped
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i no
    simp [never] at no
  obtain ⟨_,_,ok⟩ := bind_read ok
  obtain ⟨sites,read,_⟩ := bind_read ok
  have known : mode = .reference ∨ mode = .runtime := static
  have codes := site_codes known full read
  have forms := read
  unfold readSites at forms
  split at forms
  · rename_i zero; exact absurd (by simpa using zero) full
  obtain ⟨_,forms,_⟩ := bind_read forms
  intro t mt
  have form := List.all_eq_true.mp (checked forms) t mt
  simp only [Bool.and_eq_true,beq_iff_eq] at form
  refine ⟨form.1.1.1,form.1.1.2,fun i lt => ?_⟩
  have place : t.start+24*i ∈ rowOffsets f s := by
    refine List.mem_flatMap.mpr ⟨t,mt,?_⟩
    rw [ite_eq_left (by simp [form.1.1.1])]
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr lt,by omega⟩
  by_cases skip : skipRow b s (t.start+24*i) = true
  · unfold skipRow at skip
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at skip
    have code : (StaticRelocations.row b (t.start+24*i)).code = 0 := skip.1
    exact ⟨.inl code,by rw [code]; decide,skip.2,fun c => by omega⟩
  · have mem := (List.mem_filter (p := fun p => !skipRow b s p)).mpr ⟨place,by simpa using skip⟩
    exact ⟨.inr (codes _ mem),TlsLower.reader_fine known full read _ mem⟩

theorem Sources.selected_formed {reg arc opt mode i ps xs} (static : Targets.Static mode) (ok : decodeWith reg arc opt mode = .ok (i,ps,xs))
    {idx : Nat} {b : ByteArray} (member : (reg ++ arc)[idx]? = some b) (chosen : some idx ∈ (select i).map Object.fileSlot)
    {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) : ∀ s ∈ f.sections.toList, Edited.Counts b f s → Edited.Formed Plain b f s := by
  obtain ⟨units,loaded,more⟩ := bind_read ok
  obtain ⟨live,mapped,active⟩ := loaded_units loaded
  obtain ⟨_,_,assembled⟩ := bind_read more
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at assembled
  rw [assembled.1] at active
  obtain ⟨_,slot⟩ := read_slots mapped
  obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp (List.mk_mem_indexed_iff_getElem?.mpr member)
  obtain ⟨u,_,parsed⟩ := slot k _ at_
  obtain ⟨_,_,_,_,_,_,full,_⟩ := input_facts parsed
  obtain ⟨⟨unit,sizes⟩,made,_⟩ := bind_read (full (active idx chosen))
  obtain ⟨f',whole,made⟩ := bind_read made
  obtain ⟨md,_,made⟩ := bind_read made
  obtain ⟨rows,parts,_⟩ := bind_read made
  cases read.symm.trans whole
  intro s ms counts
  obtain ⟨r,_,part⟩ := read_all parts s ms
  exact part_formed static part counts

variable {x : Settings} {d : Demand} {raw : List ByteArray} {us : List (Parsed σ)} {m : Match} {b : Binding σ} {opt : LinkOptions}
  {i : Input} {ps : List Part}

/-- Each loaded section of Bald's files, but for .eh_frame and what every linker leaves out, has relocations that can be scanned. -/
def Scannable (raw : List ByteArray) : Prop :=
  ∀ file old f, Holds raw file old f → ∀ s ∈ f.sections.toList, Edited.Counts old f s → Edited.Served Plain old f s

/-- **The files of a link that the reference reads can be scanned.** -/
theorem Linking.scannable (h : Linking x d raw us m b opt i ps) : Scannable raw := by
  intro file old f holds
  obtain ⟨ms,xs,members,made⟩ := h.decoded.read
  obtain ⟨idx,new,g,u,there,copy,chosen⟩ := h.file members made holds
  obtain ⟨new',at_,steps,_⟩ := h.same.same _ ⟨ms,members,rfl⟩ file old idx copy.holds.1 copy.slot
  obtain rfl := Option.some.inj (there.symm.trans at_)
  exact Edited.prepared_served h.unwrapped steps copy.holds.2 copy.read (Sources.selected_formed (reading_plain d) made there chosen copy.read)

/-- The scan ends without an error if the files can be scanned. For one file `file_scanned` in [ScanHeard](ScanHeard.lean) proves this of the shipped
code, if the object that it scans holds the file (`Held` there). That is what is left: the scan has a translation of `ObjectFile` of its own. -/
def Scans (s : Stages σ) : Prop := ∀ files args d xs raw m p, Understood s files args d xs raw m p → Scannable raw → (s.scan p).isSome

/-- **`ScanClaim.complete`, if Bald's scan refuses no such link.** `unwrapped` is what stage 90 says about links without `--wrap`. -/
theorem scan_complete_of {s : Stages σ} (scans : Scans s)
    (unwrapped : ∀ files args d xs raw m p, Understood s files args d xs raw m p → p.settings.finish.wrap.isEmpty = true) :
    ∀ files args d xs raw m p, Understood s files args d xs raw m p → Linked files args → (s.scan p).isSome ∨ Spared.Strands d.reading d.request := by
  intro files args d xs raw m p u _
  obtain ⟨i,ps,decoded⟩ := u.readable
  have both := u.bound _ i ps .plain decoded
  have h : Linking p.settings d raw p.files m p.binding _ i ps := ⟨both.1,u.read,unwrapped _ _ _ _ _ _ _ u,decoded,both.2⟩
  exact .inl (scans _ _ _ _ _ _ _ u h.scannable)

#print axioms Linking.scannable
#print axioms scan_complete_of
end BaldStage
