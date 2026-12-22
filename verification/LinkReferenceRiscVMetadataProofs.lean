import LinkReferenceRiscVAttributeProofs
import LinkReferenceRiscVExtensionProofs
import LinkReferenceArchLoad
import LinkReferenceAbiTables

/-! Trace the extension union through ABI selection and read the
non-loaded bytes, program and section rows in the executable. -/
namespace LinkReference.RiscV.Attributes
open LinkObjects Arch Relr.Elf

theorem roundTrip {files data} (ok : output files = .ok data) :
    data = contents (merge files) ∧ decode data = .ok (merge files) := by
  obtain ⟨_,_,next⟩ := bind_read ok
  obtain ⟨info,parsed,next⟩ := bind_read next
  obtain ⟨_,valid,done⟩ := bind_read next
  cases done
  have same := of_decide_eq_true (checked valid)
  exact ⟨rfl,same ▸ parsed⟩

theorem selected {objects relax gp arch} (ok : choose objects relax gp = .ok arch) :
    ∃ files, objects.mapM read = .ok files ∧ validate files = .ok () ∧
      decode arch.attributes = .ok (merge files) ∧
      ∀ f ∈ files, ∀ e ∈ f.isa, ∃ x ∈ (merge files).isa,
        x.name = e.name ∧ Extensions.key e ≤ Extensions.key x := by
  obtain ⟨files,parsed,next⟩ := bind_read ok
  obtain ⟨res,valid,next⟩ := bind_read next
  obtain ⟨_,_,next⟩ := bind_read next
  obtain ⟨data,encoded,done⟩ := bind_read next
  cases done
  cases res
  exact ⟨_,parsed,valid,(roundTrip encoded).2,fun f mem e h =>
    Extensions.includes (List.mem_flatMap.mpr ⟨f,mem,h⟩)⟩

theorem retained {p : InputPlan} {j} (ok : p.finish = .ok j) :
    j.options.riscvAttributes = p.arch.attributes := by
  cases p with
  | mk arch initial rows frames =>
    obtain ⟨final,_,next⟩ := bind_read ok
    obtain ⟨_,attr,next⟩ := bind_read next
    obtain ⟨_,_,done⟩ := bind_read next
    split at done
    · cases done
      exact of_decide_eq_true (checked attr)
    cases done

theorem written {j b machine flags} (file : Executable j b machine flags)
    (has : j.options.riscvAttributes.isEmpty = false) :
    let data := j.options.riscvAttributes
    let pos := fileEnd j
    Program.linear ⟨0x70000003,pos,0,data.length,data.length⟩ 4 1 ∈ loads b ∧
    (∃ i, Relr.Elf.Objects.readSection b 8 i (number b 40 8 + i*64) =
      ⟨i,0x70000003,0,pos,data.length,0,0,0⟩) ∧
    ∀ i x, data[i]? = some x → bytes b (pos+i) = x := by
  intro data pos
  let t := (outputTables j).abi j machine
  have cells : Present b t.cells := (Present.append file.1.2).2
  refine ⟨?_,?_,?_⟩
  · rw [programTable file]
    exact List.mem_append_right _ (List.mem_append_right _ (by simp [attributePrograms,has,data,pos]))
  · have member : attributeSection data pos ∈ t.allocated :=
      List.mem_append_right _ (List.mem_append_right _ (by simp [attributeSections,has,data,pos]))
    have here : OutputTables.allocatedHeader (attributeSection data pos) ∈ t.headers :=
      List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_map_of_mem member))
    obtain ⟨i,slot⟩ := List.mem_iff_getElem?.mp here
    have off : number b 40 8 = t.shoff := by
      rw [OutputTables.abi_shoff]
      exact headRead (c := ⟨40,8,(directory j).shoff⟩) file (by simp [elfHeader])
    refine ⟨i,?_⟩
    rw [off]
    exact (OutputTables.row cells slot).1
  exact fun _ _ atByte => literal_read cells.append.1.append.1.append.1.append.1.append.1 atByte

theorem linked {p : InputPlan} {b} (ok : p.link = .ok b)
    (has : p.arch.attributes.isEmpty = false) :
    ∃ j, p.finish = .ok j ∧ ∀ i x, p.arch.attributes[i]? = some x →
      bytes b (fileEnd j+i) = x := by
  obtain ⟨j,done,_,file,_⟩ := Arch.linked ok
  have eq := retained done
  rw [← eq] at has ⊢
  exact ⟨j,done,(written (Runtime.Image.correct file) has).2.2⟩

end LinkReference.RiscV.Attributes
