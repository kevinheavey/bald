import DriverNoUnwindHeaderBytes
import SystemLinkWrite
import LinkReferenceHeaders
import LinkEvaluate

/-! Read back the program types of the Lean system writer. This is a
serialization theorem, independent of File.open and the meaning audit. -/
namespace DriverNoUnwindHeader
open SystemLink Relr.Elf
reach fileHeader segmentTable directory from SystemLinkWrite in SystemLink.Image

private def row (s : Segment) : List UInt8 :=
  (CoreLink.join (Format.writeProgram {}
    ⟨s.kind,s.flags,s.offset,s.addr,s.load,s.filesz,s.memsz,s.align⟩)).data.toList

private theorem row_shape (s : Segment) :
    ∃ tail, row s = digits 4 s.kind ++ tail ∧ tail.length = 52 := by
  simp [row,joined,Format.writeProgram,Format.encode,digits_length]

private theorem header_shape (x : Image) (off : Nat) (arch : x.machine = .x86) :
    ∃ a d e : List UInt8, (fileHeader x off).data.toList =
      a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 x.layout.segments.size ++ e ∧
      a.length = 32 ∧ d.length = 14 ∧ e.length = 6 := by
  let os : UInt8 := if x.tables.rows.any (fun r => r.binding == 10 || r.kind == 10) ||
      !x.plan.resolvers.isEmpty then 3 else 0
  let ty := x.plan.options.fileType ((x.layout.segments.toList.filter (·.kind == 1)).map (·.addr))
  let n := x.layout.sections.size+2
  refine ⟨(Format.ident {} ++ [os]) ++ digits 8 0 ++ digits 2 ty ++ digits 2 62 ++
      digits 4 1 ++ digits 8 x.entryPoint,
    digits 8 off ++ digits 4 x.flags ++ digits 2 64,
    digits 2 64 ++ digits 2 n ++ digits 2 (n-1),?_,?_,?_,?_⟩
  · simp only [fileHeader,arch,joined,List.flatMap_cons,List.flatMap_nil,Machine.store,
      Machine.format,Machine.word,Format.encode,Bool.false_eq_true,ite_false,
      List.append_nil,List.append_assoc]
    rfl
  all_goals simp [digits_length,Format.ident]

/-- Allow any payload and directory after the concrete ELF prefix. -/
def Emitted (x : Image) (b : ByteArray) : Prop :=
    ∃ off rest, b.data.toList =
      (fileHeader x off).data.toList ++ (segmentTable x).data.toList ++ rest

theorem emitted {x : Image} {b : ByteArray} (ok : x.write = .ok b) : Emitted x b := by
  unfold Image.write at ok
  obtain ⟨buf,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases h : x.layout.has ".eh_frame_hdr" <;> simp only [h,Bool.false_eq_true,ite_false,ite_true] at ok
  case' true =>
    iterate 3 obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  all_goals
    obtain ⟨out,put,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    obtain ⟨rest,eq⟩ := installed put (directory x).1
    exact ⟨(directory x).2,rest,by simpa using eq⟩

/-- Every decoded tag comes from its own pre-write segment, including
non-LOAD entries. Neither the payload nor the section directory is fixed. -/
theorem kinds {x : Image} {b : ByteArray} (arch : x.machine = .x86)
    (small : x.layout.segments.size < 65536)
    (fit : ∀ s ∈ x.layout.segments.toList, s.kind < 256^4)
    (ok : Emitted x b) :
    (LinkReference.segments b).map (·.kind) = x.layout.segments.toList.map (·.kind) := by
  obtain ⟨off,rest,written⟩ := ok
  have table : (segmentTable x).data.toList = x.layout.segments.toList.flatMap row := by
    rw [segmentTable,arch,joined,List.flatMap_map]
    rfl
  rw [table] at written
  obtain ⟨a,d,e,eq,first,middle,last⟩ := header_shape x off arch
  have size : (fileHeader x off).data.toList.length = 64 := by
    simp [eq,digits_length,first,middle,last]
  obtain ⟨start,stride,count⟩ := locator (b := b) a d
    (e ++ x.layout.segments.toList.flatMap row ++ rest) first middle
    (by simpa only [eq,List.append_assoc] using written) small
  unfold LinkReference.segments LinkReference.loads
  rw [count]
  apply List.ext_getElem (by simp)
  intro i hi hj
  have lt : i < x.layout.segments.toList.length := by simpa using hj
  have hit := tag Segment.kind row row_shape _ _ _ written fit i lt
  rw [size] at hit
  simp only [List.getElem_map,List.getElem_range,LinkReference.readProgram,start,stride]
  exact hit

#print axioms emitted
#print axioms kinds
end DriverNoUnwindHeader
