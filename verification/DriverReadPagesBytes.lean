import DriverNoUnwindHeaderWriter

/-! Read all eight fields of each ELF64 program header from the prefix
installed by the system writer. No constraints on the later bytes. -/
namespace DriverReadPages
open Relr.Elf SystemLink DriverNoUnwindHeader

def program (s : Segment) : Format.Program :=
  ⟨s.kind,s.flags,s.offset,s.addr,s.load,s.filesz,s.memsz,s.align⟩

def encoded (s : Segment) : List UInt8 :=
  (CoreLink.join (Format.writeProgram {} (program s))).data.toList

/-- Exactly the width conditions needed to prevent truncation. -/
def Fits (s : Segment) : Prop :=
  s.kind < 256^4 ∧ s.flags < 256^4 ∧ s.offset < 256^8 ∧ s.addr < 256^8 ∧
  s.load < 256^8 ∧ s.filesz < 256^8 ∧ s.memsz < 256^8 ∧ s.align < 256^8

def Serialized (b : ByteArray) (ss : List Segment) : Prop :=
  ∃ a d e rest : List UInt8, a.length = 32 ∧ d.length = 14 ∧ e.length = 6 ∧
    b.data.toList = a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 ss.length ++
      e ++ ss.flatMap encoded ++ rest

reach fileHeader segmentTable from SystemLinkWrite in SystemLink.Image
reach header_shape from DriverNoUnwindHeaderWriter in DriverNoUnwindHeader

theorem serialized {x : Image} {b : ByteArray} (arch : x.machine = .x86)
    (emit : Emitted x b) : Serialized b x.layout.segments.toList := by
  obtain ⟨off,rest,written⟩ := emit
  obtain ⟨a,d,e,head,first,middle,last⟩ := header_shape x off arch
  have table : (segmentTable x).data.toList = x.layout.segments.toList.flatMap encoded := by
    rw [segmentTable,arch,joined,List.flatMap_map]
    rfl
  exact ⟨a,d,e,rest,first,middle,last,by rw [written,head,table,Array.length_toList]⟩

private theorem shape (s : Segment) : encoded s =
    digits 4 s.kind ++ digits 4 s.flags ++ digits 8 s.offset ++ digits 8 s.addr ++
    digits 8 s.load ++ digits 8 s.filesz ++ digits 8 s.memsz ++ digits 8 s.align := by
  simp [encoded,program,joined,Format.writeProgram,Format.encode]

private def At (b : ByteArray) (p : Nat) (tail : List UInt8) : Prop :=
  ∃ pre : List UInt8, pre.length = p ∧ b.data.toList = pre ++ tail

private theorem consume {b p n v tail} (fit : v < 256^n)
    (h : At b p (digits n v ++ tail)) : number b p n = v ∧ At b (p+n) tail := by
  obtain ⟨pre,len,eq⟩ := h
  rw [← List.append_assoc] at eq
  exact ⟨field pre tail len eq fit,pre ++ digits n v,by simp [len,digits_length],eq⟩

private theorem readRow {b p s tail} (fit : Fits s) (h : At b p (encoded s ++ tail)) :
    Format.readProgram {} b p = program s ∧ At b (p+56) tail := by
  obtain ⟨k,f,o,v,l,fs,ms,a⟩ := fit
  simp only [shape,List.append_assoc] at h
  obtain ⟨k,h⟩ := consume k h
  obtain ⟨f,h⟩ := consume f h
  obtain ⟨o,h⟩ := consume o h
  obtain ⟨v,h⟩ := consume v h
  obtain ⟨l,h⟩ := consume l h
  obtain ⟨fs,h⟩ := consume fs h
  obtain ⟨ms,h⟩ := consume ms h
  obtain ⟨a,h⟩ := consume a h
  refine ⟨?_,h⟩
  change Format.Program.mk (number b p 4) (number b (p+4) 4) (number b (p+8) 8)
    (number b (p+16) 8) (number b (p+24) 8) (number b (p+32) 8)
    (number b (p+40) 8) (number b (p+48) 8) = _
  simp only [Nat.add_assoc,Nat.reduceAdd] at o v l fs ms a
  rw [k,f,o,v,l,fs,ms,a]
  rfl

private theorem nth {b p rest} {ss : List Segment} (fits : ∀ s ∈ ss, Fits s)
    (h : At b p (ss.flatMap encoded ++ rest)) (i : Nat) (hi : i < ss.length) :
    Format.readProgram {} b (p+56*i) = program ss[i] := by
  induction ss generalizing p i with
  | nil => contradiction
  | cons s ss ih =>
    rw [List.flatMap_cons,List.append_assoc] at h
    obtain ⟨one,tail⟩ := readRow (fits s List.mem_cons_self) h
    cases i with
    | zero => exact one
    | succ i =>
      rw [show p+56*(i+1) = p+56+56*i by omega]
      exact ih (fun t m => fits t (List.mem_cons_of_mem _ m)) tail i (Nat.lt_of_succ_lt_succ hi)

theorem decode {b ss} (bytes : Serialized b ss) (small : ss.length < 65536)
    (fit : ∀ s ∈ ss, Fits s) :
    let f := Machine.x86.format
    let (start,count) := f.programs b
    (List.range count).map (fun i => f.readProgram b (start+f.program*i)) =
      ss.map program := by
  obtain ⟨a,d,e,rest,first,middle,last,written⟩ := bytes
  obtain ⟨start,_,count⟩ := locator (b := b) a d (e ++ ss.flatMap encoded ++ rest)
    first middle (by simpa only [List.append_assoc] using written) small
  have h : At b 64 (ss.flatMap encoded ++ rest) :=
    ⟨a ++ digits 8 64 ++ d ++ digits 2 56 ++ digits 2 ss.length ++ e,
      by simp [first,middle,last,digits_length],by rw [← List.append_assoc]; exact written⟩
  change (List.range (number b 56 2)).map
    (fun i => Format.readProgram {} b (number b 32 8 + 56*i)) = _
  rw [start,count]
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp only [List.getElem_map,List.getElem_range]
  exact nth fit h i (by simpa using hi)

#print axioms serialized
#print axioms decode
end DriverReadPages
