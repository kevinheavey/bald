import IndexedList
import LinkReferenceBuild

/-! Reopen the emitted ELF through the existing little-endian reader.
No output, header count, entry address or placement witness is supplied
to the constructor. -/
namespace LinkReference
open LinkObjects LinkPlan Relr.Elf Relr.Mapping

def readProgram (b : ByteArray) (i : Nat) : Program :=
  let p := number b 32 8 + i * number b 54 2
  ⟨header b 8 p,number b (p+4) 4,number b (p+48) 8⟩

def loads (b : ByteArray) := (List.range (number b 56 2)).map (readProgram b)

variable {j : Job} {b : ByteArray}

theorem headRead (cert : Executable j b) {c : Cell}
    (m : c ∈ elfHeader (target (layout j) j.start) (programs j).length
      (directory j).shoff (directory j).shnum) : number b c.pos c.width = c.val :=
  cert.1.2 c (List.mem_append_left _ (List.mem_append_left _ m))

theorem entry (cert : Executable j b) : number b 24 8 = target (layout j) j.start :=
  headRead (c := ⟨24,8,target (layout j) j.start⟩) cert (by simp [elfHeader])

theorem programTable (cert : Executable j b) : loads b = programs j := by
  have size : number b 56 2 = (programs j).length :=
    headRead (c := ⟨56,2,(programs j).length⟩) cert (by simp [elfHeader])
  have start : number b 32 8 = 64 :=
    headRead (c := ⟨32,8,64⟩) cert (by simp [elfHeader])
  have stride : number b 54 2 = 56 :=
    headRead (c := ⟨54,2,56⟩) cert (by simp [elfHeader])
  unfold loads
  rw [size]
  apply List.ext_getElem (by simp)
  intro i h hi
  let d := (programs j)[i]
  have enum : (i,d) ∈ (programs j).indexed := by
    have ix : i < (programs j).indexed.length := by simpa using hi
    simpa only [List.getElem_indexed] using List.getElem_mem ix
  have vals : ∀ c ∈ programCells (64+i*56) d, number b c.pos c.width = c.val := by
    intro c m
    refine cert.1.2 c (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.mem_flatMap.mpr ⟨(i,d),enum,m⟩
  simp only [programCells,List.forall_mem_cons] at vals
  obtain ⟨kind,flags,off,va,_,fs,ms,al,_⟩ := vals
  simp only [List.getElem_map,List.getElem_range,readProgram,start,stride,header,
    show 3*8 = 24 from rfl,kind,flags,off,va,fs,ms,al]
  rfl

theorem image_load (cert : Executable j b) (s : Slot) (mem : s ∈ slots j) :
    (⟨s.load,s.permissions,page⟩ : Program) ∈ loads b ∧
    (atId (layout j) s.part.block.id = s.base) ∧ s.pos % page = 0 ∧
    64 + 56*(j.parts.length+2) ≤ s.pos ∧ s.stop ≤ endAt j := by
  obtain ⟨a,c,d⟩ := (layout_exact j).2.2 s mem
  refine ⟨?_,address cert.2.placed mem,c,a,d⟩
  rw [programTable cert]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem mem))

end LinkReference
