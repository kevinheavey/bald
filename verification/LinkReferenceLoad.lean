import IndexedList
import LinkReferenceBuild

/-! Reopen the emitted ELF through the existing little-endian reader.
No output, header count, entry address or placement witness is supplied
to the constructor. -/
namespace LinkReference
open LinkObjects LinkPlan Relr.Elf Relr.Mapping

def readProgram (b : ByteArray) (i : Nat) : Program :=
  let p := number b 32 8 + i * number b 54 2
  ⟨header b 8 p,number b (p+4) 4,number b (p+48) 8,number b (p+24) 8⟩

def loads (b : ByteArray) := (List.range (number b 56 2)).map (readProgram b)

variable {j : Job} {b : ByteArray} {machine flags : Nat}

theorem headRead (cert : Executable j b machine flags) {c : Cell}
    (m : c ∈ elfHeader (outputTables j).osabi (target (layout j) j.start) (programs j).length
      (directory j).shoff (directory j).shnum 2 machine flags) : number b c.pos c.width = c.val :=
  cert.1.2 c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))

theorem entry (cert : Executable j b machine flags) : number b 24 8 = target (layout j) j.start :=
  headRead (c := ⟨24,8,target (layout j) j.start⟩) cert (by simp [elfHeader])

/-- Read the program table independently of the symbol and section
directory. A shared constant can change those rows and the file size. -/
theorem read_programs_as {kind : Nat} {ps : List Program} {osabi entryPoint off count : Nat}
    (cert : ∀ c ∈ elfHeader osabi entryPoint ps.length off count kind machine flags ++
      ps.indexed.flatMap (fun (i,d) => programCells (64+i*56) d),
      number b c.pos c.width = c.val) : loads b = ps := by
  have read {c : Cell} (mem : c ∈ elfHeader osabi entryPoint ps.length off count kind machine flags) :=
    cert c (List.mem_append_left _ mem)
  have size : number b 56 2 = ps.length :=
    read (c := ⟨56,2,ps.length⟩) (by simp [elfHeader])
  have start : number b 32 8 = 64 :=
    read (c := ⟨32,8,64⟩) (by simp [elfHeader])
  have stride : number b 54 2 = 56 :=
    read (c := ⟨54,2,56⟩) (by simp [elfHeader])
  unfold loads
  rw [size]
  apply List.ext_getElem (by simp)
  intro i h hi
  let d := ps[i]
  have enum : (i,d) ∈ ps.indexed := by
    have ix : i < ps.indexed.length := by simpa using hi
    simpa only [List.getElem_indexed] using List.getElem_mem ix
  have vals : ∀ c ∈ programCells (64+i*56) d, number b c.pos c.width = c.val := by
    intro c m
    refine cert c (List.mem_append_right _ ?_)
    exact List.mem_flatMap.mpr ⟨(i,d),enum,m⟩
  simp only [programCells,List.forall_mem_cons] at vals
  obtain ⟨kind,flags,off,va,pa,fs,ms,al,_⟩ := vals
  simp only [List.getElem_map,List.getElem_range,readProgram,start,stride,header,
    show 3*8 = 24 from rfl,kind,flags,off,va,pa,fs,ms,al]
  rfl

theorem read_programs {ps : List Program} {osabi entryPoint off count : Nat}
    (cert : ∀ c ∈ elfHeader osabi entryPoint ps.length off count 2 machine flags ++
      ps.indexed.flatMap (fun (i,d) => programCells (64+i*56) d),
      number b c.pos c.width = c.val) : loads b = ps :=
  read_programs_as (kind := 2) cert

theorem programTable (cert : Executable j b machine flags) : loads b = programs j :=
  read_programs (osabi := (outputTables j).osabi) (machine := machine) (flags := flags) (entryPoint := target (layout j) j.start) (off := (directory j).shoff)
    (count := (directory j).shnum) fun c m => cert.1.2 c (List.mem_append_left _ (List.mem_append_left _ m))

theorem image_load (cert : Executable j b machine flags) (s : Slot) (mem : s ∈ slots j) :
    let r := s.output.region
    (r.program : Program) ∈ loads b ∧
    atId (layout j) s.part.block.id = s.base ∧
    r.perm = partPermissions s.part ∧ r.addr ≤ s.base.address ∧
    (if s.part.zeroFill then
       r.addr + r.load.filesz ≤ s.base.address ∧ s.base.address + s.part.size ≤ r.addr + r.load.memsz ∧
       s.file = r.file + r.load.filesz
     else s.base.address + s.part.size ≤ r.addr + r.load.filesz ∧
       s.file = r.file + (s.base.address - r.addr)) ∧
    s.base.address % max 1 s.part.alignment = 0 := by
  intro r
  obtain ⟨m,perm,lo,hi,span⟩ := slot_span mem
  refine ⟨?_,address cert.2.placed mem,perm,lo,?_,(slot_bounds mem).2.2⟩
  · rw [programTable cert]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  have backed := r.extents.2.1
  have stop := Nat.le_trans backed r.extents.2.2
  simp only [Packing.Region.load,Nat.add_sub_of_le backed,Nat.add_sub_of_le stop]
  split at span
  · rename_i z
    rw [ite_eq_left z]
    exact ⟨span.1,hi,span.2⟩
  · rename_i z
    rw [ite_eq_right z]
    exact span

end LinkReference
