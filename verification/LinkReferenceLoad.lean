import IndexedList
import LinkReferenceBuild
import LinkReferenceHeaders

/-! Reopen the emitted ELF through the existing little-endian reader.
No output, header count, entry address or placement witness is supplied
to the constructor. -/
namespace LinkReference
open LinkObjects LinkPlan Relr.Elf Relr.Mapping

variable {j : Job} {b : ByteArray} {machine flags : Nat}

theorem headRead (cert : Executable j b machine flags) {c : Cell}
    (m : c ∈ elfHeader (outputTables j).osabi (target (layout j) j.start) (programs j).length
      (directory j).shoff (directory j).shnum 2 machine flags) : number b c.pos c.width = c.val :=
  cert.1.2 c (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ m)))

theorem entry (cert : Executable j b machine flags) : number b 24 8 = target (layout j) j.start :=
  headRead (c := ⟨24,8,target (layout j) j.start⟩) cert (by simp [elfHeader])

/-- Stripping an ELF64 image can erase e_shoff, e_shentsize,
e_shnum and e_shstrndx. All other header fields survive, including
every program header. -/
def Directory.RuntimeHeader (d : Directory) (b : ByteArray) :=
  ∀ c ∈ d.head, c.pos ∉ [40,58,60,62] → number b c.pos c.width = c.val

instance (d b) : Decidable (Directory.RuntimeHeader d b) := by
  unfold Directory.RuntimeHeader
  infer_instance

theorem Directory.Present.runtimeHeader {d : Directory} (h : d.Present b) :
    d.RuntimeHeader b :=
  fun c m _ => h.2 c (List.mem_append_left _ m)

/-- Reading the program table needs none of the four removable
fields, including when the section directory used extended counts. -/
theorem read_resident_programs_as {kind : Nat} {ps : List Program} {osabi entryPoint off count : Nat}
    (cert : ∀ c ∈ elfHeader osabi entryPoint ps.length off count kind machine flags ++
      ps.indexed.flatMap (fun (i,d) => programCells (64+i*56) d),
      c.pos ∉ [40,58,60,62] → number b c.pos c.width = c.val) : loads b = ps := by
  have read {c : Cell} (mem : c ∈ elfHeader osabi entryPoint ps.length off count kind machine flags) :=
    cert c (List.mem_append_left _ mem)
  have size : number b 56 2 = ps.length :=
    read (c := ⟨56,2,ps.length⟩) (by simp [elfHeader]) (by simp)
  have start : number b 32 8 = 64 :=
    read (c := ⟨32,8,64⟩) (by simp [elfHeader]) (by simp)
  have stride : number b 54 2 = 56 :=
    read (c := ⟨54,2,56⟩) (by simp [elfHeader]) (by simp)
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
    refine cert c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(i,d),enum,m⟩)) ?_
    have after : 64 ≤ c.pos := by
      simp only [programCells,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> omega
    simp
    omega
  simp only [programCells,List.forall_mem_cons] at vals
  obtain ⟨kind,flags,off,va,pa,fs,ms,al,_⟩ := vals
  simp only [List.getElem_map,List.getElem_range,readProgram,start,stride,header,
    show 3*8 = 24 from rfl,kind,flags,off,va,pa,fs,ms,al]
  rfl

/-- Read the program table independently of the symbol and section
directory. A shared constant can change those rows and the file size. -/
theorem read_programs_as {kind : Nat} {ps : List Program} {osabi entryPoint off count : Nat}
    (cert : ∀ c ∈ elfHeader osabi entryPoint ps.length off count kind machine flags ++
      ps.indexed.flatMap (fun (i,d) => programCells (64+i*56) d),
      number b c.pos c.width = c.val) : loads b = ps :=
  read_resident_programs_as (kind := kind) (machine := machine) (flags := flags)
    (osabi := osabi) (entryPoint := entryPoint) (off := off) (count := count)
    fun c m _ => cert c m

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
