import LinkReferenceSpec

/-! Connect the independently decoded ELF load map and the byte-level
loader model to every live field of a successful or validated image. -/
namespace LinkReference
open LinkPlan LinkLayout Relr.Mapping Relr.Elf

variable {j : LinkObjects.Job} {b : ByteArray} {l : Layout}

private theorem related {b : ByteArray} {xs : List Program} {x y : Program}
    (order : xs.Pairwise (Follows b)) (left : x ∈ xs) (right : y ∈ xs) :
    x = y ∨ Follows b x y ∨ Follows b y x := by
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem left
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem right
  have before := List.pairwise_iff_getElem.mp order
  rcases Nat.lt_or_ge i k with a | a
  · exact .inr (.inl (before i k hi hk a))
  rcases Nat.eq_or_lt_of_le a with rfl | lt
  · exact .inl rfl
  exact .inr (.inr (before k i hk hi lt))

/-- Every remapping of a common page preserves its file translation,
and both mapped ranges contain only initialized bytes on that page
up to the end of the earlier mapping. -/
theorem Follows.translation {h k : Program} (ok : Follows b h k)
    (left : h.segment.kind = 1) (right : k.segment.kind = 1)
    (share : k.segment.vaddr < up (h.segment.vaddr+h.segment.memsz)) :
    h.segment.offset + k.segment.vaddr = k.segment.offset + h.segment.vaddr ∧
    h.segment.filesz = h.segment.memsz ∧ 0 < k.segment.filesz ∧
    (h.flags = k.flags ∨ HeaderPage b h k) := by
  rcases ok with before | prefixOnly
  · have linear := (before left right).1.resolve_left (Nat.not_le_of_gt share)
    exact ⟨linear.2.2.2.2,linear.2.2.1,linear.2.2.2.1,.inl linear.1⟩
  refine ⟨?_,?_,?_,.inr prefixOnly⟩ <;>
    obtain ⟨_,_,_,_,_,zero,_,_,sz,_,addr,pos⟩ := prefixOnly <;> omega

/-- When permissions change, page-rounding the second mapping recovers
exactly the first mapping's virtual and file page. -/
theorem Follows.shared_page {h k : Program} {table} (ok : Follows b h k)
    (valid : Static b.size h j l table) (left : h.segment.kind = 1) (right : k.segment.kind = 1)
    (changeFlags : h.flags ≠ k.flags) (share : k.segment.vaddr < up (h.segment.vaddr+h.segment.memsz)) :
    HeaderPage b h k ∧
      k.segment.vaddr - k.segment.vaddr % page = h.segment.vaddr ∧
      k.segment.offset - k.segment.offset % page = h.segment.offset := by
  have prefixOnly := (ok.translation left right share).2.2.2.resolve_left changeFlags
  refine ⟨prefixOnly,?_⟩
  obtain ⟨_,_,_,_,_,zero,_,small,_,offset,addr,_⟩ := prefixOnly
  obtain ⟨_,_,_,congruent,_⟩ := valid.2.2.2 left
  rw [zero,Nat.zero_mod] at congruent
  have hmod := Nat.mod_eq_of_lt small
  rw [addr,Nat.add_mod,← congruent,hmod,Nat.zero_add,hmod,zero]
  omega

/-- The entire ELF header and program table fit before text. After
rounding the executable mapping down to the page boundary each header
byte still refers to its original file offset, even across a gap. -/
theorem Follows.header_padding {h k : Program} {table} (ok : Follows b h k)
    (valid : Static b.size h j l table) (left : h.segment.kind = 1) (right : k.segment.kind = 1)
    (changeFlags : h.flags ≠ k.flags) (share : k.segment.vaddr < up (h.segment.vaddr+h.segment.memsz)) :
    let n := Packing.ScriptLayout.tableSize b
    n ≤ k.segment.offset ∧ k.segment.offset < page ∧
      k.segment.vaddr - (h.segment.vaddr+h.segment.memsz) = k.segment.offset - n ∧
      ∀ i < n, h.segment.vaddr+i < k.segment.vaddr ∧
        k.segment.offset - k.segment.offset % page +
          (h.segment.vaddr+i - (k.segment.vaddr - k.segment.vaddr % page)) = i := by
  obtain ⟨prefixOnly,base,file⟩ := ok.shared_page valid left right changeFlags share
  obtain ⟨_,_,_,_,_,zero,extent,small,same,offset,addr,_⟩ := prefixOnly
  dsimp only
  refine ⟨by omega,small,by omega,?_⟩
  intro i inside
  rw [base,file,zero]
  omega

theorem mapped {machine : Nat} (ok : Mapping j l b machine) : layoutOk (segments b) b.size := by
  obtain ⟨⟨_,_,_,_,_,_,_,_,_,_,_,sz,_⟩,_,static,order,_⟩ := ok
  apply List.all_eq_true.mpr
  intro s m
  obtain ⟨h,mem,rfl⟩ := List.mem_map.mp m
  by_cases file : h.segment.kind = 1
  · apply Bool.or_eq_true _ _ |>.mpr
    right
    apply Bool.and_eq_true _ _ |>.mpr
    constructor
    · obtain ⟨endPos,size,top,_⟩ := (static h mem).2.2.2 file
      exact decide_eq_true ⟨size,Nat.le_trans (Nat.le_of_lt top) (by decide),
        endPos.imp_right (fun h => ⟨h.1,h.2.2⟩),sz⟩
    · apply List.all_eq_true.mpr
      intro t mt
      obtain ⟨k,mk,rfl⟩ := List.mem_map.mp mt
      apply decide_eq_true
      by_cases load : k.segment.kind = 1
      · right
        rcases related order mem mk with rfl | ab | ba
        · exact .inl rfl
        · obtain ⟨a,f⟩ := ab.disjoint file load
          exact .inr ⟨.inl a,f⟩
        · obtain ⟨a,f⟩ := ba.disjoint load file
          exact .inr ⟨.inr a,SeparateFiles.swap f⟩
      exact .inl load
  · simp [file]

/-- A nonempty load past EOF can only reserve anonymous memory. Its
offset is the least residue of the VMA, justified by the input or its
scripted output alignment, or the first one behind the file. Every byte reads as zero and has no file offset. -/
theorem Mapping.past_bss {machine : Nat} (ok : Mapping j l b machine) {h : Program}
    (mem : h ∈ loads b) (load : h.segment.kind = 1)
    (past : b.size < h.segment.offset + h.segment.filesz) (live : 0 < h.segment.memsz) :
    h.segment.filesz = 0 ∧
    ((h.segment.offset = h.segment.vaddr % h.align ∧ WideBss j l (Packing.ScriptLayout.tableSize b) h) ∨
      TailBss b.size j l (Packing.ScriptLayout.tableSize b) h) ∧
    ∀ a, h.segment.vaddr ≤ a → a < h.segment.vaddr + h.segment.memsz →
      offsetOf (segments b) a = none ∧ loadedByte (segments b) (bytes b) a = some 0 := by
  obtain ⟨extent,_,_,_,_,_,congruent⟩ := (ok.2.2.1 h mem).2.2.2 load
  obtain ⟨empty,forms,_⟩ := extent.resolve_left (Nat.not_le.mpr past)
  have owner := forms.resolve_left (fun e => Nat.ne_of_gt live e.1)
  refine ⟨empty,owner.imp_left fun wide => ⟨?_,wide⟩,?_⟩
  · have large := wide.1
    rwa [Nat.max_eq_right (show 1 ≤ h.align by omega),Nat.mod_eq_of_lt wide.2.1] at congruent
  intro a lo hi
  exact bss (mapped ok) (List.mem_map_of_mem (f := Program.segment) mem)
    load (by simpa [empty] using lo) hi _

def memory (b : ByteArray) (address len : Nat) : List (Option Nat) :=
  (List.range len).map fun i => loadedByte (segments b) (bytes b) (address+i)

theorem memory_range {address len file : Nat} {machine : Nat} (ok : Mapping j l b machine)
    (range : mapRange (segments b) b.size address len = some file) :
    memory b address len = (Relr.Store.read (bytes b) file len).map some := by
  unfold memory Relr.Store.read
  rw [List.map_map]
  apply List.map_congr_left
  intro i inside
  exact (loaded_range (mapped ok) range (bytes b) i (List.mem_range.mp inside)).2

/-- A field in a housed contribution maps to its computed file position.
The physical load map can also serve several shared input ranges. -/
theorem housed_field {k : LinkObjects.Job} {machine : Nat} (ok : Mapping k l b machine)
    {shared : Bool} (houses : ∀ p ∈ j.parts, Placement (roles shared (loads b)) p (atId l p.block.id))
    (scope : Supported j) {a : Site} (site : a ∈ sites j.source (oracle j.source.input))
    (content : Holds (bytes b) (place l (oracle j.source.input) a)) :
    let f := place l (oracle j.source.input) a
    mapRange (segments b) b.size f.place f.width = some f.file ∧
    memory b f.place f.width = f.write.bytes.map some := by
  intro f
  obtain ⟨p,m,id,file,fit⟩ := scope.2.2.2.2.2 a site
  have positive : 0 < a.kind.form.width := by cases a.kind.form <;> decide
  have pos : 0 < p.size := by omega
  obtain ⟨h,mem,kind,_,lo,span,_⟩ := (houses p m).load pos
  simp only [file,Bool.false_eq_true,ite_false] at span
  obtain ⟨hi,off⟩ := span
  rw [coordinate,ite_eq_right (Nat.ne_of_gt pos)] at off
  rw [id] at lo hi off
  have range : mapRange (segments b) b.size f.place f.width = some f.file := by
    apply (certified_iff (mapped ok)).mpr
    refine ⟨h.segment,segment_roles mem,kind,?_,?_,?_,?_⟩
    all_goals simp only [f,place,Field.width,translate]
    all_goals omega
  change Relr.Store.read (bytes b) f.file f.width = f.write.bytes at content
  exact ⟨range,by rw [memory_range ok range,content]⟩

/-- No assumption that the bytes appear at the intended virtual address.
Read them back from the image using the first resident PT_LOAD. -/
theorem loaded {machine : Nat} (ok : Implements j l b machine) (scope : Supported j)
    {a : Site} (site : a ∈ sites j.source (oracle j.source.input)) :
    let f := place l (oracle j.source.input) a
    mapRange (segments b) b.size f.place f.width = some f.file ∧
    memory b f.place f.width = f.write.bytes.map some := by
  exact housed_field ok.1 ok.1.2.2.2.2 scope site (ok.2.valid.2 _ (ok.2.field site))

/-- A NOBITS contribution reserves virtual memory without file bytes.
This rules out an image that supplies nonzero initialized data there. -/
theorem zero_loaded {machine : Nat} (ok : Implements j l b machine) {p : LinkObjects.Part}
    (part : p ∈ j.parts) (zero : p.zeroFill = true) {i : Nat} (inside : i < p.size) :
    let addr := (atId l p.block.id).address + i
    offsetOf (segments b) addr = none ∧ loadedByte (segments b) (bytes b) addr = some 0 := by
  obtain ⟨_,_,_,_,houses⟩ := ok.1
  obtain ⟨h,mem,load,_,_,span,_⟩ := (houses p part).load (by omega)
  simp only [zero,ite_true] at span
  exact bss (mapped ok.1) (segment_roles mem) load
    (Nat.le_trans span.1 (Nat.le_add_right ..))
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) span.2.1) _

theorem link_loaded {r : Request} (built : link r = .ok b) :
    ∃ job, prepare r = .ok job ∧
      ∀ a ∈ sites job.source (oracle job.source.input),
        let f := place (layout job) (oracle job.source.input) a
        memory b f.place f.width = f.write.bytes.map some := by
  obtain ⟨job,parsed,ok⟩ := linked built
  exact ⟨job,parsed,fun _ m => (loaded ok (supported parsed) m).2⟩

/-- The loader sees Z+A for the resolved symbol, independently of
section address, placement and the capacity of an incremental slot. -/
theorem size_bytes (ok : Implements j l b) (scope : Supported j)
    {a : Site} {k : Nat} (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (kind : a.kind.isSize) :
    let n := ((LinkResolve.lookup j.source.input k).map LinkResolve.Defn.size).getD 0
    memory b ((atId l a.owner).address + a.offset) a.kind.form.width =
      (Relr.octets a.kind.form.width (a.kind.form.bits ((n : Int) + a.addend))).map some := by
  have same := (loaded ok scope live).2
  have test : a.kind = .size32 ∨ a.kind = .size64 := by
    cases h : a.kind <;> simp [h,Kind.isSize] at kind ⊢
  rw [lookup_oracle]
  rcases test with h | h <;>
    simpa [place,named,targetFor,h,Kind.isSize,Field.width,Field.write,Field.expression,
      Field.base,Relr.FileHistory.word,Relr.order] using same

theorem same_size_bytes {other : ByteArray} {m : Layout} (left : Implements j l b)
    (right : Implements j m other) (scope : Supported j)
    {a : Site} {k : Nat} (live : a ∈ sites j.source (oracle j.source.input))
    (named : a.key = some k) (kind : a.kind.isSize) :
    memory b ((atId l a.owner).address + a.offset) a.kind.form.width =
      memory other ((atId m a.owner).address + a.offset) a.kind.form.width :=
  (size_bytes left scope live named kind).trans (size_bytes right scope live named kind).symm

end LinkReference
