import DriverScopeJoinMeaning
import DriverProductionObserveCalls
import DriverOpenStatic

/-! The stripped caller has no layout-defined __start_ symbol.
The separate LOAD bounds concern the bytes returned by the writer. -/
namespace LinkReference.Equivalence.DriverImageRanges
open SystemLink.Meaning DriverPositiveExample DriverProductionObserve LinkRoutes
open Relr.Mapping

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Neither global in the pilot is defined by the linker. A local
definition can only denote an absolute value or an input section. -/
private theorem ordinary (k : Nat) :
    (PC.program.link.place k matches .layout _) = false := by
  by_cases small : k < 2
  · have : k = 0 ∨ k = 1 := by omega
    rcases this with rfl | rfl <;> kernel_rfl
  have localKey : PC.program.link.isGlobal k = false := by
    rw [SystemLink.Linkage.isGlobal,show PC.program.link.source.globals.size = 2 by kernel_rfl]
    simp [small]
  simp only [SystemLink.Linkage.place,localKey,Bool.false_eq_true,↓reduceIte]
  cases PC.program.link.definition k with
  | none => rfl
  | some x =>
    rcases x with ⟨f,s⟩
    simp only [Option.map_some,Option.getD_some]
    cases s.location <;> rfl

/-- Even an edge added by placement cannot introduce a new input request. -/
theorem ranges (extra : List Section) (w : SystemLink.Meaning.Places) (f : File) :
    (Case.mk (PC.program.grown extra) w f).ranges = true := by
  apply List.all_eq_true.mpr
  rintro ⟨name,start⟩ _
  cases h : name.dropPrefix? "__start_" with
  | none => simp only [h]
  | some suffix =>
    simp only [h,Case.place,Case.link,Selection.grown_link]
    cases PC.program.link.source.index[name]? <;> simp
    exact .inl (ordinary _)

/-- The two half-open regions of one written PT_LOAD, before relocations.
A zero-length file prefix need not even start within the file. -/
structure Coverage (b : ByteArray) (f : File) (s : Segment) : Prop where
  room : s.filesz ≤ s.memsz
  top : s.vaddr + s.memsz ≤ limit
  disk : s.offset + s.filesz ≤ b.size ∨ (s.filesz = 0 ∧ s.offset < 2^64)
  backed : ∀ i n, i < s.filesz → i + n ≤ s.filesz →
    s.offset + i + n ≤ b.size ∧ f.view.offset b (s.vaddr+i) n = some (s.offset+i) ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) (s.vaddr+i) =
      some (Relr.Elf.bytes b (s.offset+i))
  cleared : f.view.zeros b (s.vaddr+s.filesz) (s.memsz-s.filesz) = true
  tail : ∀ i, s.filesz ≤ i → i < s.memsz →
    offsetOf f.view.segments (s.vaddr+i) = none ∧
    loadedByte f.view.segments (Relr.Elf.bytes b) (s.vaddr+i) = some 0

private theorem coverage {b : ByteArray} {f : File} {s : Segment}
    (bytes : f.bytes = b) (seen : Short.Reads b f.view)
    (mem : s ∈ f.view.segments) (load : s.kind = 1) : Coverage b f s := by
  have layout := f.read.layout
  rw [bytes] at layout
  have row := List.all_eq_true.mp layout s mem
  simp [load] at row
  obtain ⟨room,top,disk,_⟩ := of_decide_eq_true (show well b.size s = true from row.1)
  refine ⟨room,top,disk,?_,?_,?_⟩
  · intro i n inside fits
    have mapped : mapRange f.view.segments b.size (s.vaddr+i) n = some (s.offset+i) :=
      (certified_iff layout).mpr ⟨s,mem,load,by omega,by omega,by omega,by simp [translate]⟩
    refine ⟨(mapRange_sound mapped).2,mapped,?_⟩
    have first : mapRange f.view.segments b.size s.vaddr s.filesz = some s.offset :=
      (certified_iff layout).mpr ⟨s,mem,load,by omega,by omega,by omega,by simp [translate]⟩
    exact (loaded_range layout first _ i inside).2
  · apply Bool.or_eq_true_iff.mpr
    left
    rw [seen.segments] at mem
    obtain ⟨h,m,rfl⟩ := List.mem_map.mp mem
    rw [seen.access,List.any_map,List.any_eq_true]
    exact ⟨h,m,by simp [load,Nat.add_assoc,Nat.add_sub_of_le room]⟩
  · intro i lo hi
    exact bss layout mem load (by omega) (by omega) _

/-- Relate the system reader to the ELF64 rows in BaldStage.Table.loaded.
The stride follows from opening the writer result. -/
private theorem decoded {b : ByteArray} {v : SystemLink.View} (seen : Short.Reads b v) :
    v.segments = LinkReference.segments b := by
  rw [seen.segments]
  simp only [Short.headers,LinkReference.segments,LinkReference.loads,List.map_map,Short.num_eq]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,Short.Header.segment,readProgram,Relr.Elf.header,
    Short.num_eq,seen.sizes.2,Nat.mul_comm i 56,Nat.add_assoc,Nat.reduceMul,Nat.reduceAdd]

variable {T : Types} {ε G P R D L : Type} {c : Calls T} {x : T.Settings} {us : List T.Object}
  {r : Sites T ε G P R D L} {p : DriverProductionObserve.Prepared c x us} {a : R} {d : D}

theorem imageSize (o : Output r p a d) : o.jobs.image.size = o.jobs.size := by
  simp only [Writers.image,DriverOpenStatic.write_size]
  exact Array.size_replicate ..

/-- The extent field of DriverOpenStatic.Fields, before opening the file.
The inputs are the LOAD projections of Table.loaded, Sited.segments and
Alone.extent, and the lower bound on the size from the extent call.
A BSS-only load takes its offset bound from the emitted eight bytes. -/
theorem extent (o : Output r p a d)
    (records : L → List LinkReference.Program) (finish : L → Nat)
    (table : (LinkReference.loads o.jobs.image).filter (·.segment.kind == 1) = records o.native)
    (sound : ∀ h ∈ records o.native, h.segment.filesz ≤ h.segment.memsz ∧
      h.segment.vaddr + h.segment.memsz < 2^47)
    (filed : ∀ h ∈ records o.native, h.segment.filesz ≠ 0 →
      h.segment.offset + h.segment.filesz ≤ finish o.native)
    (fits : finish o.native ≤ o.jobs.size) :
    ∀ h ∈ LinkReference.loads o.jobs.image, h.segment.kind = 1 →
      h.segment.filesz ≤ h.segment.memsz ∧ h.segment.vaddr + h.segment.memsz ≤ limit ∧
      (h.segment.offset + h.segment.filesz ≤ o.jobs.image.size ∨
        (h.segment.filesz = 0 ∧ h.segment.offset < 2^64)) := by
  intro h mem kind
  have native : h ∈ records o.native := by
    rw [← table]
    exact List.mem_filter.mpr ⟨mem,by simp [kind]⟩
  obtain ⟨room,low⟩ := sound h native
  refine ⟨room,Nat.le_trans (Nat.le_of_lt low) (by decide),?_⟩
  by_cases empty : h.segment.filesz = 0
  · refine .inr ⟨empty,?_⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    exact (Relr.Elf.Metadata.number_octets o.jobs.image
      (Relr.Elf.number o.jobs.image 32 8 + i * Relr.Elf.number o.jobs.image 54 2 + 8) 8).1
  · rw [imageSize o]
    exact .inl (Nat.le_trans (filed h native empty) fits)

/-- Use the native projections on the very assignment passed to all the
jobs. The table premise has the type of BaldStage.Table.loaded and can
also be used when the native program header list contains duplicates. -/
theorem written (o : Output r p a d)
    (places : L → SystemLink.Meaning.Places) (records : L → List LinkReference.Program)
    (extra : List Section) {point : Nat} {f : File}
    (startup : (places o.native).startup = some (point,point))
    (read : File.open o.jobs.image (places o.native).startup = .ok f)
    (table : (LinkReference.loads o.jobs.image).filter (·.segment.kind == 1) = records o.native) :
    r.checked d = .ok o.jobs.image ∧ f.bytes = o.jobs.image ∧
    c.extent x us (r.binding a) (c.sections (r.frames o.native)) (r.addresses o.native) =
      some f.bytes.size ∧
    (Case.mk (PC.program.grown extra) (places o.native) f).ranges = true ∧
    ∀ h ∈ records o.native, Coverage o.jobs.image f h.segment := by
  rw [startup] at read
  have facts : f.bytes = o.jobs.image ∧ Short.Reads o.jobs.image f.view := by
    unfold File.open at read
    split at read
    · rename_i v ok
      cases read
      exact ⟨rfl,(Short.view_reads ok).1⟩
    · cases read
  refine ⟨o.result,facts.1,?_,ranges ..,?_⟩
  · rw [facts.1,imageSize o,o.frames,o.addresses]
    exact o.jobs.extent
  · intro h m
    rw [← table] at m
    obtain ⟨mem,kind⟩ := List.mem_filter.mp m
    apply coverage facts.1 facts.2 _ (eq_of_beq kind)
    rw [decoded facts.2]
    exact List.mem_map_of_mem mem

#print axioms ranges
#print axioms extent
#print axioms written
end LinkReference.Equivalence.DriverImageRanges
