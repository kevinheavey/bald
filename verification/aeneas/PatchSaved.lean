import PatchFront

/-! **What a patch blob stores of its input**, and that its reader gets that back. -/
open Aeneas Aeneas.Std Result
namespace PatchSaved
open CacheImage CacheFields CacheWrites CacheEncode PatchHead PatchRows PatchTables PatchWrite PatchSections PatchSnapshots PatchLayout PatchCounts PatchJobs PatchPlan PatchFront
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The records that a blob keeps, section by section. -/
def recordsKept (i : Input σ) : List (Option Bytes) := if i.incremental then (secs i).map (kept i.data) else []
/-- The tables for an input, with its records from `p` on. -/
def tablesFrom (p : Nat) (i : Input σ) : Tables where
  flags := marked (secs i) (flagsOf (secs i)) i.jobs.val
  sizes := sizesOf (secs i)
  hashes := hashesOf (secs i)
  windows := windowsOf (secs i)
  offsets := starts p (recordsKept i)
  lengths := lens (recordsKept i)
  symbols := sizesKept i
  slots := i.symtab_slots.val.map (slotRow id)
  dynamic := i.dynsym_slots.val.map (slotRow id)
  frames := (framesKept i).map (PatchFrames.frameRow i.fde_slots.val)
  jobs := i.jobs.val.map jobRow
/-- The records are behind all tables. -/
def recordsAt (i : Input σ) : Nat := up (tablesFrom 0 i).stop
/-- The tables that a blob stores of its input. -/
def tablesOf (i : Input σ) : Tables := tablesFrom (recordsAt i) i
def proofsAt (i : Input σ) : Nat := finish (recordsAt i) (recordsKept i)

theorem marked_length (l : List Section) : ∀ (js : List Job) (fs : Bytes), (marked l fs js).length = fs.length
  | [], _ => rfl
  | j :: js, fs => by
    change (marked l (mark l fs j) js).length = _
    rw [marked_length l js,mark_length]
theorem flags_length (p : Nat) (i : Input σ) : (tablesFrom p i).flags.length = (secs i).length := by
  change (marked _ _ _).length = _; rw [marked_length]; simp [flagsOf]

/-- Where each table is does not depend on what is in the offsets. -/
theorem same_place (p q : Nat) (i : Input σ) : (tablesFrom p i).stop = (tablesFrom q i).stop := by
  simp only [Tables.stop,Tables.jobsAt,Tables.framesAt,Tables.dynamicAt,Tables.slotsAt,Tables.symbolsAt,Tables.lengthsAt,Tables.offsetsAt,Tables.windowsAt,Tables.hashesAt,Tables.sizesAt,flags_length]
  simp only [tablesFrom,starts_length]
theorem stop_up (i : Input σ) : recordsAt i = up (tablesOf i).stop := congrArg up (same_place _ _ i)

/-- The plan's places are those of the tables. -/
structure Agree (i : Input σ) (l : PatchBlobLayout) : Prop where
  flags : l.flags.val = 112
  sizes : l.sizes.val = (tablesOf i).sizesAt
  hashes : l.section_hashes.val = (tablesOf i).hashesAt
  windows : l.window_hashes.val = (tablesOf i).windowsAt
  offsets : l.relocation_offsets.val = (tablesOf i).offsetsAt
  lengths : l.relocation_lengths.val = (tablesOf i).lengthsAt
  symbols : l.symbol_sizes.val = (tablesOf i).symbolsAt
  slots : l.symtab_slots.val = (tablesOf i).slotsAt
  dynamic : l.dynsym_slots.val = (tablesOf i).dynamicAt
  frames : l.fdes.val = (tablesOf i).framesAt
  jobs : l.jobs.val = (tablesOf i).jobsAt
  snapshots : l.snapshots.val = recordsAt i
  proofs : l.proofs.val = proofsAt i
  length : l.encoded_len.val = proofsAt i + i.fingerprint.window_proofs.val.length
  small : l.encoded_len.val ≤ Std.U32.max

theorem recordsKept_length (i : Input σ) : (recordsKept i).length = if i.incremental then (secs i).length else 0 := by
  unfold recordsKept; split <;> simp

/-- Tables one after the other. -/
theorem in_order (i : Input σ) : let t := tablesOf i
    112 + (secs i).length ≤ t.sizesAt ∧ t.sizesAt + 4 * t.sizes.length ≤ t.hashesAt ∧ t.hashesAt + 8 * t.hashes.length = t.windowsAt ∧ t.windowsAt + 8 * t.windows.length = t.offsetsAt ∧
    t.offsetsAt + 4 * t.offsets.length ≤ t.lengthsAt ∧ t.lengthsAt + 4 * t.lengths.length ≤ t.symbolsAt ∧ t.symbolsAt + 4 * t.symbols.length ≤ t.slotsAt ∧
    t.slotsAt + 8 * t.slots.length = t.dynamicAt ∧ t.dynamicAt + 8 * t.dynamic.length = t.framesAt ∧ t.framesAt + 16 * t.frames.length = t.jobsAt ∧
    t.jobsAt + 16 * t.jobs.length ≤ recordsAt i ∧ recordsAt i ≤ proofsAt i := by
  dsimp only
  refine ⟨?_,up_le _,rfl,rfl,up_le _,up_le _,up_le _,rfl,rfl,rfl,?_,finish_le _ _⟩
  · rw [← flags_length (recordsAt i) i]; exact up_le _
  · rw [stop_up]; exact up_le _

theorem get_to {T : Type} (s : Slice T) (n : Std.Usize) (i : n ≤ s.length) :
    ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice T) s ⟨n⟩ = ok (some r) ∧ r.val = s.val.take n.val := by
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeToUsizeSlice.get,i,ite_true]
  exact ⟨_,rfl,by simp [List.slice]⟩

theorem symbols_taken {i : Input σ} {h : PatchBlobHeader} (head : Heads i h) :
    ∃ s : Slice Std.U32, core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U32) (alloc.vec.Vec.deref i.fingerprint.sym_sizes) ⟨h.symbol_size_count⟩ = ok (some s) ∧
      s.val = sizesKept i := by
  have n := head.sizes
  have dv : (alloc.vec.Vec.deref i.fingerprint.sym_sizes).val = i.fingerprint.sym_sizes.val := by simp [alloc.vec.Vec.deref]
  have within : h.symbol_size_count ≤ (alloc.vec.Vec.deref i.fingerprint.sym_sizes).length := by
    change h.symbol_size_count.val ≤ (alloc.vec.Vec.deref i.fingerprint.sym_sizes).val.length
    rw [dv,n,sizesKept]; split <;> simp
  obtain ⟨r,run,rv⟩ := get_to _ _ within
  refine ⟨r,run,?_⟩
  rw [rv,dv,n]
  unfold sizesKept; split <;> simp

theorem frames_kept (i : Input σ) (buf : Slice Std.U8) (k : Std.Usize) (room : k.val + 16 * (framesKept i).length ≤ buf.val.length) :
    ∃ e, write_frames buf k i.incremental i.fingerprint i.fde_slots = ok (some (),e) ∧ At e.val k.val (triples ((framesKept i).map (PatchFrames.frameRow i.fde_slots.val))) ∧
      Only (fun n => k.val ≤ n ∧ n < k.val + 16 * (framesKept i).length) buf.val e.val := by
  have none_ : framesKept i = [] → write_frames buf k i.incremental i.fingerprint i.fde_slots = ok (some (),buf) → ∃ e, write_frames buf k i.incremental i.fingerprint i.fde_slots = ok (some (),e) ∧
      At e.val k.val (triples ((framesKept i).map (PatchFrames.frameRow i.fde_slots.val))) ∧ Only (fun n => k.val ≤ n ∧ n < k.val + 16 * (framesKept i).length) buf.val e.val := fun e run => by
    rw [e] at room ⊢
    exact ⟨buf,run,⟨by simp [triples,part,Stub.field],by simpa [triples] using room⟩,Only.refl _ _⟩
  cases eh : i.fingerprint.eh with
  | none => exact none_ (by simp [framesKept,eh]) (by unfold write_frames; simp only [eh])
  | some f =>
    cases inc : i.incremental
    · rw [← inc]; exact none_ (by simp [framesKept,inc]) (by unfold write_frames; simp only [eh,inc,Bool.false_eq_true,↓reduceIte])
    · have k_ : framesKept i = f.fdes.val := by simp [framesKept,inc,eh]
      rw [k_] at room ⊢
      have dv : (alloc.vec.Vec.deref f.fdes).val = f.fdes.val := by simp [alloc.vec.Vec.deref]
      obtain ⟨e,r,run,here,new⟩ := PatchFrames.frames_written buf k (alloc.vec.Vec.deref f.fdes) (alloc.vec.Vec.len f.fdes) (by simp [dv]) i.fde_slots
        (by rw [dv,triples_length,List.length_map]; omega)
      rw [dv] at here new
      refine ⟨e,?_,here,new.more fun n => by rw [triples_length,List.length_map]; omega⟩
      unfold write_frames
      simp only [eh,↓reduceIte]
      follow [↓known run]

variable [Calls σ]
theorem agree {i : Input σ} {p : PatchBlobPlan (σ := σ)} {s : Sparse} (h : Planned i p s) (native : p.header.arch ≠ .Riscv64) : Agree i p.layout := by
  have l := h.placed native
  have fl := flags_length (recordsAt i) i
  have lo := starts_length (recordsKept i) (recordsAt i)
  have ll := lens_length (recordsKept i)
  have lr := recordsKept_length i
  have hs := h.heads.sections; have hi := h.heads.incremental; have hy := h.heads.sizes; have h1 := h.heads.slots; have h2 := h.heads.dynamic; have h3 := h.heads.frames; have h4 := h.heads.jobs
  have c1 := h.counted.sized; have c2 := h.counted.hashed; have c3 := h.counted.windowed; have c4 := h.counted.snapshots
  have l1 := l.flags; have l2 := l.sizes; have l3 := l.hashes; have l4 := l.windows; have l5 := l.offsets; have l6 := l.lengths; have l7 := l.symbols
  have l8 := l.slots; have l9 := l.dynamic; have l10 := l.frames; have l11 := l.jobs; have l12 := l.snapshots
  rw [hs] at l2 l6 l7
  rw [hi] at l6 l7
  rw [hy] at l8; rw [h1] at l9; rw [h2] at l10; rw [h3] at l11; rw [h4] at l12
  rw [Nat.zero_add] at c1 c2 c3 c4
  rw [c1] at l3; rw [c2] at l4; rw [c3] at l5
  have table : (if i.incremental = true then up ((secs i).length * 4) else 0) = up (4 * (recordsKept i).length) := by
    rw [lr]; split
    · rw [Nat.mul_comm]
    · rfl
  rw [table] at l6 l7
  have p1 : p.layout.sizes.val = (tablesOf i).sizesAt := by
    unfold Tables.sizesAt; rw [tablesOf,fl]; unfold up at *; omega
  have p2 : p.layout.section_hashes.val = (tablesOf i).hashesAt := by
    unfold Tables.hashesAt; rw [← p1]; change _ = up (_ + 4 * (sizesOf (secs i)).length); unfold up at *; omega
  have p3 : p.layout.window_hashes.val = (tablesOf i).windowsAt := by
    unfold Tables.windowsAt; rw [← p2]; change _ = _ + 8 * (hashesOf (secs i)).length; omega
  have p4 : p.layout.relocation_offsets.val = (tablesOf i).offsetsAt := by
    unfold Tables.offsetsAt; rw [← p3]; change _ = _ + 8 * (windowsOf (secs i)).length; omega
  have p5 : p.layout.relocation_lengths.val = (tablesOf i).lengthsAt := by
    unfold Tables.lengthsAt; rw [← p4]; change _ = up (_ + 4 * (starts _ (recordsKept i)).length); rw [lo]; unfold up at *; omega
  have p6 : p.layout.symbol_sizes.val = (tablesOf i).symbolsAt := by
    unfold Tables.symbolsAt; rw [← p5]; change _ = up (_ + 4 * (lens (recordsKept i)).length); rw [ll]; unfold up at *; omega
  have p7 : p.layout.symtab_slots.val = (tablesOf i).slotsAt := by
    unfold Tables.slotsAt; rw [← p6]; change _ = up (_ + 4 * (sizesKept i).length); unfold up at *; omega
  have p8 : p.layout.dynsym_slots.val = (tablesOf i).dynamicAt := by
    unfold Tables.dynamicAt; rw [← p7]; change _ = _ + 8 * (i.symtab_slots.val.map (slotRow id)).length; rw [List.length_map]; omega
  have p9 : p.layout.fdes.val = (tablesOf i).framesAt := by
    unfold Tables.framesAt; rw [← p8]; change _ = _ + 8 * (i.dynsym_slots.val.map (slotRow id)).length; rw [List.length_map]; omega
  have p10 : p.layout.jobs.val = (tablesOf i).jobsAt := by
    unfold Tables.jobsAt; rw [← p9]; change _ = _ + 16 * ((framesKept i).map _).length; rw [List.length_map]; omega
  have p11 : p.layout.snapshots.val = recordsAt i := by
    rw [stop_up]; unfold Tables.stop; rw [← p10]; change _ = up (_ + 16 * (i.jobs.val.map jobRow).length); rw [List.length_map,l12,Nat.mul_comm 16]
  have p12 : p.layout.proofs.val = proofsAt i := by
    rw [l.proofs,c4,p11,proofsAt,finish_add _ (recordsAt i) (by unfold recordsAt up; omega),recordsKept]
    split <;> rfl
  exact ⟨l1,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,by rw [l.length,p12]; simp,l.small⟩

theorem no_deletions (buf : Slice Std.U8) (k : Std.Usize) {a : bald_elf_types.Arch} (d : Slice bald_input_cache_types.SectionDeletion) (native : a ≠ .Riscv64) :
    write_deletions buf k a d = ok (some (),buf) := by
  have ne : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch a .Riscv64 = ok true := by
    revert native
    cases a <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant]
  unfold write_deletions
  follow [↓known ne,↓reduceIte]

omit [Calls σ] in
theorem snapshots_kept (i : Input σ) (l : PatchBlobLayout) (buf : Slice Std.U8) (ag : Agree i l) (room : proofsAt i ≤ buf.val.length)
    (can : i.incremental = true → ∀ x ∈ secs i, Readable i.data x) :
    ∃ e q, write_snapshots buf l i.incremental (alloc.vec.Vec.deref i.fingerprint.secs) i.data = ok (some q,e) ∧ q = l.proofs ∧
      At e.val (tablesOf i).offsetsAt (CacheGc.words4 (tablesOf i).offsets) ∧ At e.val (tablesOf i).lengthsAt (CacheGc.words4 (tablesOf i).lengths) ∧
      Saved e.val (recordsAt i) (recordsKept i) ∧
      Only (fun n => ((tablesOf i).offsetsAt ≤ n ∧ n < (tablesOf i).offsetsAt + 4 * (tablesOf i).offsets.length) ∨ ((tablesOf i).lengthsAt ≤ n ∧ n < (tablesOf i).lengthsAt + 4 * (tablesOf i).lengths.length) ∨
        (recordsAt i ≤ n ∧ n < proofsAt i)) buf.val e.val := by
  obtain ⟨_,_,_,_,g1,g2,g3,g4,g5,g6,g7,g8⟩ := in_order i
  have a1 := ag.offsets; have a2 := ag.lengths; have a3 := ag.snapshots; have a4 := ag.proofs; have a5 := ag.small; have a6 := ag.length
  have lo : (tablesOf i).offsets.length = (recordsKept i).length := starts_length _ _
  have ll : (tablesOf i).lengths.length = (recordsKept i).length := lens_length _
  cases inc : i.incremental
  · have none_ : recordsKept i = [] := by simp [recordsKept,inc]
    have o0 : (tablesOf i).offsets = [] := by change starts _ (recordsKept i) = _; rw [none_]; rfl
    have l0 : (tablesOf i).lengths = [] := by change lens (recordsKept i) = _; rw [none_]; rfl
    have same : proofsAt i = recordsAt i := by unfold proofsAt; rw [none_]; rfl
    refine ⟨buf,l.snapshots,by unfold write_snapshots; simp only [Bool.false_eq_true,↓reduceIte],UScalar.eq_of_val_eq (by omega),?_,?_,by rw [none_]; trivial,Only.refl _ _⟩
    · rw [o0]; exact ⟨by simp [CacheGc.words4,part,Stub.field],by simp only [CacheGc.words4,List.flatMap_nil,List.length_nil]; omega⟩
    · rw [l0]; exact ⟨by simp [CacheGc.words4,part,Stub.field],by simp only [CacheGc.words4,List.flatMap_nil,List.length_nil]; omega⟩
  · have all : recordsKept i = (secs i).map (kept i.data) := by simp [recordsKept,inc]
    have count : (recordsKept i).length = (secs i).length := by rw [all,List.length_map]
    have items : (core.iter.traits.iterator.IteratorSliceIter Section).Yields ⟨alloc.vec.Vec.deref i.fingerprint.secs,0⟩ (secs i) := by
      simpa [alloc.vec.Vec.deref] using core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref i.fingerprint.secs) 0
    have pf : proofsAt i = finish l.snapshots.val ((secs i).map (kept i.data)) := by rw [proofsAt,all,a3]
    obtain ⟨e,q,run,qv,h1,h2,h3,new⟩ := snapshots_loop_written i.data items buf l.snapshots l.relocation_offsets l.relocation_lengths (by omega) (by omega) (by omega) (by omega) (can inc)
    rw [← pf] at qv new
    rw [a3,← all] at h1 h3; rw [← all] at h2
    rw [a1] at h1 new; rw [a2] at h2 new
    refine ⟨e,q,?_,UScalar.eq_of_val_eq (by omega),h1,h2,h3,new.more fun n => by omega⟩
    unfold write_snapshots
    simp only [↓reduceIte,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
    exact run

/-- What a blob holds: the header, each table in its place, the records and the window proofs. -/
structure Holds (i : Input σ) (h : PatchBlobHeader) (d : Bytes) : Prop where
  head : ∃ b, b.length = 112 ∧ Stores b h ∧ At d 0 b
  tables : Stored (tablesOf i) d
  records : Saved d (recordsAt i) (recordsKept i)
  proofs : At d (proofsAt i) i.fingerprint.window_proofs.val
  length : d.length = proofsAt i + i.fingerprint.window_proofs.val.length

set_option maxHeartbeats 2000000 in
/-- **The writer stores its input.** -/
theorem encoded {i : Input σ} {p : PatchBlobPlan (σ := σ)} (made : PatchBlobPlan.new i = ok (some p)) (native : i.fingerprint.arch ≠ .Riscv64)
    (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) (frame : ∀ s, framesSection i = some s → (s : Std.U32).val ≠ 2 ^ 32 - 1)
    (buf : Slice Std.U8) (len : buf.len = p.layout.encoded_len) :
    ∃ e, PatchBlobPlan.encode_into p buf = ok (some (),e) ∧ Holds i p.header e.val := by
  obtain ⟨s,plan⟩ := planned made
  have head := plan.heads
  have other : p.header.arch ≠ .Riscv64 := fun e => by
    have := head.arch; rw [e] at this
    exact native (ok_injective this).symm
  have ag := agree plan other
  have pi := plan.input
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11⟩ := in_order i
  have a0 := ag.flags; have a1 := ag.sizes; have a2 := ag.hashes; have a3 := ag.windows; have a4 := ag.symbols; have a5 := ag.slots; have a6 := ag.dynamic; have a7 := ag.frames; have a8 := ag.jobs
  have a9 := ag.proofs; have a10 := ag.length
  have n0 : buf.val.length = proofsAt i + i.fingerprint.window_proofs.val.length := by rw [← a10,← len]; simp
  have dv : (alloc.vec.Vec.deref i.fingerprint.secs).val = secs i := by simp [alloc.vec.Vec.deref]
  have items : (core.iter.traits.iterator.IteratorSliceIter Section).Yields ⟨alloc.vec.Vec.deref i.fingerprint.secs,0⟩ (secs i) := by
    simpa [alloc.vec.Vec.deref] using core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref i.fingerprint.secs) 0
  have works : (core.iter.traits.iterator.IteratorSliceIter Job).Yields ⟨i.jobs,0⟩ i.jobs.val := by
    simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice i.jobs 0
  have t1 : (sizesOf (secs i)).length = (tablesOf i).sizes.length := rfl
  have t2 : (hashesOf (secs i)).length = (tablesOf i).hashes.length := rfl
  have t3 : (windowsOf (secs i)).length = (tablesOf i).windows.length := rfl
  have t4 : (sizesKept i).length = (tablesOf i).symbols.length := rfl
  have t5 : (i.symtab_slots.val.map (slotRow id)).length = (tablesOf i).slots.length := rfl
  have t6 : (i.dynsym_slots.val.map (slotRow id)).length = (tablesOf i).dynamic.length := rfl
  have t7 : (framesKept i).length = (tablesOf i).frames.length := by change _ = ((framesKept i).map _).length; rw [List.length_map]
  have t8 : (rowsOf i.jobs.val).length = 16 * (tablesOf i).jobs.length := by
    have : rowsOf i.jobs.val = triples (i.jobs.val.map jobRow) := by rw [triples,List.flatMap_map]
    rw [this,triples_length,Nat.mul_comm]; rfl
  -- the header
  obtain ⟨e1,b,run1,bl,bs,h1,o1⟩ := head_written buf p.header p.input.opaque ⟨head.small.1,head.small.2.1,head.small.2.2.1,head.small.2.2.2.1,head.small.2.2.2.2.1,head.small.2.2.2.2.2,
    fun s is => frame s (head.frameSection ▸ is)⟩ (by omega)
  have l1 := o1.1
  -- the four tables of the sections
  obtain ⟨e2,run2,f1,f2,f3,f4,o2⟩ := sections_loop items e1 p.layout.flags p.layout.sizes p.layout.section_hashes p.layout.window_hashes (by omega) (by omega) (by omega) (by omega)
  dsimp only at f1 f2 f3 f4 o2
  have l2 := o2.1
  -- the symbols' sizes and places
  obtain ⟨y,cut,yv⟩ := symbols_taken head
  obtain ⟨e3,run3,h3,o3⟩ := symbols_written e2 p.layout.symbol_sizes y (by rw [CacheGc.words4_length,yv]; omega)
  rw [CacheGc.words4_length] at o3
  rw [yv] at h3 o3
  have l3 := o3.1
  obtain ⟨e4,run4,h4,o4⟩ := symtab_written e3 p.layout.symtab_slots i.symtab_slots (by rw [pairs_length]; omega)
  rw [pairs_length] at o4
  have l4 := o4.1
  obtain ⟨e5,run5,h5,o5⟩ := dynsym_written e4 p.layout.dynsym_slots i.dynsym_slots (by rw [pairs_length]; omega)
  rw [pairs_length] at o5
  have l5 := o5.1
  -- the frames
  obtain ⟨e6,run6,h6,o6⟩ := frames_kept i e5 p.layout.fdes (by omega)
  have l6 := o6.1
  -- the jobs, which leave marks in the flags
  have fl : (flagsOf (secs i)).length = (secs i).length := by simp [flagsOf]
  have f1 : At e6.val p.layout.flags.val (flagsOf (secs i)) := by
    refine o6.at (o5.at (o4.at (o3.at f1 ?_) ?_) ?_) ?_ <;> (intro n lo hi; omega)
  obtain ⟨e7,run7,h7,h8,o7⟩ := jobs_loop_written (alloc.vec.Vec.deref i.fingerprint.secs) p.layout.flags works e6 p.layout.jobs (flagsOf (secs i)) f1 (by rw [fl,dv]) (by omega) (by omega)
    (fun j mem => ⟨by rw [dv]; exact inside j mem,plan.sizes j mem⟩)
  rw [dv] at h7
  have l7 := o7.1
  -- the records
  obtain ⟨e8,q,run8,qv,h9,h10,h11,o8⟩ := snapshots_kept i p.layout e7 ag (by omega) (fun inc => plan.counted.readable inc)
  have l8 := o8.1
  subst qv
  -- the window proofs
  have pv : (alloc.vec.Vec.deref i.fingerprint.window_proofs).val = i.fingerprint.window_proofs.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨e9,m,run9,_,h12,o9⟩ := append_ok e8 p.layout.proofs (alloc.vec.Vec.deref i.fingerprint.window_proofs) (by rw [pv]; omega)
  rw [pv] at h12 o9
  have l9 := o9.1
  refine ⟨e9,?_,?_⟩
  · have run2 : write_sections e1 p.layout (alloc.vec.Vec.deref i.fingerprint.secs) = ok (some (),e2) := by
      unfold write_sections; simpa only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok] using run2
    have run7 : write_jobs e6 p.layout i.jobs (alloc.vec.Vec.deref i.fingerprint.secs) = ok (some (),e7) := by
      unfold write_jobs; simpa only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok] using run7
    have none_ := no_deletions e7 p.layout.deletions i.deletions native
    have same : (buf.len != p.layout.encoded_len) = false := by rw [len]; simp
    have proofs_same : (p.layout.proofs != p.layout.proofs) = false := by simp
    unfold PatchBlobPlan.encode_into
    rw [pi] at run1 ⊢
    follow [same,proofs_same,Bool.false_eq_true,↓reduceIte,↓known run1,↓known run2,↓known run3,↓known run4,↓known run5,↓known run6,↓known run7,↓known run8,↓known run9,↓known none_,↓known cut,
      ↓known (some_try ()),↓known (some_try y),↓known (some_try p.layout.proofs)]
  · have rows : triples (tablesOf i).jobs = rowsOf i.jobs.val := by change triples (i.jobs.val.map jobRow) = _; rw [triples,List.flatMap_map]
    have flags : (tablesOf i).flags = marked (secs i) (flagsOf (secs i)) i.jobs.val := rfl
    refine ⟨⟨b,bl,bs,?_⟩,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,by rw [← a9]; exact h12,by omega⟩
    · refine o9.at (o8.at (o7.at (o6.at (o5.at (o4.at (o3.at (o2.at h1 ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [bl] at hi; omega)
    · rw [← a0,flags]
      refine o9.at (o8.at h7 ?_) ?_ <;> (intro n lo hi; rw [marked_length,fl] at hi; omega)
    · rw [← a1]
      refine o9.at (o8.at (o7.at (o6.at (o5.at (o4.at (o3.at f2 ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [CacheGc.words4_length] at hi; omega)
    · rw [← a2]
      refine o9.at (o8.at (o7.at (o6.at (o5.at (o4.at (o3.at f3 ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [CacheGc.words8_length] at hi; omega)
    · rw [← a3]
      refine o9.at (o8.at (o7.at (o6.at (o5.at (o4.at (o3.at f4 ?_) ?_) ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [CacheGc.words8_length] at hi; omega)
    · refine o9.at h9 ?_
      intro n lo hi; rw [CacheGc.words4_length] at hi; omega
    · refine o9.at h10 ?_
      intro n lo hi; rw [CacheGc.words4_length] at hi; omega
    · rw [← a4]
      refine o9.at (o8.at (o7.at (o6.at (o5.at (o4.at h3 ?_) ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [CacheGc.words4_length] at hi; omega)
    · rw [← a5]
      refine o9.at (o8.at (o7.at (o6.at (o5.at h4 ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [pairs_length] at hi; omega)
    · rw [← a6]
      refine o9.at (o8.at (o7.at (o6.at h5 ?_) ?_) ?_) ?_ <;> (intro n lo hi; rw [pairs_length] at hi; omega)
    · rw [← a7]
      refine o9.at (o8.at (o7.at h6 ?_) ?_) ?_ <;> (intro n lo hi; rw [triples_length] at hi; omega)
    · rw [← a8,rows]
      refine o9.at (o8.at h8 ?_) ?_ <;> (intro n lo hi; omega)
    · exact Saved.still o9 _ _ (fun n lo hi => by have : n < proofsAt i := hi; omega) h11

#print axioms encoded
