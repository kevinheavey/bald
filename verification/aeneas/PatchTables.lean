import PatchRows

/-! The tables of a patch blob, as they follow its header, and the reader that takes them apart. -/
open Aeneas Aeneas.Std Result
namespace PatchTables
open CacheImage CacheFields CacheWrites CacheEncode PatchHead PatchRows bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
set_option linter.unusedSimpArgs false

/-- The next multiple of eight. -/
def up (n : Nat) : Nat := (n + 7) / 8 * 8
theorem up_le (n : Nat) : n ≤ up n := by unfold up; omega

/-- What a blob keeps of an object behind its header, table by table. Sizes and hashes are only there for some sections. -/
structure Tables where
  flags : Bytes
  sizes : List Std.U32
  hashes : List Std.U64
  windows : List Std.U64
  /-- Where the relocation records of each section are, and how long. -/
  offsets : List Std.U32
  lengths : List Std.U32
  symbols : List Std.U32
  slots : List (Std.U32 × Std.U32)
  dynamic : List (Std.U32 × Std.U32)
  /-- Place in the input, length, place in the output. -/
  frames : List Triple
  /-- Section, size, place in the output. -/
  jobs : List Triple

namespace Tables
variable (t : Tables)
/-! Each table begins where the one before it ends, some of them at the next multiple of eight. -/
def sizesAt : Nat := up (112 + t.flags.length)
def hashesAt : Nat := up (t.sizesAt + 4 * t.sizes.length)
def windowsAt : Nat := t.hashesAt + 8 * t.hashes.length
def offsetsAt : Nat := t.windowsAt + 8 * t.windows.length
def lengthsAt : Nat := up (t.offsetsAt + 4 * t.offsets.length)
def symbolsAt : Nat := up (t.lengthsAt + 4 * t.lengths.length)
def slotsAt : Nat := up (t.symbolsAt + 4 * t.symbols.length)
def dynamicAt : Nat := t.slotsAt + 8 * t.slots.length
def framesAt : Nat := t.dynamicAt + 8 * t.dynamic.length
def jobsAt : Nat := t.framesAt + 16 * t.frames.length
def stop : Nat := t.jobsAt + 16 * t.jobs.length
end Tables

/-- Tables that agree with a header. -/
structure Fits (h : PatchBlobHeader) (t : Tables) : Prop where
  sections : t.flags.length = h.section_count.val
  known : ∀ f ∈ t.flags, Known f
  sizes : t.sizes.length = t.flags.countP sized
  hashes : t.hashes.length = t.flags.countP hashed
  windows : t.windows.length = t.flags.countP windowed
  offsets : t.offsets.length = if h.incremental then h.section_count.val else 0
  lengths : t.lengths.length = if h.incremental then h.section_count.val else 0
  symbols : t.symbols.length = h.symbol_size_count.val
  slots : t.slots.length = h.symtab_slot_count.val
  dynamic : t.dynamic.length = h.dynsym_slot_count.val
  frames : t.frames.length = h.fde_count.val
  jobs : t.jobs.length = h.job_count.val
  inside : ∀ x ∈ t.jobs, x.1.val < h.section_count.val

/-- `d` has the tables behind its header. -/
structure Stored (t : Tables) (d : Bytes) : Prop where
  flags : At d 112 t.flags
  sizes : At d t.sizesAt (CacheGc.words4 t.sizes)
  hashes : At d t.hashesAt (CacheGc.words8 t.hashes)
  windows : At d t.windowsAt (CacheGc.words8 t.windows)
  offsets : At d t.offsetsAt (CacheGc.words4 t.offsets)
  lengths : At d t.lengthsAt (CacheGc.words4 t.lengths)
  symbols : At d t.symbolsAt (CacheGc.words4 t.symbols)
  slots : At d t.slotsAt (pairs t.slots)
  dynamic : At d t.dynamicAt (pairs t.dynamic)
  frames : At d t.framesAt (triples t.frames)
  jobs : At d t.jobsAt (triples t.jobs)

/-! ### One table after the other -/

variable {σ : Type} [Foreign σ] [Calls σ]

theorem pairs_length (l : List (Std.U32 × Std.U32)) : (pairs l).length = l.length * 8 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [pairs,List.flatMap_cons,List.length_append,List.length_cons,both_length] at ih ⊢; omega
theorem triples_length (l : List Triple) : (triples l).length = l.length * 16 := by
  induction l with
  | nil => rfl
  | cons x l ih => simp only [triples,List.flatMap_cons,List.length_append,List.length_cons,triple_length] at ih ⊢; omega

theorem align_ok (c : Cursor) (room : up c.position.val ≤ c.bytes.val.length) :
    ∃ e, decode_patch_blob.closure.Insts.CoreOpsFunctionFnTupleMut1CursorOptionTuple.call () c = ok (some (),⟨c.bytes,e⟩) ∧ e.val = up c.position.val := by
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  have spec := UScalar.checked_next_multiple_of_spec c.position 8#usize
  have same : UScalar.roundUp c.position.val (8#usize : Std.Usize).val = up c.position.val := by simp [UScalar.roundUp,up,Nat.mul_comm]
  have le := up_le c.position.val
  rw [same] at spec
  cases e : UScalar.checked_next_multiple_of c.position 8#usize with
  | none =>
    rw [e] at spec
    rcases spec with spec | spec
    · simp at spec
    · have : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
      omega
  | some n =>
    rw [e] at spec
    have nv : n.val = up c.position.val := spec.2
    have run : lift (Std.Usize.checked_next_multiple_of c.position 8#usize) = ok (some n) := congrArg ok e
    obtain ⟨z,sub,wrap,zv⟩ := Straight.minusSize n c.position (by omega)
    have wrap : lift (Std.Usize.wrapping_sub n c.position) = ok z := congrArg ok wrap
    obtain ⟨m,skip,mv⟩ := skip_ok c z (by omega)
    refine ⟨m,?_,by omega⟩
    unfold decode_patch_blob.closure.Insts.CoreOpsFunctionFnTupleMut1CursorOptionTuple.call bald_binary_read.Cursor.impl.position
    follow [↓known run,↓known (some_try n),↓known sub,↓known wrap]
    exact skip

private theorem bytewise (s : Slice Std.U8) : Bytewise ⟨s,0⟩ s.val := by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice s 0

theorem sizes_read (c : Cursor) (flags : Slice Std.U8) (xs : List Std.U32) (known : ∀ f ∈ flags.val, Known f) (len : xs.length = flags.val.countP sized)
    (stored : At c.bytes.val c.position.val (CacheGc.words4 xs)) :
    ∃ v e, read_sizes c flags = ok (some v,⟨c.bytes,e⟩) ∧ v.val = spread sized 0#u32 flags.val xs ∧ e.val = c.position.val + 4 * xs.length := by
  obtain ⟨v,e,run,vv,ev⟩ := sizes_loop (bytewise flags) c (alloc.vec.Vec.with_capacity Std.U32 flags.len) xs known len stored
    (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨v,e,?_,by simpa [alloc.vec.Vec.with_capacity] using vv,ev⟩
  unfold read_sizes
  follow [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

theorem hashes_read {T : Type} (fn : core.ops.function.Fn T Std.U8 Bool) (arg : T) (has : Std.U8 → Bool) (call : ∀ f, fn.call arg f = ok (has f))
    (c : Cursor) (flags : Slice Std.U8) (small : flags.val.length ≤ Std.U32.max) (xs : List Std.U64) (len : xs.length = flags.val.countP has)
    (stored : At c.bytes.val c.position.val (CacheGc.words8 xs)) :
    ∃ v s e, read_hashes fn c flags arg = ok (some (v,s),⟨c.bytes,e⟩) ∧ v.val = spread has 0#u64 flags.val xs ∧ Marks s (places has flags.val 0) ∧
      e.val = c.position.val + 8 * xs.length := by
  obtain ⟨v,s,e,run,vv,sv,ev⟩ := hashes_loop fn arg has call (bytewise flags) c 0#u32 (alloc.vec.Vec.with_capacity _ flags.len) (alloc.vec.Vec.with_capacity Std.U64 flags.len) xs [] len stored
    (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) (by simpa using small)
    (by simp [Marks,alloc.vec.Vec.with_capacity])
  refine ⟨v,s,e,?_,by simpa [alloc.vec.Vec.with_capacity] using vv,by simpa using sv,ev⟩
  unfold read_hashes
  follow [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

theorem slots_read {T F : Type} (fn : core.ops.function.Fn F Std.U32 T) (id : F) (make : Std.U32 → T) (call : ∀ v, fn.call id v = ok (make v)) (c : Cursor)
    (count : Std.Usize) (l : List (Std.U32 × Std.U32)) (len : l.length = count.val) (stored : At c.bytes.val c.position.val (pairs l)) :
    ∃ m e, read_symbol_slots (σ := σ) fn c count id = ok (some m,⟨c.bytes,e⟩) ∧ m.entries = (l.map fun x => (x.1,make x.2)).reverse ∧ e.val = c.position.val + 8 * l.length := by
  obtain ⟨i,e,run,iv,ev⟩ := records_ok (N := 8#usize) (by decide) c count (by rw [pairs_length,len]; rfl) stored
  obtain ⟨m,loop,mv⟩ := slots_loop (σ := σ) fn id make call ⟨c.bytes,e⟩ l i ⟨[]⟩ iv
  refine ⟨m,e,?_,by simpa using mv,by rw [ev,pairs_length]; omega⟩
  unfold read_symbol_slots
  follow [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,↓known run,↓known (some_try i),↓known loop]

theorem jobs_read (c : Cursor) (count sections : Std.Usize) (l : List Triple) (len : l.length = count.val) (inside : ∀ x ∈ l, x.1.val < sections.val)
    (stored : At c.bytes.val c.position.val (triples l)) :
    ∃ m e, read_jobs (σ := σ) c count sections = ok (some m,⟨c.bytes,e⟩) ∧
      m.entries = (l.map fun x => (x.1,x.2.2,core.convert.num.FromU64U32.from x.2.1)).reverse := by
  obtain ⟨i,e,run,iv,_⟩ := records_ok (N := 16#usize) (by decide) c count (by rw [triples_length,len]; rfl) stored
  obtain ⟨m,loop,mv⟩ := jobs_loop (σ := σ) ⟨c.bytes,e⟩ sections l i ⟨[]⟩ iv inside
  refine ⟨m,e,?_,by simpa using mv⟩
  unfold read_jobs
  follow [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,↓known run,↓known (some_try i),↓known loop]

/-- The words of a table, as the reader cuts it. -/
theorem chunks_ok (r : Slice Std.U8) (l : List Std.U32) (rv : r.val = CacheGc.words4 l) :
    ∃ (c : Slice Word) (rest : Slice Std.U8), core.slice.Slice.as_chunks 4#usize r = ok (c,rest) ∧ c.val.map value = l := by
  have len : r.val.length = l.length * 4 := by rw [rv,CacheGc.words4_length]
  have cap : r.val.length ≤ Std.Usize.max := r.property
  refine ⟨Slice.from (l.map core.num.U32.to_le_bytes) (by rw [List.length_map]; omega),_,core.slice.Slice.as_chunks.exact 4#usize r _ (by decide) ?_,?_⟩
  · rw [Slice.from_val,rv,CacheGc.words4,List.flatMap_map]; rfl
  · rw [Slice.from_val,List.map_map]
    conv => rhs; rw [← List.map_id l]
    refine List.map_congr_left fun v _ => UScalar.eq_of_val_eq ?_
    simp only [Function.comp_apply,value,Stub.word32]
    exact le32_value v

theorem snapshots_read (blob : Slice Std.U8) (a b : Slice Word) (len : b.val.length = a.val.length)
    (inside : ∀ x ∈ a.val.zip b.val, (value x.1).val + (value x.2).val ≤ blob.val.length) :
    ∃ v, read_snapshots blob a b = ok (some v) ∧ v.val = (a.val.zip b.val).map fun x => (value x.1,value x.2) := by
  have whole : ∀ s : Slice Word, (core.iter.traits.iterator.IteratorSliceIter Word).Yields ⟨s,0⟩ s.val := fun s => by
    simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice s 0
  obtain ⟨v,run,vv⟩ := snapshots_loop blob (whole a) ⟨b,0⟩ b.val (alloc.vec.Vec.with_capacity _ a.len) (whole b) len inside (by simp [alloc.vec.Vec.with_capacity])
  refine ⟨v,?_,by simpa [alloc.vec.Vec.with_capacity] using vv⟩
  unfold read_snapshots
  follow [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

/-- Rows that a closure turns into values. -/
theorem collected {N : Std.Usize} (wide : N.val ≠ 0) {α β : Type} (bytes : α → Bytes) (row : ∀ a, (bytes a).length = N.val) (fn : core.ops.function.FnMut Unit (bald_binary_read.FixedRecord N) β)
    (make : α → β) (call : ∀ (r : bald_binary_read.FixedRecord N) a, r.bytes.val = bytes a → fn.call_mut () r = ok (make a,()))
    (l : List α) (i : Rows N) (h : i.bytes.val = l.flatMap bytes) :
    ∃ m v, core.iter.traits.iterator.Iterator.map.default (rowsInst N) fn i () = ok m ∧
      core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (rowsInst N) fn) (core.iter.traits.collect.FromIteratorVec β) m = ok v ∧
      v.val = l.map make := by
  have yields : ∀ (l : List α) (i : Rows N), i.bytes.val = l.flatMap bytes →
      (core.iter.traits.iterator.IteratorMap (rowsInst N) fn).Yields ⟨i,()⟩ (l.map make) := by
    intro l
    induction l with
    | nil =>
      intro i h
      refine .nil (t := ⟨i,()⟩) ?_
      simp [core.iter.adapters.map.Map.next,row_none wide i h]
    | cons x l ih =>
      intro i h
      obtain ⟨r,j,step,rv,jv⟩ := row_next i (r := bytes x) (rest := l.flatMap bytes) (row x) h
      refine .cons (t := ⟨j,()⟩) ?_ (ih j jv)
      simp [core.iter.adapters.map.Map.next,step,call r x rv]
  have long : l.length ≤ (l.flatMap bytes).length := by
    clear h yields
    induction l with
    | nil => simp
    | cons x l ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,row]; omega
  obtain ⟨v,run,vv⟩ := (yields l i h).collect (by rw [List.length_map]; have := i.bytes.property; rw [h] at this; omega)
  exact ⟨_,v,rfl,run,vv⟩

/-! ### The whole blob -/

def frameOf (x : Triple) : FdeBlobRec := ⟨x.1,x.2.1,if x.2.2 = core.num.U64.MAX then none else some x.2.2⟩

/-- What the reader makes of the tables. -/
structure View (h : PatchBlobHeader) (t : Tables) (v : PatchBlobView) : Prop where
  aggregate : v.aggregate_hash = h.aggregate_hash
  branches : v.branch_hash = h.branch_hash
  tls : v.tls_shape = h.tls_shape
  notes : v.notes = h.notes
  arch : PatchArch.arch h.arch = ok v.arch
  headers : v.shdr_hash = h.shdr_hash
  strings : v.strtab_hash = h.strtab_hash
  incremental : v.incremental = h.incremental
  exports : v.has_dynsym = h.has_dynsym
  symtab : PatchSymtab.section h.symtab_idx = ok v.symtab_idx
  masked : v.masked_symtab_hash = h.masked_symtab_hash
  symtabAt : v.out_symtab_off = h.out_symtab_off
  dynsymAt : v.out_dynsym_off = h.out_dynsym_off
  frameHash : v.eh_struct_hash = h.eh_struct_hash
  frameSection : v.eh_shndx = h.eh_shndx
  flags : v.flags.val = t.flags
  sizes : v.sizes.val = spread sized 0#u32 t.flags t.sizes ∧ v.sizes_off.val = t.sizesAt
  hashes : v.sechash.val = spread hashed 0#u64 t.flags t.hashes ∧ v.sechash_off.val = t.hashesAt ∧ Marks v.sechash_slot (places hashed t.flags 0)
  windows : v.winhash.val = spread windowed 0#u64 t.flags t.windows ∧ v.winhash_off.val = t.windowsAt ∧ Marks v.window_slot (places windowed t.flags 0)
  symbols : v.sym_sizes.val = t.symbols ∧ v.sym_size_off.val = t.symbolsAt
  slots : v.sym_slots.entries = t.slots.reverse
  dynamic : v.dynsym_slots.entries = t.dynamic.reverse
  frames : v.fdes.val = t.frames.map frameOf
  jobs : v.jobs.entries = (t.jobs.map fun x => (x.1,x.2.2,core.convert.num.FromU64U32.from x.2.1)).reverse
  deletions : v.deletions.entries = []
  records : v.rela_snap.val = t.offsets.zip t.lengths

private theorem hashed_call (f : Std.U8) : decode_patch_blob.closure_1.Insts.CoreOpsFunctionFnTupleU8Bool.call () f = ok (hashed f) := by
  have mask : CHECK_BITS = 56#u8 := by simp only [global_simps]; rfl
  unfold decode_patch_blob.closure_1.Insts.CoreOpsFunctionFnTupleU8Bool.call hashed kind
  rw [mask]; simp only [lift,bind_ok,bind_tc_ok]
private theorem windowed_call (f : Std.U8) : decode_patch_blob.closure_2.Insts.CoreOpsFunctionFnTupleU8Bool.call () f = ok (windowed f) := by
  unfold decode_patch_blob.closure_2.Insts.CoreOpsFunctionFnTupleU8Bool.call windowed
  simp only [lift,bind_ok,bind_tc_ok]
  congr 1
  by_cases z : f &&& 4#u8 = 0#u8 <;> simp [z]

/-- **The reader gives the stored tables.** `split` takes off the proofs of the relocation windows, which can follow the tables. -/
theorem read_exact {d b : Slice Std.U8} {h : PatchBlobHeader} {t : Tables} {w : bald_input_window_proof.WindowProofs} (long : 112 ≤ d.val.length)
    (head : Stores (d.val.take 112) h) (native : h.arch ≠ .Riscv64) (small : h.section_count.val ≤ Std.U32.max)
    (split : split_payload (σ := σ) d h.section_count = ok (some (b,w))) (fits : Fits h t) (st : Stored t b.val)
    (inside : ∀ x ∈ t.offsets.zip t.lengths, x.1.val + x.2.val ≤ b.val.length) :
    ∃ v, decode_patch_blob (σ := σ) d = ok (some v) ∧ View h t v ∧ v.window_proofs = w ∧ v.blob = b := by
  obtain ⟨o,decode,which⟩ := header_decoded d
  obtain ⟨h',rfl,_,same⟩ : ∃ h', o = some h' ∧ 112 ≤ d.val.length ∧ Stores (d.val.take 112) h' := by
    rcases which with ⟨h',x⟩ | ⟨_,no⟩
    · exact ⟨h',x⟩
    · exact absurd ⟨long,h,head⟩ no
  obtain rfl := stores_unique same head
  have rooms := st.flags.2
  have l1 : t.sizesAt ≤ b.val.length := Nat.le_trans (Nat.le_add_right _ _) st.sizes.2
  have start : bald_binary_read.Cursor.at b PATCH_BLOB_HEADER_LEN = ok (some ⟨b,112#usize⟩) := by
    have r : (112#usize : Std.Usize) ≤ b.len := by have : 112 ≤ b.val.length := by omega
                                                   scalar_tac
    simp [bald_binary_read.Cursor.at,PATCH_BLOB_HEADER_LEN,core.bool.Bool.then_some,r]
  obtain ⟨fl,p1,takeFlags,flv,p1v⟩ := take_ok ⟨b,112#usize⟩ h'.section_count (x := t.flags) fits.sections.symm st.flags
  have p1v : p1.val = 112 + t.flags.length := p1v
  obtain ⟨p2,align1,p2v⟩ := align_ok ⟨b,p1⟩ (by change up p1.val ≤ _; rw [p1v]; exact l1)
  have p2v : p2.val = t.sizesAt := by rw [p2v]; change up p1.val = _; rw [p1v]; rfl
  obtain ⟨sizes,p3,readSizes,sizesv,p3v⟩ := sizes_read ⟨b,p2⟩ fl t.sizes (by rw [flv]; exact fits.known) (by rw [flv]; exact fits.sizes) (by rw [p2v]; exact st.sizes)
  have p3v : p3.val = t.sizesAt + 4 * t.sizes.length := by rw [p3v,p2v]
  have l2 : t.hashesAt ≤ b.val.length := Nat.le_trans (Nat.le_add_right _ _) st.hashes.2
  obtain ⟨p4,align2,p4v⟩ := align_ok ⟨b,p3⟩ (by change up p3.val ≤ _; rw [p3v]; exact l2)
  have p4v : p4.val = t.hashesAt := by rw [p4v]; change up p3.val = _; rw [p3v]; rfl
  have few : fl.val.length ≤ Std.U32.max := by rw [flv,fits.sections]; exact small
  obtain ⟨hashes,hm,p5,readHashes,hashesv,hmv,p5v⟩ := hashes_read decode_patch_blob.closure_1.Insts.CoreOpsFunctionFnTupleU8Bool () hashed hashed_call ⟨b,p4⟩ fl few t.hashes
    (by rw [flv]; exact fits.hashes) (by rw [p4v]; exact st.hashes)
  have p5v : p5.val = t.windowsAt := by rw [p5v,p4v]; rfl
  obtain ⟨windows,wm,p6,readWindows,windowsv,wmv,p6v⟩ := hashes_read decode_patch_blob.closure_2.Insts.CoreOpsFunctionFnTupleU8Bool () windowed windowed_call ⟨b,p5⟩ fl few t.windows
    (by rw [flv]; exact fits.windows) (by rw [p5v]; exact st.windows)
  have p6v : p6.val = t.offsetsAt := by rw [p6v,p5v]; rfl
  obtain ⟨n,nv,known⟩ : ∃ n : Std.Usize, n.val = 4 * t.offsets.length ∧
      ((h'.incremental = true ∧ lift (Std.Usize.checked_mul h'.section_count 4#usize) = ok (some n)) ∨ (h'.incremental = false ∧ n = 0#usize)) := by
    have o := fits.offsets
    cases inc : h'.incremental
    · rw [inc] at o; exact ⟨0#usize,by simpa using o,.inr ⟨rfl,rfl⟩⟩
    · rw [inc] at o
      have room := st.offsets.2; rw [CacheGc.words4_length] at room
      have cap : b.val.length ≤ Std.Usize.max := b.property
      simp only [↓reduceIte] at o
      obtain ⟨m,run,mv⟩ := mul_ok h'.section_count 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      exact ⟨m,by rw [mv,o]; simp only [UScalar.ofNatCore_val_eq]; omega,.inl ⟨rfl,congrArg ok run⟩⟩
  have ln : t.lengths.length = t.offsets.length := by rw [fits.lengths,fits.offsets]
  obtain ⟨r1,p7,take1,r1v,p7v⟩ := take_ok ⟨b,p6⟩ n (x := CacheGc.words4 t.offsets) (by rw [nv,CacheGc.words4_length]; omega) (by rw [p6v]; exact st.offsets)
  have p7v : p7.val = t.offsetsAt + 4 * t.offsets.length := by rw [p7v,p6v,CacheGc.words4_length]; omega
  obtain ⟨c1,rest1,chunk1,c1v⟩ := chunks_ok r1 t.offsets r1v
  obtain ⟨p8,align3,p8v⟩ := align_ok ⟨b,p7⟩ (by change up p7.val ≤ _; rw [p7v]; exact Nat.le_trans (Nat.le_add_right _ _) st.lengths.2)
  have p8v : p8.val = t.lengthsAt := by rw [p8v]; change up p7.val = _; rw [p7v]; rfl
  obtain ⟨r2,p9,take2,r2v,p9v⟩ := take_ok ⟨b,p8⟩ n (x := CacheGc.words4 t.lengths) (by rw [nv,CacheGc.words4_length]; omega) (by rw [p8v]; exact st.lengths)
  have p9v : p9.val = t.lengthsAt + 4 * t.lengths.length := by rw [p9v,p8v,CacheGc.words4_length]; omega
  obtain ⟨c2,rest2,chunk2,c2v⟩ := chunks_ok r2 t.lengths r2v
  obtain ⟨p10,align4,p10v⟩ := align_ok ⟨b,p9⟩ (by change up p9.val ≤ _; rw [p9v]; exact Nat.le_trans (Nat.le_add_right _ _) st.symbols.2)
  have p10v : p10.val = t.symbolsAt := by rw [p10v]; change up p9.val = _; rw [p9v]; rfl
  obtain ⟨i1,p11,rows1,i1v,p11v⟩ := records_ok (N := 4#usize) (by decide) ⟨b,p10⟩ h'.symbol_size_count (x := CacheGc.words4 t.symbols)
    (by rw [CacheGc.words4_length,fits.symbols]; rfl) (by rw [p10v]; exact st.symbols)
  have p11v : p11.val = t.symbolsAt + 4 * t.symbols.length := by rw [p11v,p10v,CacheGc.words4_length]; omega
  obtain ⟨m1,symbols,map1,collect1,symbolsv⟩ := collected (N := 4#usize) (by decide) le32 le32_length decode_patch_blob.closure_3.Insts.CoreOpsFunctionFnMutTupleFixedRecord14U32 id
    (fun r a rv => by
      have := field32 0#usize r a (by rw [rv]; exact ⟨part_all _ _ rfl,by simp⟩)
      change decode_patch_blob.closure_3.Insts.CoreOpsFunctionFnMutTupleFixedRecord14U32.call_mut () r = _
      unfold decode_patch_blob.closure_3.Insts.CoreOpsFunctionFnMutTupleFixedRecord14U32.call_mut
      follow [↓CacheFields.known this,id]) t.symbols i1 i1v
  obtain ⟨p12,align5,p12v⟩ := align_ok ⟨b,p11⟩ (by change up p11.val ≤ _; rw [p11v]; exact Nat.le_trans (Nat.le_add_right _ _) st.slots.2)
  have p12v : p12.val = t.slotsAt := by rw [p12v]; change up p11.val = _; rw [p11v]; rfl
  obtain ⟨slots,p13,readSlots,slotsv,p13v⟩ := slots_read (σ := σ) P.Insts.CoreOpsFunctionFnTupleU32SymbolTableId bald_input_types.SymbolTableId.from_u32 id (fun _ => rfl) ⟨b,p12⟩
    h'.symtab_slot_count t.slots fits.slots (by rw [p12v]; exact st.slots)
  have p13v : p13.val = t.dynamicAt := by rw [p13v,p12v]; rfl
  obtain ⟨dynamic,p14,readDynamic,dynamicv,p14v⟩ := slots_read (σ := σ) P.Insts.CoreOpsFunctionFnTupleU32DynamicSymbolId bald_input_types.DynamicSymbolId.from_u32 id (fun _ => rfl) ⟨b,p13⟩
    h'.dynsym_slot_count t.dynamic fits.dynamic (by rw [p13v]; exact st.dynamic)
  have p14v : p14.val = t.framesAt := by rw [p14v,p13v]; rfl
  obtain ⟨i2,p15,rows2,i2v,p15v⟩ := records_ok (N := 16#usize) (by decide) ⟨b,p14⟩ h'.fde_count (x := triples t.frames)
    (by rw [triples_length,fits.frames]; rfl) (by rw [p14v]; exact st.frames)
  have p15v : p15.val = t.jobsAt := by rw [p15v,p14v,triples_length]; unfold Tables.jobsAt; omega
  obtain ⟨m2,frames,map2,collect2,framesv⟩ := collected (N := 16#usize) (by decide) triple triple_length decode_patch_blob.closure_4.Insts.CoreOpsFunctionFnMutTupleFixedRecord116FdeBlobRec frameOf
    (fun r a rv => by
      obtain ⟨x,y,z⟩ := triple_fields r a rv
      change decode_patch_blob.closure_4.Insts.CoreOpsFunctionFnMutTupleFixedRecord116FdeBlobRec.call_mut () r = _
      unfold decode_patch_blob.closure_4.Insts.CoreOpsFunctionFnMutTupleFixedRecord116FdeBlobRec.call_mut FdeBlobRec.read
      follow [↓CacheFields.known x,↓CacheFields.known y,↓CacheFields.known z,core.bool.Bool.then_some,frameOf]
      by_cases top : a.2.2 = core.num.U64.MAX <;> simp [top]) t.frames i2 i2v
  obtain ⟨jobs,p16,readJobs,jobsv⟩ := jobs_read (σ := σ) ⟨b,p15⟩ h'.job_count h'.section_count t.jobs fits.jobs fits.inside (by rw [p15v]; exact st.jobs)
  have other : PatchArch.Insts.CoreCmpPartialEqPatchArch.eq h'.arch .Riscv64 = ok false := by
    cases a : h'.arch <;> first | rfl | exact absurd a native
  have cl : c2.val.length = c1.val.length := by have := congrArg List.length c1v; have := congrArg List.length c2v; simp only [List.length_map] at *; omega
  have zipped : (c1.val.zip c2.val).map (fun x => (value x.1,value x.2)) = t.offsets.zip t.lengths := by
    rw [← c1v,← c2v,List.zip_map]; rfl
  obtain ⟨records,readRecords,recordsv⟩ := snapshots_read b c1 c2 cl (fun x mem => inside (value x.1,value x.2) (by rw [← zipped]; exact List.mem_map_of_mem mem))
  obtain ⟨arch,archRun⟩ : ∃ a, PatchArch.arch h'.arch = ok a := by cases h'.arch <;> exact ⟨_,rfl⟩
  obtain ⟨symtab,symtabRun⟩ : ∃ a, PatchSymtab.section h'.symtab_idx = ok a := by
    unfold PatchSymtab.section core.cmp.PartialEq.ne.trait_default core.cmp.PartialEq.ne.default
    simp [PatchSymtab.Insts.CoreCmpPartialEqPatchSymtab,PatchSymtab.Insts.CoreCmpPartialEqPatchSymtab.eq,lift,core.bool.Bool.then_some,bald_input_types.SectionId.from_u32]
  have at_ : ∀ c : Cursor, bald_binary_read.Cursor.impl.position c = ok c.position := fun _ => rfl
  have none_ : std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default bald_input_types.SectionId (alloc.vec.Vec (Std.U32 × Std.U32))
      (rustc_hash.FxBuildHasher.Insts.CoreDefaultDefault (σ := σ)) = ok ⟨[]⟩ := rfl
  refine ⟨⟨w,h'.aggregate_hash,h'.branch_hash,h'.tls_shape,h'.notes,arch,h'.shdr_hash,h'.strtab_hash,h'.incremental,h'.has_dynsym,symtab,h'.masked_symtab_hash,h'.out_symtab_off,
    h'.out_dynsym_off,dynamic,h'.eh_struct_hash,h'.eh_shndx,frames,symbols,p10,slots,fl,sizes,p2,p4,p5,hashes,hm,windows,wm,records,jobs,⟨[]⟩,b⟩,?_,?_,rfl,rfl⟩
  · unfold decode_patch_blob
    rcases known with ⟨inc,times⟩ | ⟨inc,rfl⟩
    · follow [↓CacheFields.known decode,↓CacheFields.known (some_try h'),inc,↓reduceIte,Bool.false_eq_true,↓CacheFields.known times,↓CacheFields.known split,↓CacheFields.known start,
        ↓CacheFields.known takeFlags,↓CacheFields.known (some_try fl),↓CacheFields.known align1,↓CacheFields.known (at_ _),↓CacheFields.known readSizes,↓CacheFields.known align2,
        ↓CacheFields.known readHashes,↓CacheFields.known readWindows,↓CacheFields.known take1,↓CacheFields.known chunk1,↓CacheFields.known align3,↓CacheFields.known take2,
        ↓CacheFields.known chunk2,↓CacheFields.known align4,↓CacheFields.known rows1,↓CacheFields.known map1,↓CacheFields.known collect1,↓CacheFields.known align5,
        ↓CacheFields.known readSlots,↓CacheFields.known readDynamic,↓CacheFields.known rows2,↓CacheFields.known map2,↓CacheFields.known collect2,↓CacheFields.known readJobs,
        ↓CacheFields.known other,↓CacheFields.known none_,↓CacheFields.known readRecords,↓CacheFields.known archRun,↓CacheFields.known symtabRun]
    · follow [↓CacheFields.known decode,↓CacheFields.known (some_try h'),inc,↓reduceIte,Bool.false_eq_true,↓CacheFields.known split,↓CacheFields.known start,
        ↓CacheFields.known takeFlags,↓CacheFields.known (some_try fl),↓CacheFields.known align1,↓CacheFields.known (at_ _),↓CacheFields.known readSizes,↓CacheFields.known align2,
        ↓CacheFields.known readHashes,↓CacheFields.known readWindows,↓CacheFields.known take1,↓CacheFields.known chunk1,↓CacheFields.known align3,↓CacheFields.known take2,
        ↓CacheFields.known chunk2,↓CacheFields.known align4,↓CacheFields.known rows1,↓CacheFields.known map1,↓CacheFields.known collect1,↓CacheFields.known align5,
        ↓CacheFields.known readSlots,↓CacheFields.known readDynamic,↓CacheFields.known rows2,↓CacheFields.known map2,↓CacheFields.known collect2,↓CacheFields.known readJobs,
        ↓CacheFields.known other,↓CacheFields.known none_,↓CacheFields.known readRecords,↓CacheFields.known archRun,↓CacheFields.known symtabRun]
  · exact ⟨rfl,rfl,rfl,rfl,archRun,rfl,rfl,rfl,rfl,symtabRun,rfl,rfl,rfl,rfl,rfl,flv,⟨by rw [sizesv,flv],p2v⟩,⟨by rw [hashesv,flv],p4v,by rw [← flv]; exact hmv⟩,
      ⟨by rw [windowsv,flv],p5v,by rw [← flv]; exact wmv⟩,⟨by simpa using symbolsv,p10v⟩,by simpa using slotsv,by simpa using dynamicv,framesv,jobsv,rfl,by rw [recordsv,zipped]⟩

#print axioms read_exact
