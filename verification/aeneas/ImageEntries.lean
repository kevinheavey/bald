import ImagePlace
import CacheEncode

/-! The entries and paths, as the shipped code writes them. -/
open Aeneas Aeneas.Std Result
namespace ImageEntries
open CacheImage CacheFields CacheWrites CacheBytes CacheRows CacheEncode ImagePlace bald_input_cache_image
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

variable {T : Type}

/-- The same record as `bald-input-cache-format` has it. -/
def plain (c : bald_input_cache_image.bald_input_cache_format.CacheEntryRecord) : _root_.bald_input_cache_format.CacheEntryRecord :=
  ⟨c.path_offset,c.path_len,c.size,c.mtime_ns,c.stamp,c.symbol_count,c.first_global,c.string_table_len,c.metadata_offset,c.symbol_table_hash,c.metadata_count,c.signature_offset,c.signature_count,
    c.section_lengths_offset,c.section_lengths_count,c.gc_precompute_offset,c.gc_precompute_len,c.merge_scan_offset,c.merge_scan_len,c.patch_offset,c.patch_len⟩
private theorem offset_same (i : Std.Usize) : bald_input_cache_image.bald_input_cache_format.entry_offset i = _root_.bald_input_cache_format.entry_offset i := by
  unfold bald_input_cache_image.bald_input_cache_format.entry_offset _root_.bald_input_cache_format.entry_offset
  simp only [global_simps]; rfl
private theorem put64_same (s : Slice Std.U8) (k : Std.Usize) (v : Std.U64) :
    bald_input_cache_image.bald_binary_read.endian.ByteOrder.put_at.default (bald_input_cache_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      bald_input_cache_image.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) s k v =
    _root_.bald_input_cache_format.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_input_cache_format.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      _root_.bald_input_cache_format.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) s k v := by
  unfold bald_input_cache_image.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_input_cache_format.bald_binary_read.endian.ByteOrder.put_at.default
  simp only [global_simps,Bool.false_eq_true,↓reduceIte,bind_ok,bald_input_cache_image.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes,
    _root_.bald_input_cache_format.U64.Insts.Bald_binary_readEndianIntArrayU88TryFromSliceError.to_bytes]
private theorem put32_same (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) :
    bald_input_cache_image.bald_binary_read.endian.ByteOrder.put_at.default (bald_input_cache_image.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      bald_input_cache_image.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) s k v =
    _root_.bald_input_cache_format.bald_binary_read.endian.ByteOrder.put_at.default (_root_.bald_input_cache_format.bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
      _root_.bald_input_cache_format.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice U8)) s k v := by
  unfold bald_input_cache_image.bald_binary_read.endian.ByteOrder.put_at.default _root_.bald_input_cache_format.bald_binary_read.endian.ByteOrder.put_at.default
  simp only [global_simps,Bool.false_eq_true,↓reduceIte,bind_ok,bald_input_cache_image.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes,
    _root_.bald_input_cache_format.U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError.to_bytes]
theorem same_encode (c : bald_input_cache_image.bald_input_cache_format.CacheEntryRecord) (d : Slice Std.U8) (i : Std.Usize) :
    bald_input_cache_image.bald_input_cache_format.CacheEntryRecord.encode_at c d i = _root_.bald_input_cache_format.CacheEntryRecord.encode_at (plain c) d i := by
  unfold bald_input_cache_image.bald_input_cache_format.CacheEntryRecord.encode_at _root_.bald_input_cache_format.CacheEntryRecord.encode_at
  simp only [offset_same,put32_same,put64_same,global_simps,plain]; rfl

theorem range_cut (d : Slice Std.U8) (k n : Std.Usize) (room : k.val + n.val ≤ d.val.length) :
    ∃ t back, range_mut d k n = ok (some t,back) ∧ t.val.length = n.val ∧ ∀ x : Slice Std.U8, x.val.length = n.val → (back (some x)).val = put d.val k.val x.val := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨m,sum,mv⟩ := add_ok k n (by omega)
  obtain ⟨t,back,cut,tv,set⟩ := get_mut_exact d k m (by omega) (by omega)
  refine ⟨t,back,?_,by rw [tv,part_length _ _ _ (by omega)]; omega,fun x len => set x (by omega)⟩
  unfold range_mut
  simp only [lift,sum,some_try,bind_ok,bind_tc_ok]
  exact cut

/-- The entry for a record whose path is at `path`, as numbers. -/
def entryFor (r : Record σ) (row : Row T) (path : Nat) : Entry where
  path := ⟨path,(Slice.val r.path).length⟩
  stamp := r.stamp.val
  size := r.size.val
  mtime := r.mtime_ns.val
  symbols := r.nsyms.val
  first := r.first_global.val
  strings := r.strtab_len.val
  hash := r.symtab_hash.val
  names := ⟨row.meta.val,r.meta.val.length⟩
  signatures := ⟨row.sig.val,r.sig.val.length⟩
  lengths := ⟨row.seclens.val,r.seclens.val.length⟩
  reach := ⟨row.gc.val,row.gc_len.val⟩
  merged := ⟨row.mergescan.val,row.mergescan_len.val⟩
  patch := ⟨row.patch.val,row.patch_len.val⟩

/-- Lengths and counts have 32 bits in the file. A longer one makes the writer give up. -/
structure Narrow (r : Record σ) (row : Row T) : Prop where
  path : (Slice.val r.path).length ≤ Std.U32.max
  strings : r.strtab_len.val ≤ Std.U32.max
  names : r.meta.val.length ≤ Std.U32.max
  signatures : r.sig.val.length ≤ Std.U32.max
  lengths : r.seclens.val.length ≤ Std.U32.max
  reach : row.gc_len.val ≤ Std.U32.max
  merged : row.mergescan_len.val ≤ Std.U32.max
  patch : row.patch_len.val ≤ Std.U32.max

/-- What the writer encodes for a record. -/
def wire (r : Record σ) (row : Row T) (path : Std.Usize) : bald_input_cache_image.bald_input_cache_format.CacheEntryRecord :=
  ⟨path,Slice.len r.path,r.size,r.mtime_ns,r.stamp,r.nsyms,r.first_global,r.strtab_len,row.meta,r.symtab_hash,Slice.len r.meta,row.sig,
    Slice.len r.sig,row.seclens,Slice.len r.seclens,row.gc,row.gc_len,row.mergescan,row.mergescan_len,row.patch,row.patch_len⟩

/-- One entry in its place. -/
theorem entry_ok (r : Record σ) (row : Row T) (path : Std.Usize) (d : Slice Std.U8) (i : Std.Usize) (small : Narrow r row) (room : entryAt i.val + 152 ≤ d.val.length) :
    ∃ a e, entry r row path = ok (wire r row path) ∧ bald_input_cache_image.bald_input_cache_format.CacheEntryRecord.encode_at (wire r row path) d i = ok (some a,e) ∧
      CacheImage.Row (slot e.val i.val) (entryFor r row path.val) ∧ Only (fun n => entryAt i.val ≤ n ∧ n < entryAt i.val + 152) d.val e.val := by
  obtain ⟨a,e,run,av,b,bl,ev,holds⟩ := entry_written (plain (wire r row path)) d i
    ⟨by simpa [plain,wire] using small.path,small.strings,by simpa [plain,wire] using small.names,by simpa [plain,wire] using small.signatures,by simpa [plain,wire] using small.lengths,small.reach,small.merged,
      small.patch⟩ room
  rw [← same_encode] at run
  refine ⟨a,e,by simp only [entry,core.str.Str.len,wire,bind_ok,bind_tc_ok],run,?_,by rw [ev]; have := put_only d.val (entryAt i.val) b.val (by rw [bl]; exact room); rwa [bl] at this⟩
  have whole : slot e.val i.val = b.val := by
    have := part_self d.val (entryAt i.val) b.val (by rw [bl]; exact room)
    rw [bl] at this; rw [ev]; exact this
  rw [whole]
  have same : CacheRows.entryOf (plain (wire r row path)) = entryFor r row path.val := by simp [CacheRows.entryOf,plain,wire,entryFor]
  rw [← same]; exact holds

/-- What the file has of record `r` before its tables, with its path at `path`. -/
def Written (e : Bytes) (i : Nat) (r : Record σ) (row : Row T) (path : Nat) : Prop := CacheImage.Row (slot e i) (entryFor r row path) ∧ At e path (Slice.val r.path)

/-- Where the path of record `i` is. -/
def pathAt (p : Nat) (l : List (Record σ)) (i : Nat) : Nat := pathsEnd p (l.take i)

theorem path_next {p : Nat} {l : List (Record σ)} {i : Nat} {r : Record σ} (h : l[i]? = some r) : pathAt p l (i+1) = pathAt p l i + (Slice.val r.path).length := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp h
  unfold pathAt pathsEnd
  rw [← List.take_append_getElem lt,is]; simp [Nat.add_assoc]
theorem path_mono (p : Nat) (l : List (Record σ)) : ∀ {i j : Nat}, i ≤ j → pathAt p l i ≤ pathAt p l j := by
  intro i j le
  induction le with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    refine Nat.le_trans ih ?_
    cases h : l[k]? with
    | some r => rw [path_next h]; omega
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      unfold pathAt; rw [List.take_of_length_le (by omega),List.take_of_length_le (by omega)]
theorem path_last (p : Nat) (l : List (Record σ)) : pathAt p l l.length = pathsEnd p l := by unfold pathAt; rw [List.take_length]

theorem entries_loop (records : Slice (Record σ)) (rows : Slice (Row T)) (same : records.val.length = rows.val.length) (p : Nat)
    (small : ∀ (i : Nat) r row, records.val[i]? = some r → rows.val[i]? = some row → Narrow r row) (behind : entryAt rows.val.length ≤ p) :
    ∀ (n : Nat) (i path : Std.Usize) (d : Slice Std.U8), rows.val.length - i.val = n → i.val ≤ rows.val.length → path.val = pathAt p records.val i.val → pathsEnd p records.val ≤ d.val.length →
      ∃ e, write_entries_loop ⟨⟨⟨records,i.val⟩,⟨rows,i.val⟩⟩,i⟩ d path = ok (some (),e) ∧
        (∀ (j : Nat) r row, i.val ≤ j → records.val[j]? = some r → rows.val[j]? = some row → Written e.val j r row (pathAt p records.val j)) ∧
        Only (fun k => (entryAt i.val ≤ k ∧ k < entryAt rows.val.length) ∨ (pathAt p records.val i.val ≤ k ∧ k < pathsEnd p records.val)) d.val e.val := by
  intro n
  induction n with
  | zero =>
    intro i path d left le at_ room
    refine ⟨d,?_,fun j r row lo _ here => ?_,Only.refl _ _⟩
    · have past : ¬ i.val < records.val.length := by omega
      rw [write_entries_loop,loop.eq_1]
      unfold write_entries_loop.body
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,past]
    · have := (List.getElem?_eq_some_iff.mp here).1; omega
  | succ n ih =>
    intro i path d left le at_ room
    have cap : d.val.length ≤ Std.Usize.max := d.property
    have lt : i.val < rows.val.length := by omega
    have lt' : i.val < records.val.length := by omega
    have hr : records.val[i.val]? = some records.val[i.val] := List.getElem?_eq_getElem lt'
    have hw : rows.val[i.val]? = some rows.val[i.val] := List.getElem?_eq_getElem lt
    have narrow := small i.val _ _ hr hw
    have e1 : entryAt i.val + 152 = entryAt (i.val+1) := by simp only [entryAt,entryLength]; omega
    have e2 : entryAt (i.val+1) ≤ entryAt rows.val.length := by simp only [entryAt,entryLength]; omega
    have e3 : rows.val.length < entryAt rows.val.length := by simp only [entryAt,entryLength,entriesAt]; omega
    have low : p ≤ pathAt p records.val i.val := by unfold pathAt pathsEnd; omega
    have here := path_next (p := p) hr
    have high : pathAt p records.val (i.val+1) ≤ pathsEnd p records.val := by rw [← path_last]; exact path_mono _ _ (by omega)
    obtain ⟨j,plus,wrap,jv⟩ := Straight.plusSize i 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
    simp only [UScalar.ofNatCore_val_eq] at jv
    generalize records.val[i.val] = r at hr narrow here
    generalize rows.val[i.val] = row at hw narrow
    have rl : (Slice.len r.path).val = (Slice.val r.path).length := by simp
    obtain ⟨q,plus2,wrap2,qv⟩ := Straight.plusSize path (Slice.len r.path) (by omega)
    have wrap2 : lift (Std.Usize.wrapping_add path (Slice.len r.path)) = ok q := congrArg ok wrap2
    obtain ⟨a,d1,made,run1,h1,o1⟩ := entry_ok r row path d i narrow (by omega)
    have l1 := o1.1
    obtain ⟨t,back,cut,tl,set⟩ := range_cut d1 path (Slice.len r.path) (by omega)
    obtain ⟨c,copy,is⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t r.path (by change t.val.length = (Slice.val r.path).length; omega))
    subst is
    have ev := set r.path (by omega)
    generalize kept : back (some r.path) = d2 at ev
    have h2 : At d2.val path.val (Slice.val r.path) := by rw [ev]; exact put_at _ _ _ (by omega)
    have o2 : Only (fun k => path.val ≤ k ∧ k < path.val + (Slice.val r.path).length) d1.val d2.val := by rw [ev]; exact put_only _ _ _ (by omega)
    have l2 := o2.1
    obtain ⟨e,run,all,o3⟩ := ih j q d2 (by omega) (by omega) (by rw [jv]; omega) (by omega)
    rw [show entryAt j.val = entryAt (i.val+1) by rw [jv],show pathAt p records.val j.val = pathAt p records.val (i.val+1) by rw [jv]] at o3
    refine ⟨e,(round ?_).trans run,?_,?_⟩
    · have next : core.iter.adapters.enumerate.IteratorEnumerate.next (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (core.iter.traits.iterator.IteratorSliceIter (Record σ))
          (core.iter.traits.iterator.IteratorSliceIter (Row T))) ⟨⟨⟨records,i.val⟩,⟨rows,i.val⟩⟩,i⟩ = ok (some (i,r,row),⟨⟨⟨records,j.val⟩,⟨rows,j.val⟩⟩,j⟩) := by
        have a1 := (List.getElem?_eq_some_iff.mp hr).2; have a2 := (List.getElem?_eq_some_iff.mp hw).2
        simp [core.iter.adapters.enumerate.IteratorEnumerate.next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,lt,lt',plus,wrap,jv]
        exact ⟨a1,a2⟩
      have bytes : core.str.Str.as_bytes r.path = ok r.path := rfl
      have len : core.str.Str.len r.path = ok (Slice.len r.path) := rfl
      dsimp only
      unfold write_entries_loop.body
      follow [↓known next,↓known made,↓known run1,↓known (some_try a),↓known len,↓known cut,↓known (CacheEncode.branch_some t),↓known bytes,↓known copy,↓known plus2,↓known wrap2,kept]
    · intro k r' row' lo at_r at_w
      by_cases same_ : k = i.val
      · subst same_
        obtain rfl := Option.some.inj (hr.symm.trans at_r)
        obtain rfl := Option.some.inj (hw.symm.trans at_w)
        rw [← at_]
        refine ⟨?_,o3.at h2 ?_⟩
        · have w : (slot d1.val i.val).length = 152 := part_length _ _ _ (by change entryAt i.val + 152 ≤ _; omega)
          have a1 : At d1.val (entryAt i.val) (slot d1.val i.val) := ⟨by rw [w]; rfl,by rw [w]; omega⟩
          have a2 := o3.at (o2.at a1 (by intro n lo hi; rw [w] at hi; omega)) (by intro n lo hi; rw [w] at hi; omega)
          have whole : slot e.val i.val = slot d1.val i.val := by have := a2.1; rwa [w] at this
          rw [whole]; exact h1
        · intro n lo hi; omega
      · exact all k r' row' (by omega) at_r at_w
    · exact (o1.more fun k => by omega).trans ((o2.more fun k => by omega).trans (o3.more fun k => by omega))

/-- **Every entry and every path is written.** The rest of the file stays as it was. -/
theorem entries_written (records : Slice (Record σ)) (rows : Slice (Row T)) (d : Slice Std.U8) (paths : Std.Usize) (same : records.val.length = rows.val.length)
    (small : ∀ (i : Nat) r row, records.val[i]? = some r → rows.val[i]? = some row → Narrow r row) (behind : entryAt rows.val.length ≤ paths.val) (room : pathsEnd paths.val records.val ≤ d.val.length) :
    ∃ e, write_entries d records rows paths = ok (some (),e) ∧
      (∀ (i : Nat) r row, records.val[i]? = some r → rows.val[i]? = some row → Written e.val i r row (pathAt paths.val records.val i)) ∧
      Only (fun k => (8456 ≤ k ∧ k < entryAt rows.val.length) ∨ (paths.val ≤ k ∧ k < pathsEnd paths.val records.val)) d.val e.val := by
  obtain ⟨e,run,all,new⟩ := entries_loop records rows same paths.val small behind _ 0#usize paths d rfl (Nat.zero_le _) (by simp [pathAt,pathsEnd]) room
  refine ⟨e,?_,fun i r row => all i r row (Nat.zero_le _),new.more fun k h => ?_⟩
  · unfold write_entries
    simp only [core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.zip.default,core.iter.traits.iterator.Iterator.enumerate.default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,bind_ok,bind_tc_ok]
    exact run
  · simpa [pathAt,pathsEnd,entryAt,entriesAt,headerLength,keysLength] using h

#print axioms entries_written
