import RecordRepairs

/-! **Where the reader says that sizes, hashes and relocation records are**: in their places in the stored tables. -/
open Aeneas Aeneas.Std Result
namespace RecordPlaces
open CacheImage CacheFields CacheWrites CacheBytes PatchRows PatchTables bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

abbrev Mark := core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner

private theorem row (base : Std.Usize) (z : Mark) (one : 1 ≤ z.inner.val.val) (room : base.val + 8 * (z.inner.val.val - 1) ≤ Std.Usize.max) :
    ∃ a b c d : Std.Usize, lift (UScalar.cast .Usize z.inner.val) = ok a ∧ a - 1#usize = ok b ∧ lift (Std.Usize.wrapping_sub a 1#usize) = ok b ∧ b * 8#usize = ok c ∧
      lift (Std.Usize.wrapping_mul b 8#usize) = ok c ∧ base + c = ok d ∧ lift (Std.Usize.wrapping_add base c) = ok d ∧ d.val = base.val + 8 * (z.inner.val.val - 1) := by
  have av : (UScalar.cast .Usize z.inner.val : Std.Usize).val = z.inner.val.val := Std.U32.cast_Usize_val_eq _
  obtain ⟨b,b1,b2,bv⟩ := Straight.minusSize (UScalar.cast .Usize z.inner.val) 1#usize (by rw [av]; exact one)
  have bv : b.val = z.inner.val.val - 1 := by rw [bv,av]; rfl
  obtain ⟨c,c1,c2,cv⟩ := Straight.timesSize b 8#usize (by rw [bv]; change _ * 8 ≤ _; omega)
  have cv : c.val = 8 * (z.inner.val.val - 1) := by rw [cv,bv]; exact Nat.mul_comm _ _
  obtain ⟨d,d1,d2,dv⟩ := Straight.plusSize base c (by rw [cv]; exact room)
  exact ⟨_,b,c,d,rfl,b1,congrArg ok b2,c1,congrArg ok c2,d1,congrArg ok d2,by rw [dv,cv]⟩

private theorem get_mark (z : Mark) : core.num.nonzero.NonZero.get core.num.nonzero.ZeroablePrimitiveU32 z = ok z.inner.val := rfl

private theorem hash_row (v : PatchBlobView) (z : Mark) (one : 1 ≤ z.inner.val.val) (room : v.sechash_off.val + 8 * (z.inner.val.val - 1) ≤ Std.Usize.max) :
    ∃ o, PatchBlobView.hash_field_offsets.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once (v,8#usize) z = ok o ∧
      o.val = v.sechash_off.val + 8 * (z.inner.val.val - 1) := by
  obtain ⟨a,b,c,d,ea,b1,b2,c1,c2,d1,d2,dv⟩ := row v.sechash_off z one room
  have d3 := ok_injective d2
  refine ⟨d,?_,dv⟩
  unfold PatchBlobView.hash_field_offsets.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once
  follow [↓known (get_mark z),↓known ea,↓known b1,↓known b2,↓known c1,↓known c2,d1,d2,d3]

private theorem window_row (v : PatchBlobView) (z : Mark) (one : 1 ≤ z.inner.val.val) (room : v.winhash_off.val + 8 * (z.inner.val.val - 1) ≤ Std.Usize.max) :
    ∃ o, PatchBlobView.hash_field_offsets.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once (v,8#usize) z = ok o ∧
      o.val = v.winhash_off.val + 8 * (z.inner.val.val - 1) := by
  obtain ⟨a,b,c,d,ea,b1,b2,c1,c2,d1,d2,dv⟩ := row v.winhash_off z one room
  have d3 := ok_injective d2
  refine ⟨d,?_,dv⟩
  unfold PatchBlobView.hash_field_offsets.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize.call_once
  follow [↓known (get_mark z),↓known ea,↓known b1,↓known b2,↓known c1,↓known c2,d1,d2,d3]

/-- The row of section `s` in a table at `base`, which has rows of eight bytes for the sections whose flags are `has`. -/
def rowOf (has : Std.U8 → Bool) (base : Nat) (flags : Bytes) (s : Nat) : Option Nat := ((places has flags 0)[s]?.join).map fun m => base + 8 * (m - 1)

/-- **The two hashes of a section are where the tables have its rows.** -/
theorem hash_places {h : bald_input_cache_types.patch_header.PatchBlobHeader} {t : Tables} {v : PatchBlobView} (view : View h t v) (hashes : t.hashes.length = t.flags.countP hashed)
    (windows : t.windows.length = t.flags.countP windowed) (room : t.stop ≤ Std.Usize.max) (s : bald_input_types.SectionId) (inside : (s : Std.U32).val < t.flags.length) :
    ∃ f, PatchBlobView.hash_field_offsets v s = ok (some f) ∧ f.section.map (·.val) = rowOf hashed t.hashesAt t.flags (s : Std.U32).val ∧
      f.relocation_window.map (·.val) = rowOf windowed t.windowsAt t.flags (s : Std.U32).val := by
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := RecordRepairs.order t
  have placed (has : Std.U8 → Bool) : ∀ (fs : Bytes) n, (places has fs n).length = fs.length := by
    intro fs; induction fs with
    | nil => intro n; rfl
    | cons f fs ih => intro n; unfold places; split <;> simp [ih]
  -- The mark of the section in one of the two lists.
  have mark {slots : Slots} {has : Std.U8 → Bool} (marks : Marks slots (places has t.flags 0)) :
      ∃ x, core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Option Mark)) (alloc.vec.Vec.deref slots) (UScalar.cast .Usize (s : Std.U32)) = ok (some x) ∧
        (places has t.flags 0)[(s : Std.U32).val]? = some (x.map fun z => z.inner.val.val) := by
    have len : slots.val.length = t.flags.length := by rw [← placed has t.flags 0,← marks]; simp
    refine ⟨slots.val[(s : Std.U32).val]'(by omega),?_,by rw [← marks,List.getElem?_map,List.getElem?_eq_getElem (by omega)]; rfl⟩
    have iv : (UScalar.cast .Usize (s : Std.U32) : Std.Usize).val = (s : Std.U32).val := Std.U32.cast_Usize_val_eq _
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,iv]
    simp [List.getElem?_eq_getElem (show (s : Std.U32).val < slots.val.length by omega)]
  obtain ⟨x,gx,px⟩ := mark view.hashes.2.2
  obtain ⟨y,gy,py⟩ := mark view.windows.2.2
  -- A mark is the number of a row.
  have low {A : Type} [Inhabited A] {xs : List A} {has : Std.U8 → Bool} (len : xs.length = t.flags.countP has) {z : Mark}
      (p : (places has t.flags 0)[(s : Std.U32).val]? = some (some z.inner.val.val)) : 1 ≤ z.inner.val.val ∧ z.inner.val.val ≤ xs.length := by
    obtain ⟨k,e,lt,_⟩ := RecordRepairs.section_row has (default : A) t.flags 0 _ _ p
    omega
  have a0 := view.hashes.2.1; have b0 := view.windows.2.1
  obtain ⟨p,ep,pv⟩ : ∃ p, core.option.Option.map PatchBlobView.hash_field_offsets.closure.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize x (v,8#usize) = ok p ∧
      p.map (·.val) = rowOf hashed t.hashesAt t.flags (s : Std.U32).val := by
    unfold rowOf
    rw [px]
    cases x with
    | none => exact ⟨none,rfl,rfl⟩
    | some z =>
      obtain ⟨l1,l2⟩ := low (xs := t.hashes) hashes px
      obtain ⟨o,run,ov⟩ := hash_row v z l1 (by rw [a0]; omega)
      exact ⟨some o,by simp only [core.option.Option.map]; rw [run]; simp only [bind_ok,bind_tc_ok],by simp [ov,a0]⟩
  obtain ⟨q,eq,qv⟩ : ∃ q, core.option.Option.map PatchBlobView.hash_field_offsets.closure_1.Insts.CoreOpsFunctionFnOnceTupleNonZeroU32NonZeroU32InnerUsize y (v,8#usize) = ok q ∧
      q.map (·.val) = rowOf windowed t.windowsAt t.flags (s : Std.U32).val := by
    unfold rowOf
    rw [py]
    cases y with
    | none => exact ⟨none,rfl,rfl⟩
    | some z =>
      obtain ⟨l1,l2⟩ := low (xs := t.windows) windows py
      obtain ⟨o,run,ov⟩ := window_row v z l1 (by rw [b0]; omega)
      exact ⟨some o,by simp only [core.option.Option.map]; rw [run]; simp only [bind_ok,bind_tc_ok],by simp [ov,b0]⟩
  refine ⟨⟨p,q⟩,?_,pv,qv⟩
  have index : bald_input_types.SectionId.index s = ok (UScalar.cast .Usize (s : Std.U32)) := rfl
  unfold PatchBlobView.hash_field_offsets
  follow [↓known index,↓known gx,↓known (some_try x),↓known ep,↓known gy,↓known (some_try y),↓known eq]

/-- **The size of a symbol is in its row.** -/
theorem symbol_place {h : bald_input_cache_types.patch_header.PatchBlobHeader} {t : Tables} {v : PatchBlobView} (view : View h t v) (room : t.stop ≤ Std.Usize.max)
    (s : bald_input_types.SymbolId) (inside : (s : Std.U32).val < t.symbols.length) :
    ∃ o, PatchBlobView.symbol_size_field_offset v s = ok (some o) ∧ o.val = t.symbolsAt + 4 * (s : Std.U32).val := by
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := RecordRepairs.order t
  have iv : (UScalar.cast .Usize (s : Std.U32) : Std.Usize).val = (s : Std.U32).val := Std.U32.cast_Usize_val_eq _
  have index : bald_input_types.SymbolId.index s = ok (UScalar.cast .Usize (s : Std.U32)) := rfl
  obtain ⟨c,c1,c2,cv⟩ := Straight.timesSize (UScalar.cast .Usize (s : Std.U32)) 4#usize (by rw [iv]; change _ * 4 ≤ _; omega)
  have cv : c.val = 4 * (s : Std.U32).val := by rw [cv,iv]; exact Nat.mul_comm _ _
  have a0 := view.symbols.2
  obtain ⟨d,d1,d2,dv⟩ := Straight.plusSize v.sym_size_off c (by rw [cv,a0]; omega)
  have c2 : lift (Std.Usize.wrapping_mul (UScalar.cast .Usize (s : Std.U32)) 4#usize) = ok c := congrArg ok c2
  have d3 := d2
  have d2 : lift (Std.Usize.wrapping_add v.sym_size_off c) = ok d := congrArg ok d2
  refine ⟨d,?_,by rw [dv,cv,a0]⟩
  have lt : decide ((UScalar.cast .Usize (s : Std.U32) : Std.Usize) < alloc.vec.Vec.len v.sym_sizes) = true := by
    rw [decide_eq_true_eq]
    change (UScalar.cast .Usize (s : Std.U32) : Std.Usize).val < (alloc.vec.Vec.len v.sym_sizes).val
    rw [iv,alloc.vec.Vec.len_val,alloc.vec.Vec.length,view.symbols.1]; exact inside
  unfold PatchBlobView.symbol_size_field_offset
  rw [index]
  simp only [bind_ok,bind_tc_ok,lt]
  have call : PatchBlobView.symbol_size_field_offset.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once (v,s) () = ok d := by
    unfold PatchBlobView.symbol_size_field_offset.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
    follow [↓known index,↓known c1,↓known c2,d1,d2,d3]
  simp only [core.bool.Bool.then,call,bind_ok,bind_tc_ok,↓reduceIte]

variable {σ : Type} [Foreign σ] [Calls σ]
open PatchHead PatchPlan PatchSaved PatchBack PatchSnapshots PatchSections PatchCounts FieldRepairs RecordRepairs bald_input_cache_fingerprint.bald_input_cache_types.patch_header

/-- **The relocation records of a section are where the tables say.** -/
theorem record_place {h : PatchBlobHeader} {t : Tables} {v : PatchBlobView} (view : View h t v) (s : bald_input_types.SectionId) {place len : Std.U32}
    (row : (t.offsets.zip t.lengths)[(s : Std.U32).val]? = some (place,len)) (inside : place.val + len.val ≤ v.blob.val.length) :
    ∃ span, PatchBlobView.relocation_snapshot v s = ok (some span) ∧ span.offset.val = place.val ∧ span.bytes.val = part v.blob.val place.val len.val := by
  have wide (x : Std.U32) : (UScalar.cast .Usize x : Std.Usize).val = x.val := Std.U32.cast_Usize_val_eq _
  have index : bald_input_types.SectionId.index s = ok (UScalar.cast .Usize (s : Std.U32)) := rfl
  obtain ⟨r,cut,rv⟩ := slice_ok v.blob (UScalar.cast .Usize place) (UScalar.cast .Usize len) (by rw [wide,wide]; exact inside)
  have got : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice (Std.U32 × Std.U32)) (alloc.vec.Vec.deref v.rela_snap) (UScalar.cast .Usize (s : Std.U32)) = ok (some (place,len)) := by
    rw [← view.records] at row
    simp only [core.slice.Slice.get,core.slice.index.Usize.get,alloc.vec.Vec.deref,wide]
    simpa using row
  refine ⟨⟨UScalar.cast .Usize place,r⟩,?_,wide _,by rw [rv,wide,wide]⟩
  unfold PatchBlobView.relocation_snapshot
  follow [↓known index,↓known got,↓known (some_try (place,len)),↓known cut,↓known (some_try r)]

/-- **After the writes of a patch, the reader gives the new tables**, behind the old header. The window proofs stay. -/
theorem patched_record {i : Input σ} {p : PatchBlobPlan (σ := σ)} (made : PatchBlobPlan.new i = ok (some p)) (native : i.fingerprint.arch ≠ .Riscv64)
    (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) {d e : Slice Std.U8} (holds : Holds i p.header d.val) {n : Tables} {r ws : List Write}
    (alike : Alike (tablesOf i) n) (behind : Behind (tablesOf i) r) (records : ∀ w ∈ r, w.1 + w.2.length ≤ proofsAt i) (fields : ∀ w ∈ ws, Field (tablesOf i) n r w)
    (renewed : Renewed (tablesOf i) n ws) (after : e.val = written d.val ws) :
    ∃ v, decode_patch_blob (σ := σ) e = ok (some v) ∧ View p.header n v ∧ v.blob.val = e.val.take (proofsAt i) ∧
      (if i.fingerprint.window_proofs.val = [] then v.window_proofs.entries.val = [] else
        ∃ z, bald_input_window_proof.WindowProofs.split (σ := σ) (alloc.vec.Vec.deref i.fingerprint.window_proofs) p.header.section_count = ok (some (z,v.window_proofs)) ∧ z.val = []) := by
  obtain ⟨s,plan⟩ := planned made
  have head := plan.heads
  have other : p.header.arch ≠ .Riscv64 := fun e => by
    have := head.arch; rw [e] at this
    exact native (ok_injective this).symm
  have small := (agree plan other).small; have total := (agree plan other).length
  have order_ := tables_end i
  have stop_ := finish_le (recordsKept i) (recordsAt i)
  have pr : (tablesOf i).stop ≤ proofsAt i := Nat.le_trans order_.2 stop_
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10⟩ := order (tablesOf i)
  have ends : ∀ w ∈ ws, w.1 + w.2.length ≤ proofsAt i := by
    intro w m
    rcases (fields w m).place alike behind with ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨k,y,hy,lk,rfl⟩ | ⟨hb,lb⟩
    case inr.inr.inr.inr => exact records w hb
    all_goals (simp only [le32_length,le64_length]; omega)
  have l_ := holds.length
  have room : ∀ w ∈ ws, w.1 + w.2.length ≤ d.val.length := fun w m => by have := ends w m; omega
  obtain ⟨stored,first⟩ := tables_renewed alike behind holds.tables fields room renewed
  have sound := agree alike behind fields room
  rw [← after] at stored first
  have len : e.val.length = d.val.length := by rw [after]; exact (written_sound sound).2.1
  obtain ⟨m,ml,ms,here⟩ := holds.head
  have hd : d.val.take 112 = m := by have := here.1; rwa [ml,part,Stub.field,List.drop_zero] at this
  have he : e.val.take 112 = m := first.trans hd
  have long : 112 ≤ e.val.length := by have := here.2; omega
  have start : At e.val 0 m := ⟨by rw [ml,part,Stub.field,List.drop_zero]; exact he,by omega⟩
  have proofs_ : At e.val (proofsAt i) i.fingerprint.window_proofs.val := by
    rw [after]; exact kept sound holds.proofs fun w m => .inl (ends w m)
  obtain ⟨b,w,split_,bv,proofs⟩ := taken_apart head ⟨m,ml,ms,start⟩ proofs_ (by rw [len,l_]) plan.proofs
  have bl : b.val.length = proofsAt i := by rw [bv,List.length_take]; omega
  have same : n.stop = (tablesOf i).stop := by
    simp only [Tables.stop,Tables.jobsAt,Tables.framesAt,Tables.dynamicAt,Tables.slotsAt,Tables.symbolsAt,Tables.lengthsAt,Tables.offsetsAt,Tables.windowsAt,Tables.hashesAt,Tables.sizesAt,
      alike.flags,alike.sizes,alike.hashes,alike.windows,alike.offsets,alike.lengths,alike.symbols,alike.slots,alike.dynamic,alike.frames,alike.jobs]
  obtain ⟨n0,n1,n2,n3,n4,n5,n6,n7,n8,n9,n10⟩ := order n
  have cut : ∀ {k : Nat} {x : Bytes}, At e.val k x → k + x.length ≤ n.stop → At b.val k x := fun h room => by rw [bv]; exact at_take h (by omega)
  have stored : Stored n b.val := by
    refine ⟨cut stored.flags ?_,cut stored.sizes ?_,cut stored.hashes ?_,cut stored.windows ?_,cut stored.offsets ?_,cut stored.lengths ?_,cut stored.symbols ?_,cut stored.slots ?_,
      cut stored.dynamic ?_,cut stored.frames ?_,cut stored.jobs ?_⟩
    all_goals try simp only [CacheGc.words4_length,CacheGc.words8_length,pairs_length,triples_length]
    all_goals omega
  have f := fits head inside
  have fits_ : Fits p.header n := ⟨by rw [alike.flags]; exact f.sections,by rw [alike.flags]; exact f.known,by rw [alike.flags,alike.sizes]; exact f.sizes,
    by rw [alike.flags,alike.hashes]; exact f.hashes,by rw [alike.flags,alike.windows]; exact f.windows,by rw [alike.offsets]; exact f.offsets,by rw [alike.lengths]; exact f.lengths,
    by rw [alike.symbols]; exact f.symbols,by rw [alike.slots]; exact f.slots,by rw [alike.dynamic]; exact f.dynamic,by rw [alike.frames]; exact f.frames,by rw [alike.jobs]; exact f.jobs,
    by rw [alike.jobs]; exact f.inside⟩
  have at_ : ∀ x ∈ n.offsets.zip n.lengths, x.1.val + x.2.val ≤ b.val.length := fun x mem => by
    rw [alike.offsets,alike.lengths] at mem
    rw [bl]; exact records_inside (recordsKept i) (recordsAt i) (by change proofsAt i ≤ _; omega) x mem
  obtain ⟨v,decode,view,wv,blob⟩ := read_exact long (he ▸ ms) other head.small.1 split_ fits_ stored at_
  exact ⟨v,decode,view,by rw [blob,bv],by rw [wv]; exact proofs⟩

#print axioms hash_places
#print axioms symbol_place
#print axioms record_place
#print axioms patched_record
end RecordPlaces
