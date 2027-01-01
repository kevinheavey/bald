import ImageWriter
import NotesWrite
import CacheGc
import MergeScanBlob

/-! **What `Image::write` leaves is the image of what a link kept**: its header, keys, notes, and one entry with its tables for each input. The next link reads
exactly this from it (`written_opens`). -/
open Aeneas Aeneas.Std Result
open ParseRun (same)
namespace ImageWritten
open CacheImage CacheClaims CacheFields CacheWrites CacheBytes CacheEncode CacheChecks CacheHead CacheWritten ImagePlace ImageEntries ImageTables ImageFilled ImageWriter
  bald_input_cache_writer bald_input_cache_writer.bald_input_cache_image bald_input_cache_writer.bald_input_cache_format
open core.iter.traits.iterator (IteratorSliceIter)
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- **What is assumed about the standard library**: a string has a text, and `map` gives the bytes of each word. -/
structure Library (σ : Type) [Foreign σ] [Calls σ] (text : String → Bytes) : Prop where
  text : ∀ s, ∃ t, alloc.string.String.as_str (σ := σ) s = ok t ∧ t.val = text s
  item : ∀ s t, alloc.string.String.as_str (σ := σ) s = ok t →
    P.Insts.CoreOpsFunctionFnMutTupleShared0StringShared0Str.call_mut (σ := σ) (alloc.string.String.as_str (σ := σ)) s = ok (t,alloc.string.String.as_str (σ := σ))
  words : ∀ {N : Std.Usize} (a : Array Std.U64 N), ∃ b, core.array.Array.map (σ := σ) (P.Insts.CoreOpsFunctionFnMutTupleU64ArrayU88 (σ := σ)) a
    (fun i => ok (core.num.U64.to_le_bytes i)) = ok b ∧ b.val = a.val.map core.num.U64.to_le_bytes

/-- The note that is kept of a file. One that may have changed while it was read has no stamp, and is read again. -/
def noteFor (text : String → Bytes) (n : bald_input_note.Note (σ := σ) × Std.U64) : NotesImage.Note :=
  ⟨text n.1.path,if n.1.racy then 0 else n.1.time.stamp.val,n.1.size.val,n.1.time.mtime_ns.val,n.2.val⟩

/-- The notes of a link. -/
def notesFor (text : String → Bytes) (self : bald_input_cache_writer.Image (σ := σ)) : NotesImage.Notes :=
  ⟨(self.notes.val.zip self.hashes.val).map (noteFor text),self.misses.val.map text,self.direct_inputs.val.map (·.val)⟩

/-! ### The iterators -/

omit [Foreign σ] [Calls σ] in
theorem yields {I T U X : Type} {it : core.iter.traits.iterator.Iterator I U} {see : U → X → Prop} {i : I} {l : List T} {f : T → U} {g : T → X}
    (h : it.Yields i (l.map f)) (fits : ∀ x ∈ l, see (f x) (g x)) : NotesWrite.Yields it see i (l.map g) := by
  induction l generalizing i with
  | nil => cases h with | nil stop => exact ⟨_,stop⟩
  | cons x l ih =>
    cases h with
    | cons step rest => exact ⟨_,_,step,fits x (by simp),ih rest fun y m => fits y (by simp [m])⟩

omit [Foreign σ] [Calls σ] in
theorem zipped {A B : Type} (a : Slice A) (b : Slice B) : ∀ (l : List (A × B)) (n : Nat), (a.val.zip b.val).drop n = l →
    (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair (IteratorSliceIter A) (IteratorSliceIter B)).Yields ⟨⟨a,n⟩,⟨b,n⟩⟩ l := by
  intro l
  induction l with
  | nil =>
    intro n rest
    have last : a.val.length ≤ n ∨ b.val.length ≤ n := by
      have := List.drop_eq_nil_iff.mp rest
      simp only [List.length_zip] at this; omega
    by_cases la : n < a.val.length
    · have lb : ¬ n < b.val.length := by omega
      exact .nil (t := ⟨⟨a,n+1⟩,⟨b,n⟩⟩) (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,la,lb])
    · exact .nil (t := ⟨⟨a,n⟩,⟨b,n⟩⟩) (by simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,la])
  | cons x l ih =>
    intro n rest
    have here : (a.val.zip b.val)[n]? = some x := by rw [← List.head?_drop,rest]; rfl
    have tail : (a.val.zip b.val).drop (n+1) = l := by rw [← List.drop_drop,rest]; rfl
    obtain ⟨ha,hb⟩ := List.getElem?_zip_eq_some.mp here
    obtain ⟨la,ea⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨lb,eb⟩ := List.getElem?_eq_some_iff.mp hb
    refine .cons (t := ⟨⟨a,n+1⟩,⟨b,n+1⟩⟩) ?_ (ih _ tail)
    simp [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,core.slice.iter.IteratorSliceIter.next,la,lb]
    exact Prod.ext ea eb

/-! ### The front -/

omit [Foreign σ] [Calls σ] in
theorem files_end {d : Bytes} : ∀ {l : List NotesImage.Note} {a b : Nat}, NotesImage.Files d a l b → NotesWrite.filesEnd a l = b
  | [], _, _, h => h
  | _ :: ns, _, _, h => by unfold NotesWrite.filesEnd; exact files_end (l := ns) h.2
omit [Foreign σ] [Calls σ] in
theorem paths_end {d : Bytes} : ∀ {l : List Bytes} {a b : Nat}, NotesImage.Paths d a l b → NotesWrite.pathsEnd a l = b
  | [], _, _, h => h
  | _ :: ps, _, _, h => by unfold NotesWrite.pathsEnd; exact paths_end (l := ps) h.2

/-- **The header, the keys and the notes are in place** once `front` has run, and nothing else changed. -/
theorem front_run {hash : Checksum} (is : Checks σ hash) {text : String → Bytes} (lib : Library σ text) {exe : Std.U64} (id : bald_running_build_id.exe_identity (σ := σ) = ok exe)
    (known : exe.val ≠ 0) {symbol : Std.Usize} (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol) (small : symbol.val ≤ Std.U32.max)
    {self : bald_input_cache_writer.Image (σ := σ)} {d e : Slice Std.U8} (behind : 8456 ≤ self.header.notes_offset.val)
    (within : self.header.notes_offset.val + self.header.notes_len.val ≤ d.val.length) (top : d.val.length + 8 ≤ Std.Usize.max)
    (len : self.header.notes_len.val = NotesWrite.total (notesFor text self)) (fit : NotesWrite.Small (notesFor text self))
    (run : Image.front self d = ok (.Ok (),e)) : ∃ n, NotesImage.NotesHold n (notesFor text self) ∧
      Front hash exe.val symbol.val (headOf self.header) (self.keys.val.flatMap le64) n e.val ∧
      ∀ a k, 8456 ≤ a → a + k ≤ self.header.notes_offset.val → part e.val a k = part d.val a k := by
  obtain ⟨d1,head,-,-,-,-,l1,-,behind_⟩ := CacheHeadEncode.header_written is id size small self.header self.keys d d.len (by omega)
  obtain ⟨t,back,cut,tl,set⟩ := range_cut d1 self.header.notes_offset self.header.notes_len (by omega)
  -- The three lists that the writer of the notes goes through.
  have files : NotesWrite.Yields (core.iter.traits.iterator.IteratorMap (core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair
      (IteratorSliceIter (bald_input_note.Note (σ := σ))) (IteratorSliceIter Std.U64)) (Image.front.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4NoteShared6U64CacheNoteRecord (σ := σ)))
      (fun r n => NotesWrite.noteOf r = n) ⟨⟨⟨self.notes,0⟩,⟨self.hashes,0⟩⟩,()⟩ (notesFor text self).files := by
    choose str strRun strVal using lib.text
    refine yields (l := self.notes.val.zip self.hashes.val) (f := fun n => ⟨str n.1.path,n.1.size,if n.1.racy then { n.1.time with stamp := 0#u32 } else n.1.time,n.2⟩)
      (.map _ () _ (zipped _ _ _ 0 (by simp)) ?_) fun n _ => ?_
    · rintro ⟨n,h⟩ _
      show Image.front.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4NoteShared6U64CacheNoteRecord.call_mut (σ := σ) () (n,h) = _
      unfold Image.front.closure.Insts.CoreOpsFunctionFnMutTuplePairShared4NoteShared6U64CacheNoteRecord.call_mut
      cases r : n.racy <;> simp [strRun,r]
    · simp only [NotesWrite.noteOf,noteFor,strVal]
      split <;> rfl
  have misses : NotesWrite.Yields (core.iter.traits.iterator.IteratorMap (IteratorSliceIter String) (P.Insts.CoreOpsFunctionFnMutTupleShared0StringShared0Str (σ := σ)))
      (NotesWrite.Shows (core.convert.AsRefShared core.convert.AsRefStr)) ⟨⟨self.misses,0⟩,alloc.string.String.as_str (σ := σ)⟩ (notesFor text self).misses := by
    choose str strRun strVal using lib.text
    refine yields (l := self.misses.val) (f := str) (.map _ _ _ (by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice self.misses 0) fun s _ => lib.item s _ (strRun s))
      fun s _ => ⟨str s,rfl,strVal s⟩
  have inputs : NotesWrite.Yields (core.iter.traits.iterator.IteratorCopied (IteratorSliceIter Std.Str) (Shared0T.Insts.CoreMarkerCopy Std.Str))
      (NotesWrite.Shows (core.convert.AsRefShared core.convert.AsRefStr)) ⟨⟨self.direct_inputs,0⟩⟩ (notesFor text self).inputs :=
    yields (l := self.direct_inputs.val) (f := fun s : Std.Str => s) (by rw [List.map_id']; exact .copied (by simpa using core.iter.traits.iterator.Iterator.Yields.ofSlice self.direct_inputs 0) _) fun s _ => ⟨s,rfl,rfl⟩
  obtain ⟨n,wrote,holds,-⟩ := NotesWrite.notes_written files misses inputs fit (d := t) (by rw [tl,len]) (by omega)
  have nl : n.val.length = self.header.notes_len.val := by
    obtain ⟨b,c,h1,h2,h3⟩ := holds.rows
    rw [← paths_end h3,← paths_end h2,← files_end h1,len]; rfl
  have ev := set n nl
  obtain ⟨d1',head',after⟩ := CacheFront.front_written (d' := back (some n)) is id known size small self.header self.keys (d := d) (by omega) behind within
  cases same (head'.symm.trans head)
  obtain ⟨f,sealed_,front,rest⟩ := after (by rw [ev,put_length]) fun a k le => by rw [ev]; exact part_other _ _ _ _ _ (by omega) (by omega)
  have here : notesOf (back (some n)).val (headOf self.header) = n.val := by
    rw [ev]; have := part_self d1.val self.header.notes_offset.val n.val (by omega)
    rw [nl] at this; exact this
  have : Image.front self d = ok (.Ok (),f) := by
    unfold Image.front CacheHeader.encode_into
    follow [head,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default,
      core.iter.traits.iterator.Iterator.map.default,core.iter.traits.iterator.Iterator.copied.default,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,cut,
      core.option.Option.ok_or_mut,core.result.Result.Insts.CoreOpsTry.branch_mut,wrote,core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,sealed_]
  cases same (this.symm.trans run)
  exact ⟨n.val,holds,by rw [← here]; exact front,fun a k lo hi => (rest a k lo).trans (by
    rw [ev]; exact (part_other _ _ _ _ _ (by omega) (by omega)).trans (behind_ a k lo))⟩

/-! ### The whole file -/

theorem keys_check {hash : Checksum} (is : Checks σ hash) {text} (lib : Library σ text) {N : Std.Usize} (a : Array Std.U64 N) (small : 8 * N.val ≤ Std.Usize.max) :
    bald_input_cache_check.key_check (σ := σ) a = ok ⟨hash (a.val.flatMap le64)⟩ := by
  obtain ⟨b,made,bv⟩ := lib.words a
  have flat_ : MergeScanBlob.flat (Array.to_slice b) = a.val.flatMap le64 := by
    unfold MergeScanBlob.flat
    rw [Array.val_to_slice,bv,List.flatMap_map]; rfl
  have fits : ((Array.to_slice b).val.flatMap (·.val)).length ≤ Std.Usize.max := by
    change (MergeScanBlob.flat (Array.to_slice b)).length ≤ _
    rw [MergeScanBlob.flat_length,Array.val_to_slice,b.property]; exact small
  have joined : core.slice.SliceArray.as_flattened (Array.to_slice b) = ok (.from _ fits) := by
    unfold core.slice.SliceArray.as_flattened
    exact dite_eq_left fits
  unfold bald_input_cache_check.key_check
  simp only [made,lift,bind_ok,joined]
  rw [is,Slice.from_val,← flat_]; rfl

omit [Foreign σ] [Calls σ] in
/-- `patch_check` reads the checksum of an entry's patch. -/
theorem patch_checked (d : Slice Std.U8) (i : Std.Usize) (room : entryAt i.val + 152 ≤ d.val.length) :
    ∃ c, patch_check d i = ok c ∧ c.val = num (slot d.val i.val) 84 4 := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,at_,spec⟩ := CacheRows.entry_place i
  have at_ : CacheHeader.data_offset i = ok o := at_
  rw [ite_eq_left (by omega)] at spec
  obtain ⟨a,rfl,av⟩ := spec
  obtain ⟨m,sum,mv⟩ := add_ok a 24#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at mv
  obtain ⟨b,less,less',bv⟩ := Straight.minusSize m 24#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at bv
  obtain ⟨c,plus,plus',cv⟩ := Straight.plusSize b 84#usize (by simp; omega)
  simp only [UScalar.ofNatCore_val_eq] at cv
  have read := read32 d c (by omega)
  refine ⟨w32 d c.val,?_,?_⟩
  · unfold patch_check CacheEntryRecord.mtime_field_offset
    simp only [at_,bind_ok,core.option.Option.and_then,P.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,CacheEntryRecord.mtime_field_offset,
      patch_check.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionU32.call_once,CacheEntryRecord.patch_check_field_offset,global_simps,sum,lift,less,less',plus,plus',read,
      core.option.Option.unwrap_or_default]
  · rw [w32_val,num,num,slot,part_part _ _ _ _ _ (by decide),show c.val = entryAt i.val + 84 by omega]

/-- The checksums that `write` returns are those in the entries. -/
theorem checks_read {n : Std.Usize} {d : Slice Std.U8} (room : ∀ i, i < n.val → entryAt i + 152 ≤ d.val.length) {m} {v : alloc.vec.Vec Std.U32}
    (made : core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      Image.write.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 ⟨0#usize,n⟩ d = ok m)
    (run : core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
      Image.write.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32) (core.iter.traits.collect.FromIteratorVec Std.U32) m = ok v) :
    v.val.map (·.val) = (List.range n.val).map fun i => num (slot d.val i) 84 4 := by
  cases same made
  obtain ⟨l,items,order⟩ := core.iter.traits.iterator.Iterator.Yields.range 0#usize n
  have order : l.map (·.val) = List.range n.val := by rw [List.range_eq_range']; simpa using order
  have small : ∀ i ∈ l, i.val < n.val := fun i mem => by
    have : i.val ∈ l.map (·.val) := List.mem_map_of_mem mem
    rw [order] at this; exact List.mem_range.mp this
  have found : ∀ i : Std.Usize, ∃ c, i.val < n.val → patch_check d i = ok c ∧ c.val = num (slot d.val i.val) 84 4 := fun i => by
    by_cases lt : i.val < n.val
    · obtain ⟨c,h⟩ := patch_checked d i (room _ lt); exact ⟨c,fun _ => h⟩
    · exact ⟨0#u32,fun h => absurd h lt⟩
  choose f is using found
  have mapped := items.map Image.write.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32 d f fun i mem => by
    show Image.write.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut d i = _
    unfold Image.write.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU32.call_mut
    simp only [(is i (small i mem)).1,bind_ok]
  have count : l.length = n.val := by simpa using congrArg List.length order
  obtain ⟨w,run',wv⟩ := mapped.collect (by have := n.hmax; rw [List.length_map,count]; scalar_tac)
  cases same (run'.symm.trans run)
  rw [wv,← order,List.map_map,List.map_map]
  exact List.map_congr_left fun i mem => (is i (small i mem)).2

omit [Foreign σ] [Calls σ] in
/-- What `map_err` and `?` pass on. -/
theorem kept {T E F O : Type} {fn : core.ops.function.FnOnce O E F} {o : core.result.Result T E} {f : O} {r : core.result.Result T F}
    (run : core.result.Result.map_err fn o f = ok r) {v : T} (is : r = .Ok v) : o = .Ok v := by
  subst is
  cases o with
  | Err e => obtain ⟨_,_,run⟩ := ParseRun.bind_ok.mp run; cases same run
  | Ok w => cases same run; rfl

/-! ### The GC table -/

/-- The bytes that are kept of a record's GC table: none if it has none. -/
def reachOf (r : Record σ) : Bytes := match r.gcpre with | none => [] | some p => CacheGc.layout p

/-- How `try_persist` plans the GC table of a record. -/
def GcPlanned (r : Record σ) (row : Row EntryPlan) : Prop := match r.gcpre with
  | none => row.plan.gc = none ∧ row.gc_len.val = 0
  | some p => ∃ plan, bald_cache_gc_codec.GcPreParts.encode_plan p = ok (some plan) ∧ row.plan.gc = some plan ∧ row.gc_len = plan.encoded_len

/-- **The writer of the GC table fills its room** with what `gc_read` reads back. This gives `reach` in `Given`. -/
theorem reach_given (casts : CacheGc.Casts σ) {self : bald_input_cache_writer.Image (σ := σ)} {i : Nat} {r : Record σ} {row : Row EntryPlan}
    (hw : self.rows.val[i]? = some row) (planned : GcPlanned r row) (whole : ∀ p, r.gcpre = some p → CacheGc.Whole p ∧ (CacheGc.layout p).length ≤ Std.Usize.max) :
    Gives (writers self).gI ((writers self).gc i) row.gc_len.val (reachOf r) ∧ (reachOf r).length = row.gc_len.val := by
  have run : ∀ t, (writers self).gI.call_once ((writers self).gc i) t = PartsImage.fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure.call_once row t := fun t => by
    simp only [writers,lifted,hw]
  unfold GcPlanned at planned
  unfold reachOf Gives
  cases has : r.gcpre with
  | none =>
    rw [has] at planned
    refine ⟨fun t len _ => ⟨t,?_,?_⟩,planned.2.symm⟩
    · rw [run,PartsImage.fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure.call_once,planned.1]
    · exact List.eq_nil_of_length_eq_zero (len.trans planned.2)
  | some p =>
    rw [has] at planned
    obtain ⟨plan,made,kept_,size⟩ := planned
    obtain ⟨w,top⟩ := whole p has
    obtain ⟨plan',made',len,writes⟩ := CacheGc.gc_written casts w top
    cases same (made.symm.trans made')
    refine ⟨fun t tl _ => ?_,by rw [size]; exact len.symm⟩
    obtain ⟨u,wrote,uv⟩ := writes t (by rw [tl,size]; exact len)
    refine ⟨u,?_,uv⟩
    rw [run,PartsImage.fill.closure.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure.call_once,kept_]
    exact wrote

/-! ### The merged fragments -/

/-- The bytes that are kept of a record's merged sections: their number, the width of the offset tables and the sections, with zeros as padding. -/
def mergedOf (r : Record σ) : Bytes := match r.mergescan.val with
  | [] => []
  | s :: ss => MergeScanBlob.paint (MergeScanBlob.put (List.replicate (MergeScanBlob.ends 8 (s :: ss)) 0#u8) 0
      (MergeScanBlob.word (s :: ss).length ++ MergeScanBlob.word (MergeScanBlob.tag s.offsets.val.length (s :: ss)))) (MergeScanBlob.places 8 (s :: ss))

/-- How `try_persist` plans the merged fragments of a record. -/
def MergedPlanned (r : Record σ) (row : Row EntryPlan) : Prop :=
  bald_input_cache_merge_scan.MergeScanEncodePlan.new (alloc.vec.Vec.deref r.mergescan) = ok (some row.plan.mergescan) ∧ row.mergescan_len = row.plan.mergescan.encoded_len

/-- **The writer of the merged fragments fills its room.** This gives `merged` in `Given`. -/
theorem merged_given {self : bald_input_cache_writer.Image (σ := σ)} {i : Nat} {r : Record σ} {row : Row EntryPlan}
    (hw : self.rows.val[i]? = some row) (planned : MergedPlanned r row) (real : ∀ s ∈ r.mergescan.val, MergeScanBlob.Real s) :
    Gives (writers self).mI ((writers self).merged i) row.mergescan_len.val (mergedOf r) ∧ (mergedOf r).length = row.mergescan_len.val := by
  have run : ∀ t, (writers self).mI.call_once ((writers self).merged i) t = bald_input_cache_merge_scan.MergeScanEncodePlan.encode_into row.plan.mergescan t := fun t => by
    simp only [writers,lifted,hw,PartsImage.fill.closure_1.Insts.CoreOpsFunctionFnOnceTupleMut7SliceU8ResultTupleFailure.call_once]
  have dv : (alloc.vec.Vec.deref r.mergescan).val = r.mergescan.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨made,size⟩ := planned
  obtain ⟨o,made',is⟩ := MergeScanBlob.new_exact (alloc.vec.Vec.deref r.mergescan) (by rw [dv]; exact real)
  cases same (made.symm.trans made')
  unfold Gives mergedOf
  rw [dv] at is
  cases all : r.mergescan.val with
  | nil =>
    rw [all] at is
    have is := Option.some.inj is
    have zero : row.mergescan_len.val = 0 := by rw [size,is]; rfl
    refine ⟨fun t len _ => ⟨t,?_,List.eq_nil_of_length_eq_zero (len.trans zero)⟩,zero.symm⟩
    have none_ : (alloc.vec.Vec.deref r.mergescan).length = 0 := by rw [Slice.length,dv,all]; rfl
    have tl : t.len = 0#usize := UScalar.eq_of_val_eq (by simpa using len.trans zero)
    rw [run,is]
    unfold bald_input_cache_merge_scan.MergeScanEncodePlan.encode_into core.slice.Slice.is_empty
    simp [tl,none_]
  | cons s ss =>
    rw [all] at is
    dsimp only at is
    split at is
    swap; · cases is
    rename_i good
    obtain ⟨n,w,e,is,nv,wv,ev⟩ := is
    have is := Option.some.inj is
    have length_ : row.mergescan_len.val = MergeScanBlob.ends 8 (s :: ss) := by rw [size,is]; exact ev
    have gives : ∀ t : Slice Std.U8, t.val.length = row.mergescan_len.val → (∀ y ∈ t.val, y = 0#u8) → ∃ u, (writers self).mI.call_once ((writers self).merged i) t = ok (.Ok (),u) ∧
        u.val = MergeScanBlob.paint (MergeScanBlob.put (List.replicate (MergeScanBlob.ends 8 (s :: ss)) 0#u8) 0
          (MergeScanBlob.word (s :: ss).length ++ MergeScanBlob.word (MergeScanBlob.tag s.offsets.val.length (s :: ss)))) (MergeScanBlob.places 8 (s :: ss)) := fun t len zeros => by
      have tv : t.val = List.replicate (MergeScanBlob.ends 8 (s :: ss)) 0#u8 := by rw [← length_,← len]; exact List.eq_replicate_of_mem zeros
      obtain ⟨u,wrote,uv⟩ := MergeScanBlob.encode_exact (alloc.vec.Vec.deref r.mergescan) n w e t (by rw [dv,all]; simp) (by rw [dv]; exact real)
        (by rw [dv,all,wv]; exact good.2.2.1) (by rw [wv]; exact good.2.1) (by rw [dv,all]; exact ev) (by rw [len,length_,ev])
      refine ⟨u,by rw [run,is]; exact wrote,?_⟩
      rw [uv,dv,all,nv,wv,tv]
    refine ⟨gives,?_⟩
    have ge := MergeScanBlob.ends_ge (s :: ss) 8
    have head_ : (MergeScanBlob.put (List.replicate (MergeScanBlob.ends 8 (s :: ss)) 0#u8) 0
        (MergeScanBlob.word (s :: ss).length ++ MergeScanBlob.word (MergeScanBlob.tag s.offsets.val.length (s :: ss)))).length = MergeScanBlob.ends 8 (s :: ss) := by
      rw [MergeScanBlob.put_length _ _ _ (by rw [List.length_append,MergeScanBlob.word_length,MergeScanBlob.word_length,List.length_replicate]; omega),List.length_replicate]
    rw [(MergeScanBlob.read_back (s :: ss) 8 _ (by rw [head_])).1,head_,length_]

/-! ### The patch -/

/-- **The writer of the patch gives back a buffer of the same length,** as any function with a `&mut [u8]` does. -/
def KeepsLength (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ blob r geometry (t u : Slice Std.U8),
  bald_input_cache_prepare.Prepared.encode_into (σ := σ) blob r geometry t = ok (.Ok (),u) → u.val.length = t.val.length

/-- The tables of each input, except for the patch. -/
structure Kept (symbol : Nat) (w : Writers (Option (Row EntryPlan)) (Option (Row EntryPlan)) (Option (PartsImage.fill.closure_2 (σ := σ)))) (records : List (Record σ)) (rows : List (Row EntryPlan))
    (bodies : List Bodies) : Prop where
  recorded : records.length = rows.length
  tabled : bodies.length = rows.length
  each : ∀ (i : Nat) r row b, records[i]? = some r → rows[i]? = some row → bodies[i]? = some b →
    Narrow r row ∧ Sized5 symbol r row b ∧ Casts r b ∧ Gives w.gI (w.gc i) row.gc_len.val b.reach ∧ Gives w.mI (w.merged i) row.mergescan_len.val b.merged

/-- What the writer of the patch makes of zeros. -/
structure Patched (w : Writers (Option (Row EntryPlan)) (Option (Row EntryPlan)) (Option (PartsImage.fill.closure_2 (σ := σ)))) (rows : List (Row EntryPlan)) (bodies bodies' : List Bodies) : Prop where
  length : bodies'.length = bodies.length
  each : ∀ (i : Nat) row b b', rows[i]? = some row → bodies[i]? = some b → bodies'[i]? = some b' →
    b' = { b with patch := b'.patch } ∧ Gives w.pI (w.patch i) row.patch_len.val b'.patch ∧ b'.patch.length = row.patch_len.val

/-- If every input was filled, there is such a patch for each. -/
theorem patches_exist (same_length : KeepsLength σ) {self : bald_input_cache_writer.Image (σ := σ)} {symbol p q : Nat} {rows : List (Row EntryPlan)} {bodies : List Bodies} {d e : Bytes}
    (kept : Kept symbol (writers self) self.records.val rows bodies) (chain : Chain (Laid symbol) p self.records.val rows q) (whole : p % 8 = 0) (room : q ≤ d.length)
    (blank : ∀ i y, p ≤ i → i < q → d[i]? = some y → y = 0#u8) (copied : Copied (writers self) self.records.val rows d e) : ∃ bodies', Patched (writers self) rows bodies bodies' := by
  obtain ⟨_,_,known⟩ := tables_known chain whole
  have one : ∀ (i : Nat), ∃ x : Bytes, ∀ row, rows[i]? = some row → Gives (writers self).pI ((writers self).patch i) row.patch_len.val x ∧ x.length = row.patch_len.val := fun i => by
    cases hw : rows[i]? with
    | none => exact ⟨[],fun _ h => by cases h⟩
    | some row =>
    have lt := (List.getElem?_eq_some_iff.mp hw).1
    obtain ⟨r,hr⟩ : ∃ r, self.records.val[i]? = some r := ⟨_,List.getElem?_eq_getElem (by rw [kept.recorded]; exact lt)⟩
    obtain ⟨b,hb⟩ : ∃ b, bodies[i]? = some b := ⟨_,List.getElem?_eq_getElem (by rw [kept.tabled]; exact lt)⟩
    obtain ⟨_,sized,casts,reach,merged⟩ := kept.each i _ _ _ hr hw hb
    obtain ⟨_,lo,laid,hi⟩ := known i _ _ hr hw
    have ends := laid_le laid
    obtain ⟨t,t',tv,ran,_⟩ := copied.each i _ _ hr hw
    obtain ⟨z,u,call,zeros⟩ := patch_ran _ _ _ t row.meta _ row _ _ _ _ laid sized casts reach merged (by rw [tv,part_length _ _ _ (by omega)]) (fun y mem => by
      rw [tv] at mem
      obtain ⟨j,l,h,at_⟩ := in_part mem
      exact blank j y (by omega) (by omega) at_) ran
    have ul : u.val.length = row.patch_len.val := by
      have : u.val.length = z.val.length := by
        simp only [writers,lifted] at call
        split at call
        swap; · simp at call
        unfold PartsImage.fill.closure_2.Insts.CoreOpsFunctionFnOnceTupleMut11SliceU8ResultTupleFailure.call_once at call
        rename_i f _
        obtain ⟨blob,r',image⟩ := f
        cases blob with
        | none => cases same call; rfl
        | some blob => exact same_length _ _ _ _ _ call
      rw [this,zeros,List.length_replicate]
    refine ⟨u.val,fun row' h => ?_⟩
    cases Option.some.inj h
    refine ⟨fun t2 len clear => ⟨u,?_,rfl⟩,ul⟩
    have : t2 = z := by
      rw [Slice.eq_iff]
      rw [zeros,← len]
      exact List.eq_replicate_of_mem clear
    rw [this]; exact call
  choose x is using one
  refine ⟨bodies.mapIdx fun i b => { b with patch := x i },by simp,fun i row b b' hw hb hb' => ?_⟩
  rw [List.getElem?_mapIdx,hb] at hb'
  cases Option.some.inj hb'
  exact ⟨rfl,is i row hw⟩

/-- Pass a question mark of a run that gave a value. -/
local macro "past " h:ident " with " e:ident : tactic =>
  `(tactic| (replace $h:ident := ParseRun.bind_ok.mp $h:ident
             obtain ⟨_,go,$h:ident⟩ := $h:ident
             obtain ⟨_,$e:ident,shape⟩ | ⟨_,_,shape⟩ := ParseRun.branched.mp go
             all_goals subst shape
             case' inr =>
               obtain ⟨_,out,$h:ident⟩ := ParseRun.bind_ok.mp $h:ident
               cases refused out
               cases same $h:ident))

/-- **`Image::write` leaves the image.** The buffer holds zeros at first. `rows` are the places that `place` gave, the notes are at the end of the file, `bodies` are the tables of each input but its patch, and `bodies'` have what the writer of the patch makes of zeros.
The checksums that it returns are those of the patches. -/
theorem written {F : Type} {hash : Checksum} (is : Checks σ hash) {text : String → Bytes} (lib : Library σ text) (law : FillsParts σ) {exe : Std.U64}
    (id : bald_running_build_id.exe_identity (σ := σ) = ok exe) (known : exe.val ≠ 0) {symbol : Std.Usize} (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol)
    (small : symbol.val ≤ Std.U32.max) (sizes : Measures σ symbol.val) (whole : 8 ∣ symbol.val) {align : Nat} (eight : align ∣ 8) {self : bald_input_cache_writer.Image (σ := σ)}
    {d e : Slice Std.U8} {checks} (within : self.header.notes_offset.val + self.header.notes_len.val ≤ d.val.length) (top : d.val.length + 8 ≤ Std.Usize.max)
    (blank : ∀ y ∈ d.val, y = 0#u8) (len : self.header.notes_len.val = NotesWrite.total (notesFor text self)) (fit : NotesWrite.Small (notesFor text self))
    (count : self.header.entry_count.val = self.records.val.length) (first : self.paths.val = entryAt self.header.entry_count.val)
    (fn : core.ops.function.FnMut F (Record σ) (Option (Encoded EntryPlan))) {f : F} {rows : alloc.vec.Vec (Row EntryPlan)}
    (places : place (σ := σ) fn self.records self.paths f = ok (some (rows,self.header.notes_offset))) (these : self.rows = alloc.vec.Vec.deref rows) {bodies : List Bodies}
    (kept_ : Kept symbol.val (writers self) self.records.val rows.val bodies) (same_length : KeepsLength σ)
    (run : Image.write self d = ok (.Ok checks,e)) :
    ∃ n bodies', NotesImage.NotesHold n (notesFor text self) ∧ Patched (writers self) rows.val bodies bodies' ∧ CacheClaims.Image hash exe.val symbol.val align ⟨headOf self.header,self.keys.val.flatMap le64,n,
      (self.records.val.zip (rows.val.zip bodies')).zipIdx.map fun x => inputFor x.1.1 x.1.2.1 (pathAt self.paths.val self.records.val x.2) x.1.2.2⟩ e.val ∧
      checks.val.map (·.val) = bodies'.map fun b => (hash b.patch).toNat := by
  have dv : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  have chain := ImagePlace.placed sizes fn places
  have um := up_le (pathsEnd self.paths.val self.records.val)
  have pe : self.paths.val ≤ pathsEnd self.paths.val self.records.val := by unfold pathsEnd; omega
  have base : 8456 ≤ self.paths.val := by rw [first]; simp only [entryAt,entriesAt,headerLength,keysLength]; omega
  have behind : 8456 ≤ self.header.notes_offset.val := by have := (tables_known chain (by unfold up; omega)).1; omega
  unfold Image.write at run
  dsimp only at run
  obtain ⟨⟨r1,d1⟩,h1,run⟩ := ParseRun.bind_ok.mp run
  past run with e1
  obtain ⟨⟨o2,d2⟩,h2,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨r2,o2',run⟩ := ParseRun.bind_ok.mp run
  past run with e2
  obtain ⟨⟨r3,d3⟩,h3,run⟩ := ParseRun.bind_ok.mp run
  past run with e3
  obtain ⟨w,ws,run⟩ := ParseRun.bind_ok.mp run
  cases same ws
  obtain ⟨k,ks,run⟩ := ParseRun.bind_ok.mp run
  cases same ((keys_check is lib _ (by scalar_tac)).symm.trans ks)
  obtain ⟨⟨r4,d4⟩,h4,run⟩ := ParseRun.bind_ok.mp run
  past run with e4
  obtain ⟨m,made,run⟩ := ParseRun.bind_ok.mp run
  obtain ⟨v,read,run⟩ := ParseRun.bind_ok.mp run
  cases same run
  subst e1 e3 e4
  cases kept o2' e2
  obtain ⟨n,holds,front,same_⟩ := front_run is lib id known size small behind within top len fit h1
  rw [these] at h2
  have place_ : self.header.notes_offset.val ≤ d1.val.length := by have := front.notes.2.1; change self.header.notes_offset.val + _ ≤ _ at this; omega
  -- The entries do not change the length.
  obtain ⟨_,rl,_⟩ := tables_known chain (by unfold up; omega)
  have n1 : entryAt rows.val.length = self.paths.val := by rw [first,count,rl]
  have ends := (tables_known chain (by unfold up; omega)).1
  obtain ⟨x,run2,_,new⟩ := entries_written self.records (alloc.vec.Vec.deref rows) d1 self.paths (by rw [dv]; exact rl) (fun i r row hr hw => by
    rw [dv] at hw
    have := (List.getElem?_eq_some_iff.mp hw).1
    exact (kept_.each i r row _ hr hw (List.getElem?_eq_getElem (by rw [kept_.tabled]; exact this))).1) (by rw [dv]; omega) (by omega)
  cases same (run2.symm.trans h2)
  have room : self.header.notes_offset.val ≤ d2.val.length := by rw [new.1]; exact place_
  have clear : ∀ i y, pathsEnd self.paths.val self.records.val ≤ i → i < self.header.notes_offset.val → d1.val[i]? = some y → y = 0#u8 := fun i y lo hi at_ => by
    have one := same_ i 1 (by omega) hi
    have get : ∀ x : Bytes, (part x i 1)[0]? = x[i]? := fun x => by simp [part,Stub.field,List.getElem?_take,List.getElem?_drop]
    rw [← get,one,get] at at_
    exact blank y (List.mem_of_getElem? at_)
  have copied := tables_copied law (self := self) (p := up (pathsEnd self.paths.val self.records.val)) (by rw [these,dv]; exact chain) (by unfold up; omega) room h3
  rw [these,dv] at copied
  obtain ⟨bodies',patched⟩ := patches_exist same_length kept_ chain (by unfold up; omega) room (fun i y lo hi at_ => clear i y (by omega) hi (by
    rw [← new.2 i (by rw [dv]; omega)]; exact at_)) copied
  have given : Given symbol.val (writers self) self.records.val rows.val bodies' := by
    refine ⟨kept_.recorded,by rw [patched.length]; exact kept_.tabled,fun i r row b' hr hw hb' => ?_⟩
    obtain ⟨b,hb⟩ : ∃ b, bodies[i]? = some b := ⟨_,List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.mp hb').1; rw [patched.length] at this; exact this)⟩
    obtain ⟨narrow,sized,casts,reach,merged⟩ := kept_.each i r row _ hr hw hb
    obtain ⟨is,gives,pl⟩ := patched.each i row _ b' hw hb hb'
    rw [is]
    exact ⟨narrow,⟨sized.names,sized.signatures,sized.lengths,sized.reach,sized.merged,pl⟩,⟨casts.names,casts.signatures,casts.lengths⟩,reach,merged,gives⟩
  refine ⟨n,bodies',holds,patched,?_⟩
  have filled := store_fills (align := align) eight whole sizes front given fn count first rfl places h2 copied clear
  unfold «seal» at h4
  obtain ⟨l,order,all⟩ := seal_run _ _ d3 e rfl h4
  obtain ⟨x,all',image⟩ := sealed_image is size filled (l := l) (by
    rw [order,List.range_eq_range']
    change List.range' 0 ((Slice.len self.records).val - 0) = List.range' 0 self.header.entry_count.val
    rw [count]; simp)
  cases same (all'.symm.trans all)
  have many : (Slice.len self.records).val = rows.val.length := by rw [← rl]; simp
  refine ⟨image,(checks_read (fun i lt => ?_) made read).trans (List.ext_getElem? fun i => ?_)⟩
  · have := image.room
    change entryAt self.header.entry_count.val ≤ _ at this
    rw [count,rl] at this
    rw [many] at lt
    refine Nat.le_trans ?_ this
    simp only [entryAt,entryLength]; omega
  · rw [many]
    by_cases lt : i < rows.val.length
    · have hb : i < bodies'.length := by rw [given.tabled]; exact lt
      have hr : i < self.records.val.length := by rw [rl]; exact lt
      have sum := (image.inputs i (inputFor self.records.val[i] rows.val[i] (pathAt self.paths.val self.records.val i) bodies'[i]) (by
        simp [List.getElem?_map,List.getElem?_zipIdx,List.getElem?_zip_eq_some,hr,lt,hb])).2.2.2.2.2.2
      simp only [List.getElem?_map,List.getElem?_range lt,List.getElem?_eq_getElem hb,Option.map_some]
      exact congrArg some sum.symm
    · rw [List.getElem?_eq_none (by simpa using lt),List.getElem?_eq_none (by simpa [given.tabled] using lt)]

#print axioms reach_given
#print axioms merged_given
#print axioms written
end ImageWritten
