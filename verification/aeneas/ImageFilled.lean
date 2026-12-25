import ImageTables
import CacheWritten

/-! **The store puts everything in its place.** The header and the notes come first. Then the entries and paths are
written, and the tables of each input are copied to the places that its entry names. -/
open Aeneas Aeneas.Std Result
namespace ImageFilled
open CacheImage CacheClaims CacheFields CacheWrites CacheBytes CacheWritten ImagePlace ImageEntries ImageTables bald_input_cache_writer bald_input_cache_writer.bald_input_cache_image
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] {T : Type}

/-- Where the tables of `row` end. -/
def stop (row : Row T) : Nat := up (row.patch.val + row.patch_len.val)

theorem laid_le {symbol p e : Nat} {r : Record σ} {row : Row T} (l : Laid symbol p r row e) : p ≤ row.sig.val ∧ row.sig.val ≤ row.seclens.val ∧ row.seclens.val + r.seclens.val.length * 4 ≤ row.gc.val ∧
    row.gc.val + row.gc_len.val ≤ row.mergescan.val ∧ row.mergescan.val + row.mergescan_len.val ≤ row.patch.val ∧ row.patch.val + row.patch_len.val ≤ e ∧ p ≤ e := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := l
  have u1 := up_le (row.seclens.val + r.seclens.val.length * 4)
  have u2 := up_le (row.gc.val + row.gc_len.val)
  have u3 := up_le (row.mergescan.val + row.mergescan_len.val)
  have u4 := up_le (row.patch.val + row.patch_len.val)
  omega

theorem tables_known {symbol p e : Nat} {l : List (Record σ)} {k : List (Row T)} (c : Chain (Laid symbol) p l k e) (whole : p % 8 = 0) : p ≤ e ∧ l.length = k.length ∧
    ∀ (i : Nat) r row, l[i]? = some r → k[i]? = some row → row.meta.val % 8 = 0 ∧ p ≤ row.meta.val ∧ Laid symbol row.meta.val r row (stop row) ∧ stop row ≤ e := by
  induction c with
  | nil p => exact ⟨Nat.le_refl _,rfl,by simp⟩
  | @cons p m e r s l k one _ ih =>
    have next : m = stop s := one.next
    have at_ : s.meta.val = p := one.meta
    obtain ⟨h1,h2,h3⟩ := ih (by rw [next]; unfold stop up; omega)
    have ends := laid_le one
    refine ⟨by omega,by simp [h2],fun i r' row hr hw => ?_⟩
    cases i with
    | zero => obtain rfl : r = r' := by simpa using hr
              obtain rfl : s = row := by simpa using hw
              exact ⟨by omega,by omega,by rw [at_,← next]; exact one,by omega⟩
    | succ i => obtain ⟨x,y,z⟩ := h3 i r' row hr hw; exact ⟨x,by omega,z⟩

variable [Calls σ] {G M P : Type}

/-- The writers of the GC table, the merged fragments and the patch, for each input. -/
structure Writers (G M P : Type) where
  gI : core.ops.function.FnOnce G (Slice Std.U8) (Option Unit × Slice Std.U8)
  mI : core.ops.function.FnOnce M (Slice Std.U8) (Option Unit × Slice Std.U8)
  pI : core.ops.function.FnOnce P (Slice Std.U8) (Option Unit × Slice Std.U8)
  gc : Nat → G
  merged : Nat → M
  patch : Nat → P

/-- The parallel step: each input has a part of the file for itself, from its first table to its last, and `fill` ran on it once.
Nothing else changed. This is what the proof takes from `parallel_map` and `split_at_mut_checked`. -/
structure Copied (w : Writers G M P) (records : List (Record σ)) (rows : List (Row T)) (d e : Bytes) : Prop where
  length : e.length = d.length
  each : ∀ (i : Nat) r row, records[i]? = some r → rows[i]? = some row → ∃ t t' : Slice Std.U8, t.val = part d row.meta.val (stop row - row.meta.val) ∧
    fill (σ := σ) w.gI w.mI w.pI t row.meta r row (w.gc i) (w.merged i) (w.patch i) = ok (some (),t') ∧ part e row.meta.val (stop row - row.meta.val) = t'.val
  rest : ∀ a k, (∀ (i : Nat) row, rows[i]? = some row → a + k ≤ row.meta.val ∨ stop row ≤ a) → part e a k = part d a k

/-- `b` are the tables of record `r`. -/
structure Tabled (symbol : Nat) (w : Writers G M P) (i : Nat) (r : Record σ) (row : Row T) (b : Bodies) : Prop where
  sized : Sized symbol r row b
  casts : Casts r b
  reach : Gives w.gI (w.gc i) row.gc_len.val b.reach
  merged : Gives w.mI (w.merged i) row.mergescan_len.val b.merged
  patch : Gives w.pI (w.patch i) row.patch_len.val b.patch

/-- What the cache keeps of a record. -/
def inputFor (r : Record σ) (row : Row T) (path : Nat) (b : Bodies) : Input :=
  ⟨entryFor r row path,Slice.val r.path,[b.names,b.signatures,b.lengths],[b.reach,b.merged],b.patch⟩

theorem at_part {e t : Bytes} {base n k : Nat} {x : Bytes} (same : part e base n = t) (room : base + n ≤ e.length) (h : At t k x) : At e (base + k) x := by
  have tl : t.length = n := by rw [← same]; exact part_length _ _ _ room
  have := h.2
  refine ⟨?_,by omega⟩
  rw [← part_part e base n k x.length (by omega),same]; exact h.1

/-- What there is for input `i`: a record, its lengths, and its tables. -/
structure Given (symbol : Nat) (w : Writers G M P) (records : List (Record σ)) (rows : List (Row T)) (bodies : List Bodies) : Prop where
  recorded : records.length = rows.length
  tabled : bodies.length = rows.length
  each : ∀ (i : Nat) r row b, records[i]? = some r → rows[i]? = some row → bodies[i]? = some b → Narrow r row ∧ Tabled symbol w i r row b

/-- **What the store leaves is `Filled`.** Sealing it gives an `Image` (`sealed_image`), which reads back whole (`written_opens`). -/
theorem store_fills {F : Type} {hash : Checksum} {exe symbol align : Nat} (eight : align ∣ 8) (whole : 8 ∣ symbol) (sizes : Measures σ symbol) {h : Header} {k n : Bytes} {d d' e : Slice Std.U8}
    (front : Front hash exe symbol h k n d.val) {records : Slice (Record σ)} {rows : alloc.vec.Vec (Row T)} {bodies : List Bodies} {w : Writers G M P} (given : Given symbol w records.val rows.val bodies)
    (fn : core.ops.function.FnMut F (Record σ) (Option (Encoded T))) {f : F} {p finish : Std.Usize} (count : h.count = records.val.length) (first : p.val = entryAt h.count) (last : h.notesAt = finish.val)
    (places : place (σ := σ) fn records p f = ok (some (rows,finish))) (entries : write_entries d records (alloc.vec.Vec.deref rows) p = ok (some (),d')) (copied : Copied w records.val rows.val d'.val e.val)
    (blank : ∀ i y, pathsEnd p.val records.val ≤ i → i < h.notesAt → d.val[i]? = some y → y = 0#u8) :
    Filled hash exe symbol align ⟨h,k,n,(records.val.zip (rows.val.zip bodies)).zipIdx.map fun x => inputFor x.1.1 x.1.2.1 (pathAt p.val records.val x.2) x.1.2.2⟩ e.val := by
  have chain := ImagePlace.placed sizes fn places
  obtain ⟨t1,_,t3⟩ := tables_known chain (by unfold up; omega)
  have um := up_le (pathsEnd p.val records.val)
  have rl := given.recorded; have bl := given.tabled
  have notes := front.notes.2.1
  have dv : (alloc.vec.Vec.deref rows).val = rows.val := by simp [alloc.vec.Vec.deref]
  have n1 : entryAt rows.val.length = p.val := by rw [first,count,rl]
  have pe : p.val ≤ pathsEnd p.val records.val := by unfold pathsEnd; omega
  have there : ∀ (i : Nat) row, rows.val[i]? = some row → ∃ r b, records.val[i]? = some r ∧ bodies[i]? = some b := fun i row at_ => by
    have := (List.getElem?_eq_some_iff.mp at_).1
    exact ⟨_,_,List.getElem?_eq_getElem (by omega),List.getElem?_eq_getElem (by omega)⟩
  -- the entries and paths
  obtain ⟨d2,run,wrote,new⟩ := entries_written records (alloc.vec.Vec.deref rows) d p (by rw [dv]; exact rl) (fun i r row hr hw => by
    rw [dv] at hw
    obtain ⟨_,b,_,hb⟩ := there i row hw
    exact (given.each i r row b hr hw hb).1) (by rw [dv]; omega) (by omega)
  obtain rfl : d2 = d' := by simpa using run.symm.trans entries
  rw [dv] at wrote new
  have l1 := new.1; have l2 := copied.length
  have low : ∀ a k, a + k ≤ up (pathsEnd p.val records.val) → part e.val a k = part d2.val a k := fun a k h => copied.rest a k fun i row at_ => by
    obtain ⟨r,_,hr,_⟩ := there i row at_
    exact .inl (Nat.le_trans h (t3 i r row hr at_).2.1)
  have e0 : 8456 ≤ entryAt rows.val.length := by simp only [entryAt,entriesAt,headerLength,keysLength]; omega
  refine ⟨front.keep (l2.trans l1) fun a k side => ?_,by change entryAt h.count ≤ _; omega,by change entryAt h.count ≤ h.notesAt; omega,
    by simp only [List.length_map,List.length_zipIdx,List.length_zip]; omega,fun i x at_ => ?_⟩
  · have one : part e.val a k = part d2.val a k := by
      rcases side with side | side
      · exact low a k (by omega)
      · exact copied.rest a k fun i row at_ => by
          obtain ⟨r,_,hr,_⟩ := there i row at_
          exact .inr (by have := (t3 i r row hr at_).2.2.2; omega)
    refine one.trans (only_part new a k fun j lo hi no => ?_)
    rcases side with side | side <;> omega
  · rw [List.getElem?_map] at at_
    obtain ⟨⟨⟨r,row,b⟩,j⟩,here,rfl⟩ := Option.map_eq_some_iff.mp at_
    obtain ⟨here2,rfl⟩ : (records.val.zip (rows.val.zip bodies))[i]? = some (r,row,b) ∧ i = j := by simpa [List.getElem?_zipIdx] using here
    obtain ⟨hr,here3⟩ := List.getElem?_zip_eq_some.mp here2
    obtain ⟨hw,hb⟩ := List.getElem?_zip_eq_some.mp here3
    obtain ⟨narrow,tabled⟩ := given.each i r row b hr hw hb
    obtain ⟨m1,m2,laid,m3⟩ := t3 i r row hr hw
    obtain ⟨w1,w2⟩ := wrote i r row hr hw
    have a1 : pathAt p.val records.val i + (Slice.val r.path).length ≤ pathsEnd p.val records.val := by
      rw [← path_next hr,← path_last]; exact path_mono _ _ (by have := (List.getElem?_eq_some_iff.mp hr).1; omega)
    have a2 : p.val ≤ pathAt p.val records.val i := by unfold pathAt pathsEnd; omega
    have ends := laid_le laid
    obtain ⟨t,t',tv,filled_,out⟩ := copied.each i r row hr hw
    have room : row.meta.val + (stop row - row.meta.val) ≤ d2.val.length := by omega
    obtain ⟨t'',run',_,stored⟩ := tables_stored w.gI w.mI w.pI t row.meta r row (w.gc i) (w.merged i) (w.patch i) b laid tabled.sized tabled.casts tabled.reach tabled.merged tabled.patch
      (by rw [tv,part_length _ _ _ room]) (fun y mem => by
        rw [tv,only_part new _ _ (fun j lo hi no => by omega)] at mem
        obtain ⟨j,lo,hi,at_⟩ := in_part mem
        exact blank j y (by omega) (by omega) at_)
    obtain rfl : t'' = t' := by simpa using run'.symm.trans filled_
    have room' : row.meta.val + (stop row - row.meta.val) ≤ e.val.length := by omega
    have put_ : ∀ {k : Nat} {x : Bytes}, row.meta.val ≤ k → At t''.val (k - row.meta.val) x → At e.val k x := fun {k x} le h => by
      have := at_part out room' h
      rwa [Nat.add_sub_cancel' le] at this
    have b1 := put_ (Nat.le_refl _) stored.names
    have b2 := put_ (by omega) stored.signatures
    have b3 := put_ (by omega) stored.lengths
    have b4 := put_ (by omega) stored.reach
    have b5 := put_ (by omega) stored.merged
    have b6 := put_ (by omega) stored.patch
    have w2' : At e.val (pathAt p.val records.val i) (Slice.val r.path) := by
      refine ⟨?_,by omega⟩
      rw [low _ _ (by omega)]; exact w2.1
    have idx := (List.getElem?_eq_some_iff.mp hw).1
    have e1 : entryAt i + 152 ≤ entryAt rows.val.length := by simp only [entryAt,entryLength]; omega
    have bytes : ∀ {width : Nat} {t : Table} {x : Bytes}, At e.val t.at_ x → x.length = t.count * width → Table.bytes e.val width t = x := fun {width t x} h len => by
      rw [Table.bytes,← len]; exact h.1
    have z := tabled.sized
    have z1 := z.names; have z2 := z.signatures; have z3 := z.lengths; have z4 := z.reach; have z5 := z.merged; have z6 := z.patch
    have r1 := b1.2; have r2 := b2.2; have r3 := b3.2; have r4 := b4.2; have r5 := b5.2; have r6 := b6.2
    obtain ⟨u,hu⟩ := whole
    have g2 : row.sig.val % 8 = 0 := by
      have := laid.sig; rw [this,hu,Nat.mul_left_comm,Nat.add_mod,m1]; simp
    have g3 : row.seclens.val % 8 = 0 := by
      have := laid.seclens; rw [this,hu,Nat.mul_left_comm,Nat.add_mod,g2]; simp
    have g4 : row.gc.val % 8 = 0 := by rw [laid.gc]; unfold up; omega
    have g5 : row.mergescan.val % 8 = 0 := by rw [laid.mergescan]; unfold up; omega
    have g6 : row.patch.val % 8 = 0 := by rw [laid.patch]; unfold up; omega
    have n2 : h.count = rows.val.length := count.trans rl
    refine ⟨?_,?_,⟨⟨?_,Nat.one_dvd _⟩,?_⟩,⟨⟨?_,Nat.dvd_trans eight (Nat.dvd_of_mod_eq_zero m1)⟩,?_⟩,⟨⟨?_,Nat.dvd_trans eight (Nat.dvd_of_mod_eq_zero g2)⟩,?_⟩,
      ⟨⟨?_,Nat.dvd_trans (by decide) (Nat.dvd_of_mod_eq_zero g3)⟩,?_⟩,⟨⟨?_,Nat.dvd_of_mod_eq_zero g4⟩,?_⟩,⟨⟨?_,Nat.dvd_of_mod_eq_zero g5⟩,?_⟩,⟨⟨?_,Nat.dvd_of_mod_eq_zero g6⟩,?_⟩⟩
    · have : slot e.val i = slot d2.val i := low _ _ (by simp only [entryLength]; omega)
      rw [this]; exact w1
    · simp only [CacheClaims.input,inputFor]
      rw [bytes (t := (entryFor r row (pathAt p.val records.val i)).path) w2' (by rw [Nat.mul_one]; rfl),bytes (t := (entryFor r row (pathAt p.val records.val i)).names) b1 z1,
        bytes (t := (entryFor r row (pathAt p.val records.val i)).signatures) b2 z2,bytes (t := (entryFor r row (pathAt p.val records.val i)).lengths) b3 z3,
        bytes (t := (entryFor r row (pathAt p.val records.val i)).reach) b4 (by rw [Nat.mul_one]; exact z4),bytes (t := (entryFor r row (pathAt p.val records.val i)).merged) b5 (by rw [Nat.mul_one]; exact z5),
        bytes (t := (entryFor r row (pathAt p.val records.val i)).patch) b6 (by rw [Nat.mul_one]; exact z6)]
    all_goals simp only [inputFor,entryFor]
    all_goals omega

#print axioms store_fills
