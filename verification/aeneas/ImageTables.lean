import ParseRun
import ImageEntries

/-! The tables of one input, copied into its part of the file. -/
open Aeneas Aeneas.Std Result
namespace ImageTables
open CacheImage CacheFields CacheWrites CacheBytes ImagePlace ImageEntries bald_input_cache_writer bald_input_cache_writer.bald_input_cache_image
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {T : Type}

/-- The bytes of the six tables. -/
structure Bodies where
  names : Bytes
  signatures : Bytes
  lengths : Bytes
  reach : Bytes
  merged : Bytes
  patch : Bytes

/-- `b` has the lengths of a record's tables, and those that `row` says for the encoded ones. -/
structure Sized (symbol : Nat) (r : Record σ) (row : Row T) (b : Bodies) : Prop where
  names : b.names.length = r.meta.val.length * symbol
  signatures : b.signatures.length = r.sig.val.length * symbol
  lengths : b.lengths.length = r.seclens.val.length * 4
  reach : b.reach.length = row.gc_len.val
  merged : b.merged.length = row.mergescan_len.val
  patch : b.patch.length = row.patch_len.val

/-- The six tables of `row` are where it says, in a part of the file that starts at `base`. -/
structure Stored (base : Nat) (row : Row T) (b : Bodies) (d : Bytes) : Prop where
  names : At d (row.meta.val - base) b.names
  signatures : At d (row.sig.val - base) b.signatures
  lengths : At d (row.seclens.val - base) b.lengths
  reach : At d (row.gc.val - base) b.reach
  merged : At d (row.mergescan.val - base) b.merged
  patch : At d (row.patch.val - base) b.patch

/-- What a writer returns. -/
abbrev Done := core.result.Result Unit bald_failure.Failure

/-- A writer that fills a buffer of this length with `x`, if it holds zeros. One that leaves padding relies on that. -/
def Gives {F : Type} (fn : core.ops.function.FnOnce F (Slice Std.U8) (Done × Slice Std.U8)) (f : F) (n : Nat) (x : Bytes) : Prop :=
  ∀ t : Slice Std.U8, t.val.length = n → (∀ y ∈ t.val, y = 0#u8) → ∃ u, fn.call_once f t = ok (.Ok (),u) ∧ u.val = x

/-- `bytemuck` gives the bytes of the three tables that are copied as they are. -/
structure Casts (r : Record σ) (b : Bodies) : Prop where
  names : ∃ s, bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_facts.member.GsymMeta.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) r.meta = ok s ∧ s.val = b.names
  signatures : ∃ s, bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_facts.member.GsymMeta.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) r.sig = ok s ∧ s.val = b.signatures
  lengths : ∃ s, bytemuck.cast_slice (σ := σ) (bytemuck.no_uninit.NoUninit.Blanket bald_input_types.SectionNameLength.Insts.BytemuckPodPod)
    (bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod) r.seclens = ok s ∧ s.val = b.lengths

theorem only_part {R : Nat → Prop} {d e : Bytes} (x : Only R d e) (a k : Nat) (apart : ∀ i, a ≤ i → i < a + k → ¬ R i) : part e a k = part d a k := by
  apply List.ext_getElem?
  intro i
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop]
  split
  · exact x.2 _ (apart _ (by omega) (by omega))
  · rfl

theorem range_part {d : Slice Std.U8} {k n : Std.Usize} {t back} (room : k.val + n.val ≤ d.val.length) (run : range_mut d k n = ok (some t,back)) : t.val = part d.val k.val n.val := by
  have cap : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨m,sum,mv⟩ := add_ok k n (by omega)
  obtain ⟨t',back',cut,tv,_⟩ := CacheEncode.get_mut_exact d k m (by omega) (by omega)
  unfold range_mut at run
  simp only [lift,sum,some_try,bind_ok,bind_tc_ok] at run
  rw [cut] at run
  simp only [Result.ok.injEq,Prod.mk.injEq,Option.some.injEq] at run
  rw [← run.1]
  rw [tv,mv,Nat.add_sub_cancel_left]

theorem table_part {d : Slice Std.U8} {base k n : Std.Usize} {t back} (order : base.val ≤ k.val) (room : k.val - base.val + n.val ≤ d.val.length)
    (run : table_mut d base k n = ok (some t,back)) : t.val = part d.val (k.val - base.val) n.val := by
  have spec := Std.Usize.checked_sub_bv_spec k base
  cases e : Std.Usize.checked_sub k base with
  | none => rw [e] at spec; have : k.val < base.val := spec; omega
  | some m =>
    rw [e] at spec
    have mv : m.val = k.val - base.val := spec.2.1
    unfold table_mut at run
    simp only [lift,e,some_try,bind_ok,bind_tc_ok,uncurry] at run
    rw [range_part (by omega) run,mv]

theorem in_part {d : Bytes} {a n : Nat} {y : Std.U8} (h : y ∈ part d a n) : ∃ i, a ≤ i ∧ i < a + n ∧ d[i]? = some y := by
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp h
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop] at at_
  split at at_
  · exact ⟨a+j,by omega,by omega,at_⟩
  · cases at_

theorem table_cut (d : Slice Std.U8) (base k n : Std.Usize) (order : base.val ≤ k.val) (room : k.val - base.val + n.val ≤ d.val.length) :
    ∃ t back, table_mut d base k n = ok (some t,back) ∧ t.val.length = n.val ∧ ∀ x : Slice Std.U8, x.val.length = n.val → (back (some x)).val = put d.val (k.val - base.val) x.val := by
  have spec := Std.Usize.checked_sub_bv_spec k base
  cases e : Std.Usize.checked_sub k base with
  | none => rw [e] at spec; have : k.val < base.val := spec; omega
  | some m =>
    rw [e] at spec
    have mv : m.val = k.val - base.val := spec.2.1
    obtain ⟨t,back,cut,tl,set⟩ := range_cut d m n (by omega)
    refine ⟨t,back,?_,tl,fun x len => by rw [set x len,mv]⟩
    unfold table_mut
    simp only [lift,e,some_try,bind_ok,bind_tc_ok,uncurry]
    exact cut

/-- One table: cut its place out of the file, and put `x` there. -/
theorem table_put (d : Slice Std.U8) (base k n : Std.Usize) (order : base.val ≤ k.val) (room : k.val - base.val + n.val ≤ d.val.length) (x : Bytes) (len : x.length = n.val) :
    ∃ t back, table_mut d base k n = ok (some t,back) ∧ t.val.length = n.val ∧ ∀ u : Slice Std.U8, u.val = x → ∃ e, back (some u) = e ∧ At e.val (k.val - base.val) x ∧
      Only (fun i => k.val - base.val ≤ i ∧ i < k.val - base.val + n.val) d.val e.val := by
  obtain ⟨t,back,cut,tl,set⟩ := table_cut d base k n order room
  refine ⟨t,back,cut,tl,fun u is => ⟨_,rfl,?_,?_⟩⟩
  · rw [set u (by rw [is,len]),is]; exact put_at _ _ _ (by omega)
  · rw [set u (by rw [is,len]),is,← len]; exact put_only _ _ _ (by omega)

/-- `b` has the lengths of a record's tables, but nothing is said of its patch. -/
structure Sized5 (symbol : Nat) (r : Record σ) (row : Row T) (b : Bodies) : Prop where
  names : b.names.length = r.meta.val.length * symbol
  signatures : b.signatures.length = r.sig.val.length * symbol
  lengths : b.lengths.length = r.seclens.val.length * 4
  reach : b.reach.length = row.gc_len.val
  merged : b.merged.length = row.mergescan_len.val

/-- **`fill` copies five tables to their places, and then has the patch written into zeros.** -/
theorem tables_until {G M P : Type} (gI : core.ops.function.FnOnce G (Slice Std.U8) (Done × Slice Std.U8)) (mI : core.ops.function.FnOnce M (Slice Std.U8) (Done × Slice Std.U8))
    (pI : core.ops.function.FnOnce P (Slice Std.U8) (Done × Slice Std.U8)) (d : Slice Std.U8) (base : Std.Usize) (r : Record σ) (row : Row T) (g : G) (m : M) (p : P) (b : Bodies) {e : Nat}
    {symbol : Nat} (laid : Laid symbol base.val r row e) (sized : Sized5 symbol r row b) (casts : Casts r b) (gives : Gives gI g row.gc_len.val b.reach) (givesM : Gives mI m row.mergescan_len.val b.merged)
    (room : e - base.val ≤ d.val.length) (blank : ∀ y ∈ d.val, y = 0#u8) :
    ∃ (t : Slice Std.U8) (back : Slice Std.U8 → Slice Std.U8), fill (σ := σ) gI mI pI d base r row g m p = (do let (o,s) ← pI.call_once p t; ok (o,back s)) ∧
      t.val.length = row.patch_len.val ∧ (∀ y ∈ t.val, y = 0#u8) ∧ ∀ s : Slice Std.U8, s.val.length = row.patch_len.val → ∀ b', b' = { b with patch := s.val } →
        (back s).val.length = d.val.length ∧ Stored base.val row b' (back s).val := by
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := laid
  have u1 := up_le (row.seclens.val + r.seclens.val.length * 4)
  have u2 := up_le (row.gc.val + row.gc_len.val)
  have u3 := up_le (row.mergescan.val + row.mergescan_len.val)
  have u4 := up_le (row.patch.val + row.patch_len.val)
  rw [← a4] at u1; rw [← a5] at u2; rw [← a6] at u3; rw [← a7] at u4
  obtain ⟨s1,c1,v1⟩ := casts.names; obtain ⟨s2,c2,v2⟩ := casts.signatures; obtain ⟨s3,c3,v3⟩ := casts.lengths
  have q1 : (Slice.len s1).val = b.names.length := by rw [← v1]; simp
  have q2 : (Slice.len s2).val = b.signatures.length := by rw [← v2]; simp
  have q3 : (Slice.len s3).val = b.lengths.length := by rw [← v3]; simp
  obtain ⟨z1,z2,z3,z4,z5⟩ := sized
  obtain ⟨t1,b1,cut1,l1,p1⟩ := table_put d base row.meta (Slice.len s1) (by omega) (by omega) b.names (by rw [← v1]; simp)
  obtain ⟨_,copy1,is1⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t1 s1 (by change t1.val.length = s1.val.length; rw [v1]; omega))
  rw [is1] at copy1
  obtain ⟨d1,k1,h1,o1⟩ := p1 s1 v1
  have n1 := o1.1
  obtain ⟨t2,b2,cut2,l2,p2⟩ := table_put d1 base row.sig (Slice.len s2) (by omega) (by omega) b.signatures (by rw [← v2]; simp)
  obtain ⟨_,copy2,is2⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t2 s2 (by change t2.val.length = s2.val.length; rw [v2]; omega))
  rw [is2] at copy2
  obtain ⟨d2,k2,h2,o2⟩ := p2 s2 v2
  have n2 := o2.1
  obtain ⟨t3,b3,cut3,l3,p3⟩ := table_put d2 base row.seclens (Slice.len s3) (by omega) (by omega) b.lengths (by rw [← v3]; simp)
  obtain ⟨_,copy3,is3⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t3 s3 (by change t3.val.length = s3.val.length; rw [v3]; omega))
  rw [is3] at copy3
  obtain ⟨d3,k3,h3,o3⟩ := p3 s3 v3
  have n3 := o3.1
  obtain ⟨t4,b4,cut4,l4,p4⟩ := table_put d3 base row.gc row.gc_len (by omega) (by omega) b.reach z4
  have clear : ∀ {x : Slice Std.U8} {a n : Nat}, part x.val a n = part d.val a n → ∀ y ∈ part x.val a n, y = 0#u8 := fun same y h => by
    rw [same] at h
    obtain ⟨i,_,_,at_⟩ := in_part h
    exact blank y (List.mem_of_getElem? at_)
  have e3 : ∀ a n, row.gc.val - base.val ≤ a → part d3.val a n = part d.val a n := fun a n h =>
    (only_part o3 a n (by omega)).trans ((only_part o2 a n (by omega)).trans (only_part o1 a n (by omega)))
  obtain ⟨s4,call4,v4⟩ := gives t4 l4 (by rw [table_part (by omega) (by omega) cut4]; exact clear (e3 _ _ (Nat.le_refl _)))
  obtain ⟨d4,k4,h4,o4⟩ := p4 s4 v4
  have n4 := o4.1
  obtain ⟨t5,b5,cut5,l5,p5⟩ := table_put d4 base row.mergescan row.mergescan_len (by omega) (by omega) b.merged z5
  have e4 : ∀ a n, row.mergescan.val - base.val ≤ a → part d4.val a n = part d.val a n := fun a n h => (only_part o4 a n (by omega)).trans (e3 a n (by omega))
  obtain ⟨s5,call5,v5⟩ := givesM t5 l5 (by rw [table_part (by omega) (by omega) cut5]; exact clear (e4 _ _ (Nat.le_refl _)))
  obtain ⟨d5,k5,h5,o5⟩ := p5 s5 v5
  have n5 := o5.1
  obtain ⟨t6,b6,cut6,l6,p6⟩ := table_cut d5 base row.patch row.patch_len (by omega) (by omega)
  refine ⟨t6,fun s => b6 (some s),?_,l6,?_,fun s sl b' is => ?_⟩
  · unfold fill
    follow [↓known c1,↓known cut1,↓known (CacheEncode.allow_some t1),↓known (CacheEncode.pass_ok t1),↓known copy1,k1,↓known c2,↓known cut2,↓known (CacheEncode.allow_some t2),↓known (CacheEncode.pass_ok t2),↓known copy2,k2,
      ↓known c3,↓known cut3,↓known (CacheEncode.allow_some t3),↓known (CacheEncode.pass_ok t3),↓known copy3,k3,↓known cut4,↓known (CacheEncode.allow_some t4),↓known (CacheEncode.pass_ok t4),↓known call4,k4,
      ↓known cut5,↓known (CacheEncode.allow_some t5),↓known (CacheEncode.pass_ok t5),↓known call5,k5,↓known cut6,↓known (CacheEncode.allow_some t6),↓known (CacheEncode.pass_ok t6)]
  · rw [table_part (by omega) (by omega) cut6]
    exact clear ((only_part o5 _ _ (by omega)).trans (e4 _ _ (by omega)))
  subst is
  have ev := p6 s sl
  have h6 : At (b6 (some s)).val (row.patch.val - base.val) s.val := by rw [ev]; exact put_at _ _ _ (by omega)
  have o6 : Only (fun i => row.patch.val - base.val ≤ i ∧ i < row.patch.val - base.val + row.patch_len.val) d5.val (b6 (some s)).val := by
    rw [ev,← sl]; exact put_only _ _ _ (by omega)
  have n6 := o6.1
  dsimp only
  refine ⟨by omega,?_,?_,?_,?_,?_,h6⟩
  · refine o6.at (o5.at (o4.at (o3.at (o2.at h1 ?_) ?_) ?_) ?_) ?_ <;> (intro n lo hi; dsimp only at hi; omega)
  · refine o6.at (o5.at (o4.at (o3.at h2 ?_) ?_) ?_) ?_ <;> (intro n lo hi; dsimp only at hi; omega)
  · refine o6.at (o5.at (o4.at h3 ?_) ?_) ?_ <;> (intro n lo hi; dsimp only at hi; omega)
  · refine o6.at (o5.at h4 ?_) ?_ <;> (intro n lo hi; dsimp only at hi; omega)
  · refine o6.at h5 ?_
    intro n lo hi; dsimp only at hi; omega

/-- **The six tables are copied to their places.** -/
theorem tables_stored {G M P : Type} (gI : core.ops.function.FnOnce G (Slice Std.U8) (Done × Slice Std.U8)) (mI : core.ops.function.FnOnce M (Slice Std.U8) (Done × Slice Std.U8))
    (pI : core.ops.function.FnOnce P (Slice Std.U8) (Done × Slice Std.U8)) (d : Slice Std.U8) (base : Std.Usize) (r : Record σ) (row : Row T) (g : G) (m : M) (p : P) (b : Bodies) {e : Nat}
    {symbol : Nat} (laid : Laid symbol base.val r row e) (sized : Sized symbol r row b) (casts : Casts r b) (gives : Gives gI g row.gc_len.val b.reach) (givesM : Gives mI m row.mergescan_len.val b.merged)
    (givesP : Gives pI p row.patch_len.val b.patch) (room : e - base.val ≤ d.val.length)
    (blank : ∀ y ∈ d.val, y = 0#u8) :
    ∃ d', fill (σ := σ) gI mI pI d base r row g m p = ok (.Ok (),d') ∧ d'.val.length = d.val.length ∧ Stored base.val row b d'.val := by
  obtain ⟨t,back,run,tl,zeros,after⟩ := tables_until gI mI pI d base r row g m p b laid ⟨sized.names,sized.signatures,sized.lengths,sized.reach,sized.merged⟩ casts gives givesM room blank
  obtain ⟨u,call,uv⟩ := givesP t tl zeros
  obtain ⟨len,stored⟩ := after u (by rw [uv]; exact sized.patch) b (by rw [uv])
  exact ⟨back u,by simp only [run,call,bind_ok,uncurry],len,stored⟩

/-- **If `fill` succeeds, so did the writer of the patch,** on zeros. -/
theorem patch_ran {G M P : Type} (gI : core.ops.function.FnOnce G (Slice Std.U8) (Done × Slice Std.U8)) (mI : core.ops.function.FnOnce M (Slice Std.U8) (Done × Slice Std.U8))
    (pI : core.ops.function.FnOnce P (Slice Std.U8) (Done × Slice Std.U8)) (d : Slice Std.U8) (base : Std.Usize) (r : Record σ) (row : Row T) (g : G) (m : M) (p : P) (b : Bodies) {e : Nat}
    {symbol : Nat} (laid : Laid symbol base.val r row e) (sized : Sized5 symbol r row b) (casts : Casts r b) (gives : Gives gI g row.gc_len.val b.reach) (givesM : Gives mI m row.mergescan_len.val b.merged)
    (room : e - base.val ≤ d.val.length) (blank : ∀ y ∈ d.val, y = 0#u8) {d'} (ran : fill (σ := σ) gI mI pI d base r row g m p = ok (.Ok (),d')) :
    ∃ t u, pI.call_once p t = ok (.Ok (),u) ∧ t.val = List.replicate row.patch_len.val 0#u8 := by
  obtain ⟨t,back,run,tl,zeros,_⟩ := tables_until gI mI pI d base r row g m p b laid sized casts gives givesM room blank
  rw [run] at ran
  obtain ⟨⟨o,u⟩,call,ran⟩ := ParseRun.bind_ok.mp ran
  cases ParseRun.same ran
  exact ⟨t,u,call,by rw [← tl]; exact List.eq_replicate_of_mem zeros⟩

#print axioms tables_stored
