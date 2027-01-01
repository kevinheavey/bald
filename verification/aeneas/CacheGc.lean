import CacheWrites
import CacheEncode

/-! The table of the live-code search inside an entry of the cache: seven lists of numbers behind their counts. -/
open Aeneas Aeneas.Std Result
namespace CacheGc
open CacheImage CacheFields CacheWrites CacheEncode bald_input_cache_writer bald_input_cache_writer.bald_cache_gc_codec
set_option linter.unusedSimpArgs false

def words4 (l : List Std.U32) : Bytes := l.flatMap le32
def words8 (l : List Std.U64) : Bytes := l.flatMap le64

theorem words4_length (l : List Std.U32) : (words4 l).length = l.length * 4 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [words4,List.flatMap_cons,List.length_append,List.length_cons,le32_length] at ih ⊢; omega
theorem words8_length (l : List Std.U64) : (words8 l).length = l.length * 8 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [words8,List.flatMap_cons,List.length_append,List.length_cons,le64_length] at ih ⊢; omega

theorem words4_unique : ∀ {a b : List Std.U32}, words4 a = words4 b → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by have := congrArg List.length h; simp only [words4_length,List.length_cons,List.length_nil] at this; omega
  | x :: a, [], h => by have := congrArg List.length h; simp only [words4_length,List.length_cons,List.length_nil] at this; omega
  | x :: a, y :: b, h => by
    simp only [words4,List.flatMap_cons] at h
    obtain ⟨p,q⟩ := List.append_inj h (by simp only [le32_length])
    have : x = y := UScalar.eq_of_val_eq (by rw [← le32_value,← le32_value,p])
    rw [this,words4_unique q]
theorem words8_unique : ∀ {a b : List Std.U64}, words8 a = words8 b → a = b
  | [], [], _ => rfl
  | [], y :: b, h => by have := congrArg List.length h; simp only [words8_length,List.length_cons,List.length_nil] at this; omega
  | x :: a, [], h => by have := congrArg List.length h; simp only [words8_length,List.length_cons,List.length_nil] at this; omega
  | x :: a, y :: b, h => by
    simp only [words8,List.flatMap_cons] at h
    obtain ⟨p,q⟩ := List.append_inj h (by simp only [le64_length])
    have : x = y := UScalar.eq_of_val_eq (by rw [← le64_value,← le64_value,p])
    rw [this,words8_unique q]

def count (n : Nat) : Bytes := le32 ⟨BitVec.ofNat 32 n⟩
theorem count_length (n : Nat) : (count n).length = 4 := le32_length _
theorem count_value {n : Nat} (h : n < 2 ^ 32) : Stub.unsigned (count n) = n := by
  rw [count,le32_value]; exact Nat.mod_eq_of_lt h
theorem count_of (v : Std.U32) : le32 v = count v.val := by
  have : (⟨BitVec.ofNat 32 v.val⟩ : Std.U32) = v := (UScalar.eq_equiv _ _).mpr (Nat.mod_eq_of_lt v.hBounds)
  rw [count,this]

/-- GNU keeps the original frame graph. LLD handles dotted frame names differently. -/
def revisionWord (lld : Bool) : Std.U32 := if lld then 8#u32 else 7#u32

private theorem revision_exact (lld : Bool) : revision lld = ok (revisionWord lld) := by
  cases lld <;> rfl

private theorem revision_injective (a b : Bool) : (revisionWord a).val = (revisionWord b).val → a = b := by
  cases a <;> cases b <;> decide

/-- The counts: sections, edges, words of the bit set, pinned sections, words about frames, and the revision. -/
def head (p : GcPreParts) : Bytes :=
  count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length ++ count p.pinned.val.length ++ count p.fdes.val.length ++ count (revisionWord p.lld).val
/-- The bytes of the tables. -/
def layout (p : GcPreParts) : Bytes :=
  head p ++ words8 p.referenced.val ++ words4 p.edges.val ++ words4 p.offsets.val ++ words4 p.rank.val ++ words4 p.pinned.val ++ words4 p.fdes.val ++
    words4 p.personalities.val

/-- Tables that belong together, with counts of 32 bits. -/
structure Whole (p : GcPreParts) : Prop where
  offsets : 1 ≤ p.offsets.val.length ∧ p.offsets.val.length - 1 < 2 ^ 32
  rank : p.rank.val.length = p.referenced.val.length + 1
  edges : p.edges.val.length < 2 ^ 32
  referenced : p.referenced.val.length < 2 ^ 32
  pinned : p.pinned.val.length < 2 ^ 32
  fdes : p.fdes.val.length < 2 ^ 32

theorem head_length (p : GcPreParts) : (head p).length = 24 := by simp only [head,List.length_append,count_length]

/-- **The bytes store one set of tables.** -/
theorem layout_unique {p q : GcPreParts} (wp : Whole p) (wq : Whole q) (h : layout p = layout q) : p = q := by
  simp only [layout,List.append_assoc] at h
  obtain ⟨hh,h⟩ := List.append_inj h (by rw [head_length,head_length])
  simp only [head,List.append_assoc] at hh
  obtain ⟨n1,hh⟩ := List.append_inj hh (by rw [count_length,count_length])
  obtain ⟨n2,hh⟩ := List.append_inj hh (by rw [count_length,count_length])
  obtain ⟨n3,hh⟩ := List.append_inj hh (by rw [count_length,count_length])
  obtain ⟨n4,hh⟩ := List.append_inj hh (by rw [count_length,count_length])
  obtain ⟨n5,n6⟩ := List.append_inj hh (by rw [count_length,count_length])
  have back : ∀ {a b : Nat}, a < 2 ^ 32 → b < 2 ^ 32 → count a = count b → a = b := fun x y e => by rw [← count_value x,e,count_value y]
  have mode := revision_injective p.lld q.lld (back (revisionWord p.lld).hBounds (revisionWord q.lld).hBounds n6)
  have m1 := back wp.offsets.2 wq.offsets.2 n1
  have m2 := back wp.edges wq.edges n2
  have m3 := back wp.referenced wq.referenced n3
  have m4 := back wp.pinned wq.pinned n4
  have m5 := back wp.fdes wq.fdes n5
  have := wp.offsets.1; have := wq.offsets.1; have := wp.rank; have := wq.rank
  obtain ⟨t1,h⟩ := List.append_inj h (by rw [words8_length,words8_length,m3])
  obtain ⟨t2,h⟩ := List.append_inj h (by rw [words4_length,words4_length,m2])
  obtain ⟨t3,h⟩ := List.append_inj h (by rw [words4_length,words4_length]; omega)
  obtain ⟨t4,h⟩ := List.append_inj h (by rw [words4_length,words4_length]; omega)
  obtain ⟨t5,h⟩ := List.append_inj h (by rw [words4_length,words4_length,m4])
  obtain ⟨t6,t7⟩ := List.append_inj h (by rw [words4_length,words4_length,m5])
  obtain ⟨lld,a,b,c,d,e,f,g⟩ := p
  obtain ⟨lld',a',b',c',d',e',f',g'⟩ := q
  simp only at mode t1 t2 t3 t4 t5 t6 t7
  have eq : ∀ {α : Type} {x y : Slice α}, x.val = y.val → x = y := fun h => (Slice.eq_iff _ _).mpr h
  rw [mode,eq (words8_unique t1),eq (words4_unique t2),eq (words4_unique t3),eq (words4_unique t4),eq (words4_unique t5),eq (words4_unique t6),eq (words4_unique t7)]

/-! ### The casts -/

variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Pod4 := bytemuck.no_uninit.NoUninit.Blanket U32.Insts.BytemuckPodPod
abbrev Pod8 := bytemuck.no_uninit.NoUninit.Blanket U64.Insts.BytemuckPodPod
abbrev Any1 := bytemuck.anybitpattern.AnyBitPattern.Blanket U8.Insts.BytemuckPodPod
abbrev Pod1 := bytemuck.no_uninit.NoUninit.Blanket U8.Insts.BytemuckPodPod
abbrev Any4 := bytemuck.anybitpattern.AnyBitPattern.Blanket U32.Insts.BytemuckPodPod
abbrev Any8 := bytemuck.anybitpattern.AnyBitPattern.Blanket U64.Insts.BytemuckPodPod

/-- `bytemuck` casts numbers to their little-endian bytes and back. Bytes have to start at a multiple of the width,
which is the case for a part of an aligned blob whose place is such a multiple. -/
structure Casts (σ : Type) [Foreign σ] [Calls σ] : Prop where
  write4 : ∀ s : Slice Std.U32, s.val.length * 4 ≤ Std.Usize.max → ∃ b, bytemuck.cast_slice (σ := σ) Pod4 Any1 s = ok b ∧ b.val = words4 s.val
  write8 : ∀ s : Slice Std.U64, s.val.length * 8 ≤ Std.Usize.max → ∃ b, bytemuck.cast_slice (σ := σ) Pod8 Any1 s = ok b ∧ b.val = words8 s.val
  read4 : ∀ blob b : Slice Std.U8, aligned (σ := σ) blob = ok true → ∀ a n, 4 ∣ a → a + n * 4 ≤ blob.val.length → b.val = part blob.val a (n * 4) →
    ∃ s, bytemuck.cast_slice (σ := σ) Pod1 Any4 b = ok s ∧ b.val = words4 s.val
  read8 : ∀ blob b : Slice Std.U8, aligned (σ := σ) blob = ok true → ∀ a n, 8 ∣ a → a + n * 8 ≤ blob.val.length → b.val = part blob.val a (n * 8) →
    ∃ s, bytemuck.cast_slice (σ := σ) Pod1 Any8 b = ok s ∧ b.val = words8 s.val

private theorem add_or (a b : Std.Usize) : (a.val + b.val ≤ Std.Usize.max ∧ ∃ m, lift (Std.Usize.checked_add a b) = ok (some m) ∧ m.val = a.val + b.val) ∨
    (Std.Usize.max < a.val + b.val ∧ lift (Std.Usize.checked_add a b) = ok none) := by
  have sum := Std.Usize.checked_add_bv_spec a b
  cases e : Std.Usize.checked_add a b with
  | none => rw [e] at sum; exact .inr ⟨sum,rfl⟩
  | some m => rw [e] at sum; exact .inl ⟨sum.1,m,rfl,sum.2.1⟩
private theorem mul_or (a b : Std.Usize) : (a.val * b.val ≤ Std.Usize.max ∧ ∃ m, lift (Std.Usize.checked_mul a b) = ok (some m) ∧ m.val = a.val * b.val) ∨
    (Std.Usize.max < a.val * b.val ∧ lift (Std.Usize.checked_mul a b) = ok none) := by
  have sum := Std.Usize.checked_mul_bv_spec a b
  cases e : Std.Usize.checked_mul a b with
  | none => rw [e] at sum; exact .inr ⟨sum,rfl⟩
  | some m => rw [e] at sum; exact .inl ⟨sum.1,m,rfl,sum.2.1⟩

theorem after_exact (a n w : Std.Usize) : ∃ o, bald_cache_gc_codec.after a n w = ok o ∧
    ((∃ m, o = some m ∧ m.val = a.val + n.val * w.val) ∨ (o = none ∧ Std.Usize.max < a.val + n.val * w.val)) := by
  unfold bald_cache_gc_codec.after
  rcases mul_or n w with ⟨_,m,run,mv⟩ | ⟨over,run⟩
  · rcases add_or a m with ⟨_,k,run2,kv⟩ | ⟨over,run2⟩
    · exact ⟨some k,by follow [↓known run]; exact run2,.inl ⟨k,rfl,by rw [kv,mv]⟩⟩
    · exact ⟨none,by follow [↓known run]; exact run2,.inr ⟨rfl,by omega⟩⟩
  · exact ⟨none,by follow [↓known run],.inr ⟨rfl,by omega⟩⟩

/-- The next table, if the blob has it. -/
theorem table_exact (d : Slice Std.U8) (a n w : Std.Usize) : ∃ o e, table d a n w = ok (o,e) ∧
    ((∃ r, o = some r ∧ e.val = a.val + n.val * w.val ∧ a.val + n.val * w.val ≤ d.val.length ∧ r.val = part d.val a.val (n.val * w.val)) ∨
      (o = none ∧ d.val.length < a.val + n.val * w.val)) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,run,⟨m,rfl,mv⟩ | ⟨rfl,over⟩⟩ := after_exact a n w
  · obtain ⟨o,cut,spec⟩ := get_exact d a m
    by_cases room : m.val ≤ d.val.length
    · rw [ite_eq_left ⟨by omega,room⟩] at spec
      obtain ⟨r,rfl,rv⟩ := spec
      refine ⟨some r,m,by unfold table; follow [↓known run,↓known cut],.inl ⟨r,rfl,mv,by omega,by rw [rv,mv,Nat.add_sub_cancel_left]⟩⟩
    · rw [ite_eq_right (by omega)] at spec; subst spec
      exact ⟨none,a,by unfold table; follow [↓known run,↓known cut],.inr ⟨rfl,by omega⟩⟩
  · exact ⟨none,a,by unfold table; follow [↓known run],.inr ⟨rfl,by omega⟩⟩

/-- The next bytes go in whole. -/
theorem put_exact (d : Slice Std.U8) (a : Std.Usize) (x : Slice Std.U8) (room : a.val + x.val.length ≤ d.val.length) :
    ∃ e b, bald_cache_gc_codec.put d a x = ok (.Ok (),e,b) ∧ b.val = a.val + x.val.length ∧ e.val = CacheWrites.put d.val a.val x.val := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have len : x.len.val = x.val.length := by simp
  rcases add_or a x.len with ⟨_,b,run,bv⟩ | ⟨over,_⟩
  swap
  · omega
  obtain ⟨t,back,cut,tv,set⟩ := get_mut_exact d a b (by omega) (by omega)
  have tl : t.val.length = x.val.length := by rw [tv,part_length _ _ _ (by omega)]; omega
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t x (by change t.val.length = x.val.length; exact tl))
  subst same
  refine ⟨back (some c),b,?_,by omega,set c (by omega)⟩
  unfold bald_cache_gc_codec.put
  follow [↓known run,↓known cut,↓known (allow_some t),↓known (pass_ok t),↓known copy]

/-! ### Writing -/

private theorem then_run (b : Bool) : core.bool.Bool.then_some b () = ok (if b then some () else none) := rfl

private theorem put_put (b x y : Bytes) (a : Nat) (h : a + x.length + y.length ≤ b.length) :
    CacheWrites.put (CacheWrites.put b a x) (a + x.length) y = CacheWrites.put b a (x ++ y) := by
  apply List.ext_getElem?
  intro i
  rw [put_get _ _ _ (by rw [put_length]; omega),put_get _ _ _ (by omega),put_get _ _ _ (by rw [List.length_append]; omega)]
  simp only [List.length_append,List.getElem?_append]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

private theorem put_all (b x : Bytes) (h : x.length = b.length) : CacheWrites.put b 0 x = x := by
  apply List.ext_getElem?
  intro i
  rw [put_get _ _ _ (by omega)]
  split_ifs with p
  · rfl
  · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- A count of the header, stored through an array. -/
private theorem field (d : Slice Std.U8) (a b : Std.Usize) (v : Std.U32) (len : b.val = a.val + 4) (room : b.val ≤ d.val.length) :
    ∃ t back, core.slice.Slice.get_mut (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d ⟨a,b⟩ = ok (some t,back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 t (Array.to_slice (core.num.U32.to_le_bytes v)) = ok (Array.to_slice (core.num.U32.to_le_bytes v)) ∧
      (back (some (Array.to_slice (core.num.U32.to_le_bytes v)))).val = CacheWrites.put d.val a.val (count v.val) := by
  obtain ⟨t,back,cut,tv,set⟩ := get_mut_exact d a b (by omega) (by omega)
  have xl : (Array.to_slice (core.num.U32.to_le_bytes v)).val.length = 4 := by simp
  have tl : t.val.length = 4 := by rw [tv,part_length _ _ _ (by omega)]; omega
  obtain ⟨c,copy,same⟩ := Straight.result (core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU8 t (Array.to_slice (core.num.U32.to_le_bytes v)) (by change t.val.length = _; rw [tl]; exact xl.symm))
  subst same
  refine ⟨t,back,cut,copy,?_⟩
  rw [set _ (by rw [xl]; omega),← count_of]
  simp [le32,Array.to_slice]

theorem layout_length (p : GcPreParts) : (layout p).length = 24 + p.referenced.val.length * 8 + p.edges.val.length * 4 + p.offsets.val.length * 4 +
    p.rank.val.length * 4 + p.pinned.val.length * 4 + p.fdes.val.length * 4 + p.personalities.val.length * 4 := by
  simp only [layout,List.length_append,head_length,words4_length,words8_length]

/-- **The writer plans the length of the tables, and then stores just them.** -/
theorem gc_written (casts : Casts σ) {p : GcPreParts} (whole : Whole p) (top : (layout p).length ≤ Std.Usize.max) :
    ∃ plan, GcPreParts.encode_plan p = ok (some plan) ∧ plan.encoded_len.val = (layout p).length ∧
      ∀ d : Slice Std.U8, d.val.length = (layout p).length → ∃ e, GcPreEncodePlan.encode_into (σ := σ) plan d = ok (.Ok (),e) ∧ e.val = layout p := by
  have total := layout_length p
  have small : Std.U32.max = 2 ^ 32 - 1 := by scalar_tac
  have w1 := whole.offsets; have w2 := whole.rank; have w3 := whole.edges; have w4 := whole.referenced; have w5 := whole.pinned; have w6 := whole.fdes
  have ln : ∀ {T : Type} (s : Slice T), s.len.val = s.val.length := fun s => by simp
  have sub : ∃ n, lift (Std.Usize.checked_sub p.offsets.len 1#usize) = ok (some n) ∧ n.val = p.offsets.val.length - 1 := by
    have spec := Std.Usize.checked_sub_bv_spec p.offsets.len 1#usize
    cases e : Std.Usize.checked_sub p.offsets.len 1#usize with
    | none => rw [e] at spec; have : p.offsets.len.val < 1 := spec; rw [ln] at this; omega
    | some n => rw [e] at spec; exact ⟨n,rfl,by have := spec.2.1; rw [ln] at this; simp only [UScalar.ofNatCore_val_eq] at this; omega⟩
  obtain ⟨n,r0,n0⟩ := sub
  have thin : ∀ v : Std.Usize, v.val < 2 ^ 32 → core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from v = ok (.Ok (UScalar.cast .U32 v)) ∧ (UScalar.cast .U32 v).val = v.val :=
    fun v h => ⟨CacheEncode.thin (by omega),cast32 (by omega)⟩
  obtain ⟨t0,c0⟩ := thin n (by omega)
  obtain ⟨t1,c1⟩ := thin p.edges.len (by rw [ln]; exact w3)
  obtain ⟨t2,c2⟩ := thin p.referenced.len (by rw [ln]; exact w4)
  obtain ⟨t3,c3⟩ := thin p.pinned.len (by rw [ln]; exact w5)
  obtain ⟨t4,c4⟩ := thin p.fdes.len (by rw [ln]; exact w6)
  rw [n0] at c0; rw [ln] at c1 c2 c3 c4
  rcases add_or p.referenced.len 1#usize with ⟨_,m,r1,mv⟩ | ⟨over,_⟩
  swap
  · rw [ln] at over; simp only [UScalar.ofNatCore_val_eq] at over; omega
  have same : p.rank.len = m := UScalar.eq_of_val_eq (by rw [ln,mv,ln,w2]; rfl)
  have next : ∀ (a n w : Std.Usize), a.val + n.val * w.val ≤ Std.Usize.max → ∃ m, bald_cache_gc_codec.after a n w = ok (some m) ∧ m.val = a.val + n.val * w.val :=
    fun a n w h => by
      obtain ⟨o,run,⟨m,rfl,mv⟩ | ⟨_,over⟩⟩ := after_exact a n w
      · exact ⟨m,run,mv⟩
      · omega
  obtain ⟨a1,q1,v1⟩ := next 24#usize p.referenced.len 8#usize (by rw [ln]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln] at v1; simp only [UScalar.ofNatCore_val_eq] at v1
  obtain ⟨a2,q2,v2⟩ := next a1 p.edges.len 4#usize (by rw [ln,v1]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v1] at v2; simp only [UScalar.ofNatCore_val_eq] at v2
  obtain ⟨a3,q3,v3⟩ := next a2 p.offsets.len 4#usize (by rw [ln,v2]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v2] at v3; simp only [UScalar.ofNatCore_val_eq] at v3
  obtain ⟨a4,q4,v4⟩ := next a3 p.rank.len 4#usize (by rw [ln,v3]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v3] at v4; simp only [UScalar.ofNatCore_val_eq] at v4
  obtain ⟨a5,q5,v5⟩ := next a4 p.pinned.len 4#usize (by rw [ln,v4]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v4] at v5; simp only [UScalar.ofNatCore_val_eq] at v5
  obtain ⟨a6,q6,v6⟩ := next a5 p.fdes.len 4#usize (by rw [ln,v5]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v5] at v6; simp only [UScalar.ofNatCore_val_eq] at v6
  obtain ⟨a7,q7,v7⟩ := next a6 p.personalities.len 4#usize (by rw [ln,v6]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [ln,v6] at v7; simp only [UScalar.ofNatCore_val_eq] at v7
  refine ⟨⟨p,UScalar.cast .U32 n,UScalar.cast .U32 p.edges.len,UScalar.cast .U32 p.referenced.len,UScalar.cast .U32 p.pinned.len,UScalar.cast .U32 p.fdes.len,a7⟩,?_,by rw [total]; exact v7,fun d dl => ?_⟩
  · unfold GcPreParts.encode_plan
    have eq : (p.rank.len != m) = false := by rw [same]; simp
    follow [↓known r0,↓known t0,↓known t1,↓known t2,↓known t3,↓known t4,↓known r1,eq,Bool.false_eq_true,↓reduceIte,↓known q1,↓known q2,↓known q3,↓known q4,↓known q5,↓known q6,↓known q7]
  obtain ⟨x1,y1,z1⟩ := casts.write8 p.referenced (by omega)
  obtain ⟨x2,y2,z2⟩ := casts.write4 p.edges (by omega)
  obtain ⟨x3,y3,z3⟩ := casts.write4 p.offsets (by omega)
  obtain ⟨x4,y4,z4⟩ := casts.write4 p.rank (by omega)
  obtain ⟨x5,y5,z5⟩ := casts.write4 p.pinned (by omega)
  obtain ⟨x6,y6,z6⟩ := casts.write4 p.fdes (by omega)
  obtain ⟨x7,y7,z7⟩ := casts.write4 p.personalities (by omega)
  obtain ⟨u1,b1,f1,g1,h1⟩ := field d 0#usize 4#usize (UScalar.cast .U32 n) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d1,e1⟩ : ∃ y, y = b1 (some (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 n)))) := ⟨_,rfl⟩
  rw [← e1] at h1
  have l1 : d1.val.length = d.val.length := by rw [h1,put_length]
  obtain ⟨u2,b2,f2,g2,h2⟩ := field d1 4#usize 8#usize (UScalar.cast .U32 p.edges.len) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d2,e2⟩ : ∃ y, y = b2 (some (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 p.edges.len)))) := ⟨_,rfl⟩
  rw [← e2] at h2
  have l2 : d2.val.length = d.val.length := by rw [h2,put_length,l1]
  obtain ⟨u3,b3,f3,g3,h3⟩ := field d2 8#usize 12#usize (UScalar.cast .U32 p.referenced.len) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d3,e3⟩ : ∃ y, y = b3 (some (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 p.referenced.len)))) := ⟨_,rfl⟩
  rw [← e3] at h3
  have l3 : d3.val.length = d.val.length := by rw [h3,put_length,l2]
  obtain ⟨u4,b4,f4,g4,h4⟩ := field d3 12#usize 16#usize (UScalar.cast .U32 p.pinned.len) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d4,e4⟩ : ∃ y, y = b4 (some (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 p.pinned.len)))) := ⟨_,rfl⟩
  rw [← e4] at h4
  have l4 : d4.val.length = d.val.length := by rw [h4,put_length,l3]
  obtain ⟨u5,b5,f5,g5,h5⟩ := field d4 16#usize 20#usize (UScalar.cast .U32 p.fdes.len) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d5,e5⟩ : ∃ y, y = b5 (some (Array.to_slice (core.num.U32.to_le_bytes (UScalar.cast .U32 p.fdes.len)))) := ⟨_,rfl⟩
  rw [← e5] at h5
  have l5 : d5.val.length = d.val.length := by rw [h5,put_length,l4]
  obtain ⟨u6,b6,f6,g6,h6⟩ := field d5 20#usize 24#usize (revisionWord p.lld) rfl (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨d6,e6⟩ : ∃ y, y = b6 (some (Array.to_slice (core.num.U32.to_le_bytes (revisionWord p.lld)))) := ⟨_,rfl⟩
  rw [← e6] at h6
  have l6 : d6.val.length = d.val.length := by rw [h6,put_length,l5]
  have s1 := words8_length p.referenced.val
  have s2 := words4_length p.edges.val; have s3 := words4_length p.offsets.val; have s4 := words4_length p.rank.val
  have s5 := words4_length p.pinned.val; have s6 := words4_length p.fdes.val; have s7 := words4_length p.personalities.val
  obtain ⟨d7,o7,p7,ov7,dv7⟩ := put_exact d6 24#usize x1 (by rw [z1]; simp only [UScalar.ofNatCore_val_eq]; omega)
  rw [z1] at ov7 dv7
  have l7 : d7.val.length = d.val.length := by rw [dv7,put_length,l6]
  simp only [UScalar.ofNatCore_val_eq] at ov7 dv7 h1 h2 h3 h4 h5 h6
  obtain ⟨d8,o8,p8,ov8,dv8⟩ := put_exact d7 o7 x2 (by rw [z2]; omega)
  rw [z2] at ov8 dv8
  have l8 : d8.val.length = d.val.length := by rw [dv8,put_length,l7]
  obtain ⟨d9,o9,p9,ov9,dv9⟩ := put_exact d8 o8 x3 (by rw [z3]; omega)
  rw [z3] at ov9 dv9
  have l9 : d9.val.length = d.val.length := by rw [dv9,put_length,l8]
  obtain ⟨d10,o10,p10,ov10,dv10⟩ := put_exact d9 o9 x4 (by rw [z4]; omega)
  rw [z4] at ov10 dv10
  have l10 : d10.val.length = d.val.length := by rw [dv10,put_length,l9]
  obtain ⟨d11,o11,p11,ov11,dv11⟩ := put_exact d10 o10 x5 (by rw [z5]; omega)
  rw [z5] at ov11 dv11
  have l11 : d11.val.length = d.val.length := by rw [dv11,put_length,l10]
  obtain ⟨d12,o12,p12,ov12,dv12⟩ := put_exact d11 o11 x6 (by rw [z6]; omega)
  rw [z6] at ov12 dv12
  have l12 : d12.val.length = d.val.length := by rw [dv12,put_length,l11]
  obtain ⟨d13,o13,p13,ov13,dv13⟩ := put_exact d12 o12 x7 (by rw [z7]; omega)
  rw [z7] at ov13 dv13
  refine ⟨d13,?_,?_⟩
  · unfold GcPreEncodePlan.encode_into
    have fit : (d.len != a7) = false := by
      have : d.len = a7 := UScalar.eq_of_val_eq (by rw [ln,v7,dl,total])
      rw [this]; simp
    have ends_ : o13 = a7 := UScalar.eq_of_val_eq (by rw [ov13,v7]; omega)
    simp only [global_simps]
    follow [revision_exact,fit,Bool.false_eq_true,↓reduceIte,↓known f1,↓known (allow_some u1),↓known (pass_ok u1),↓known g1,← e1,↓known f2,↓known (allow_some u2),↓known (pass_ok u2),↓known g2,← e2,↓known f3,↓known (allow_some u3),↓known (pass_ok u3),↓known g3,← e3,
      ↓known f4,↓known (allow_some u4),↓known (pass_ok u4),↓known g4,← e4,↓known f5,↓known (allow_some u5),↓known (pass_ok u5),↓known g5,← e5,↓known f6,↓known (allow_some u6),↓known (pass_ok u6),↓known g6,← e6,
      ↓known y1,↓known p7,↓known y2,↓known p8,↓known y3,↓known p9,↓known y4,↓known p10,↓known y5,↓known p11,↓known y6,↓known p12,↓known y7,↓known p13,↓known (then_run _),ends_,decide_true,core.option.Option.ok_or]
  · have cl : ∀ n, (count n).length = 4 := count_length
    rw [c0] at h1; rw [c1] at h2; rw [c2] at h3; rw [c3] at h4; rw [c4] at h5
    have hd : d6.val = CacheWrites.put d.val 0 (head p) := by
      rw [h6,h5,h4,h3,h2,h1]
      have j1 := put_put d.val (count (p.offsets.val.length - 1)) (count p.edges.val.length) 0 (by simp only [cl]; omega)
      simp only [cl,Nat.zero_add] at j1
      have j2 := put_put d.val (count (p.offsets.val.length - 1) ++ count p.edges.val.length) (count p.referenced.val.length) 0 (by simp only [List.length_append,cl]; omega)
      simp only [List.length_append,cl,Nat.zero_add] at j2
      have j3 := put_put d.val (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length) (count p.pinned.val.length) 0 (by simp only [List.length_append,cl]; omega)
      simp only [List.length_append,cl,Nat.zero_add] at j3
      have j4 := put_put d.val (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length ++ count p.pinned.val.length) (count p.fdes.val.length) 0 (by simp only [List.length_append,cl]; omega)
      simp only [List.length_append,cl,Nat.zero_add] at j4
      have j5 := put_put d.val (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length ++ count p.pinned.val.length ++ count p.fdes.val.length) (count (revisionWord p.lld).val) 0 (by simp only [List.length_append,cl]; omega)
      simp only [List.length_append,cl,Nat.zero_add] at j5
      rw [j1,j2,j3,j4]; exact j5
    have join : ∀ (x y : Bytes) (o : Nat), o = x.length → x.length + y.length ≤ d.val.length → CacheWrites.put (CacheWrites.put d.val 0 x) o y = CacheWrites.put d.val 0 (x ++ y) :=
      fun x y o h1 h2 => by have := put_put d.val x y 0 (by omega); rw [Nat.zero_add] at this; rw [h1]; exact this
    have hl := head_length p
    rw [dv13,dv12,dv11,dv10,dv9,dv8,dv7,hd]
    rw [join _ _ _ hl.symm (by omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    rw [join _ _ _ (by simp only [List.length_append]; omega) (by simp only [List.length_append]; omega)]
    exact put_all _ _ dl.symm

/-! ### Reading -/

/-- Tables for this linker mode with the requested section and bit set sizes. -/
structure Wanted (p : GcPreParts) (sections words : Nat) (lld : Bool) : Prop where
  whole : Whole p
  sections : p.offsets.val.length = sections + 1
  words : p.referenced.val.length = words
  mode : p.lld = lld

private theorem piece (x y z : Bytes) (a n : Nat) (ha : a = x.length) (hn : n = y.length) : part (x ++ (y ++ z)) a n = y := by
  subst ha hn
  simp only [part,Stub.field,List.drop_left',List.take_left']

/-- What the header of stored tables says. -/
private theorem told {d : Bytes} {p : GcPreParts} (w : Whole p) (is : d = layout p) : num d 0 4 = p.offsets.val.length - 1 ∧ num d 4 4 = p.edges.val.length ∧
    num d 8 4 = p.referenced.val.length ∧ num d 12 4 = p.pinned.val.length ∧ num d 16 4 = p.fdes.val.length ∧ num d 20 4 = (revisionWord p.lld).val := by
  have cl := count_length
  have go : ∀ (x z : Bytes) (n a : Nat), n < 2 ^ 32 → d = x ++ (count n ++ z) → a = x.length → num d a 4 = n := fun x z n a small e ha => by
    rw [num,e,piece x (count n) z a 4 ha (cl n).symm,count_value small]
  have form : d = count (p.offsets.val.length - 1) ++ (count p.edges.val.length ++ (count p.referenced.val.length ++ (count p.pinned.val.length ++ (count p.fdes.val.length ++ (count (revisionWord p.lld).val ++
      (words8 p.referenced.val ++ (words4 p.edges.val ++ (words4 p.offsets.val ++ (words4 p.rank.val ++ (words4 p.pinned.val ++ (words4 p.fdes.val ++ words4 p.personalities.val))))))))))) := by
    rw [is]; simp only [layout,head,List.append_assoc]
  refine ⟨go [] _ _ _ w.offsets.2 (by rw [List.nil_append]; exact form) rfl,?_,?_,?_,?_,?_⟩
  · exact go (count (p.offsets.val.length - 1)) _ _ _ w.edges form (by rw [cl])
  · exact go (count (p.offsets.val.length - 1) ++ count p.edges.val.length) _ _ _ w.referenced (by rw [form]; simp only [List.append_assoc]; rfl) (by simp only [List.length_append,cl])
  · exact go (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length) _ _ _ w.pinned (by rw [form]; simp only [List.append_assoc]; rfl) (by simp only [List.length_append,cl])
  · exact go (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length ++ count p.pinned.val.length) _ _ _ w.fdes (by rw [form]; simp only [List.append_assoc]; rfl) (by simp only [List.length_append,cl])
  · exact go (count (p.offsets.val.length - 1) ++ count p.edges.val.length ++ count p.referenced.val.length ++ count p.pinned.val.length ++ count p.fdes.val.length) _ (revisionWord p.lld).val _ (revisionWord p.lld).hBounds (by rw [form]; simp only [List.append_assoc]; rfl) (by simp only [List.length_append,cl])

private theorem num_count (d : Slice Std.U8) (a : Nat) (h : a + 4 ≤ d.val.length) : part d.val a 4 = count (num d.val a 4) := by
  refine unsigned_inj (by rw [part_length _ _ _ h,count_length]) ?_
  rw [count_value (num_lt _ _ 4)]; rfl

/-- **The reader gives the tables that the bytes store, and nothing else.** It refuses all other bytes. -/
theorem gc_read (casts : Casts σ) (d : Slice Std.U8) (sections words : Std.Usize) (lld : Bool) {b : Bool} (place : aligned (σ := σ) d = ok b) :
    ∃ o, GcPreParts.decode_for (σ := σ) d sections words lld = ok o ∧
      ((∃ p, o = some p ∧ d.val = layout p ∧ Wanted p sections.val words.val lld) ∨
        (o = none ∧ ¬ (b = true ∧ ∃ p, d.val = layout p ∧ Wanted p sections.val words.val lld))) := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  have facts : ∀ {p}, d.val = layout p → Wanted p sections.val words.val lld → num d.val 0 4 = sections.val ∧ num d.val 4 4 = p.edges.val.length ∧ num d.val 8 4 = words.val ∧
      num d.val 12 4 = p.pinned.val.length ∧ num d.val 16 4 = p.fdes.val.length ∧ num d.val 20 4 = (revisionWord lld).val ∧
      d.val.length = 24 + words.val * 8 + p.edges.val.length * 4 + (sections.val + 1) * 4 + (words.val + 1) * 4 + p.pinned.val.length * 4 + p.fdes.val.length * 4 + p.personalities.val.length * 4 :=
    fun {p} is w => by
      obtain ⟨a,b,c,e,f,g⟩ := told w.whole is
      rw [w.mode] at g
      have := w.sections; have := w.words; have := w.whole.rank; have l := layout_length p
      rw [← is] at l
      exact ⟨by omega,b,by omega,e,f,g,by rw [l]; omega⟩
  unfold GcPreParts.decode_for
  simp only [global_simps,revision_exact]
  by_cases long : 24 ≤ d.val.length
  swap
  · have t : d.len < 24#usize := by change d.len.val < 24; simpa using long
    exact ⟨none,by follow [t,↓reduceIte],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => by have := (facts is w).2.2.2.2.2.2; omega⟩⟩
  have t : ¬ d.len < 24#usize := by change ¬ d.len.val < 24; simpa using long
  have rd : ∀ a : Std.Usize, a.val + 4 ≤ 24 → bald_binary_read.read_u32_le d a = ok (some (w32 d a.val)) := fun a h => read32 d a (by omega)
  have g0 := rd 0#usize (by decide); have g4 := rd 4#usize (by decide); have g8 := rd 8#usize (by decide)
  have g12 := rd 12#usize (by decide); have g16 := rd 16#usize (by decide); have g20 := rd 20#usize (by decide)
  simp only [UScalar.ofNatCore_val_eq] at g0 g4 g8 g12 g16 g20
  by_cases rev : num d.val 20 4 = (revisionWord lld).val
  swap
  · have n : (w32 d 20 != revisionWord lld) = true := by
      have : w32 d 20 ≠ revisionWord lld := fun h => rev (by rw [← w32_val,h])
      simpa using this
    exact ⟨none,by follow [t,↓reduceIte,↓known g20,n],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => rev (facts is w).2.2.2.2.2.1⟩⟩
  have n : (w32 d 20 != revisionWord lld) = false := by
    have : w32 d 20 = revisionWord lld := UScalar.eq_of_val_eq (by rw [w32_val,rev])
    rw [this]; simp
  cases b with
  | false => exact ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place],.inr ⟨rfl,fun h => absurd h.1 (by decide)⟩⟩
  | true =>
  have cv : ∀ a, (UScalar.cast .Usize (w32 d a)).val = num d.val a 4 := fun a => by rw [count_val,w32_val]
  by_cases s1 : num d.val 0 4 = sections.val
  swap
  · have m : (UScalar.cast .Usize (w32 d 0) != sections) = true := by
      have : UScalar.cast .Usize (w32 d 0) ≠ sections := fun h => s1 (by rw [← cv,h])
      simpa using this
    exact ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,m],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => s1 (facts is w).1⟩⟩
  have e1 : UScalar.cast .Usize (w32 d 0) = sections := UScalar.eq_of_val_eq (by rw [cv,s1])
  have m1 : (sections != sections) = false := by simp
  by_cases s2 : num d.val 8 4 = words.val
  swap
  · have m : (UScalar.cast .Usize (w32 d 8) != words) = true := by
      have : UScalar.cast .Usize (w32 d 8) ≠ words := fun h => s2 (by rw [← cv,h])
      simpa using this
    exact ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,m],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => s2 (facts is w).2.2.1⟩⟩
  have e2 : UScalar.cast .Usize (w32 d 8) = words := UScalar.eq_of_val_eq (by rw [cv,s2])
  have m2 : (words != words) = false := by simp
  have room : ∀ {k : Nat}, d.val.length < k → (∀ p, d.val = layout p → Wanted p sections.val words.val lld → k ≤ d.val.length) →
      ¬ (true = true ∧ ∃ p, d.val = layout p ∧ Wanted p sections.val words.val lld) := fun h1 h2 ⟨_,p,is,w⟩ => by have := h2 p is w; omega
  obtain ⟨o,o1,r1,⟨x1,rfl,v1,i1,b1⟩ | ⟨rfl,short⟩⟩ := table_exact d 24#usize words 8#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    have := (facts is w).2.2.2.2.2.2; simp only [UScalar.ofNatCore_val_eq]; omega
  simp only [UScalar.ofNatCore_val_eq] at v1 i1 b1
  have c4 := cv 4; have c12 := cv 12; have c16 := cv 16
  obtain ⟨o,o2,r2,⟨x2,rfl,v2,i2,b2⟩ | ⟨rfl,short⟩⟩ := table_exact d o1 (UScalar.cast .Usize (w32 d 4)) 4#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    obtain ⟨_,f1,_,_,_,_,f2⟩ := facts is w; rw [c4,v1]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [c4,v1] at v2 i2; rw [c4] at b2
  simp only [UScalar.ofNatCore_val_eq] at v2 i2 b2
  rcases add_or sections 1#usize with ⟨_,n1,q1,nv1⟩ | ⟨over,q1⟩
  swap
  · rw [← e1] at q1
    refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => ?_⟩⟩
    have := (facts is w).2.2.2.2.2.2; simp only [UScalar.ofNatCore_val_eq] at over; omega
  simp only [UScalar.ofNatCore_val_eq] at nv1
  have q1 : lift (Std.Usize.checked_add (UScalar.cast .Usize (w32 d 0)) 1#usize) = ok (some n1) := by rw [e1]; exact q1
  obtain ⟨o,o3,r3,⟨x3,rfl,v3,i3,b3⟩ | ⟨rfl,short⟩⟩ := table_exact d o2 n1 4#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    obtain ⟨_,f1,_,_,_,_,f2⟩ := facts is w; rw [v2,nv1]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [nv1,v2] at v3 i3; rw [nv1] at b3
  simp only [UScalar.ofNatCore_val_eq] at v3 i3 b3
  rcases add_or words 1#usize with ⟨_,n2,q2,nv2⟩ | ⟨over,q2⟩
  swap
  · rw [← e2] at q2
    refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => ?_⟩⟩
    have := (facts is w).2.2.2.2.2.2; simp only [UScalar.ofNatCore_val_eq] at over; omega
  simp only [UScalar.ofNatCore_val_eq] at nv2
  have q2 : lift (Std.Usize.checked_add (UScalar.cast .Usize (w32 d 8)) 1#usize) = ok (some n2) := by rw [e2]; exact q2
  obtain ⟨o,o4,r4,⟨x4,rfl,v4,i4,b4⟩ | ⟨rfl,short⟩⟩ := table_exact d o3 n2 4#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2,↓known r4],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    obtain ⟨_,f1,_,_,_,_,f2⟩ := facts is w; rw [v3,nv2]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [nv2,v3] at v4 i4; rw [nv2] at b4
  simp only [UScalar.ofNatCore_val_eq] at v4 i4 b4
  obtain ⟨o,o5,r5,⟨x5,rfl,v5,i5,b5⟩ | ⟨rfl,short⟩⟩ := table_exact d o4 (UScalar.cast .Usize (w32 d 12)) 4#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2,↓known r4,↓known r5],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    obtain ⟨_,f1,_,f3,_,_,f2⟩ := facts is w; rw [v4,c12]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [c12,v4] at v5 i5; rw [c12] at b5
  simp only [UScalar.ofNatCore_val_eq] at v5 i5 b5
  obtain ⟨o,o6,r6,⟨x6,rfl,v6,i6,b6⟩ | ⟨rfl,short⟩⟩ := table_exact d o5 (UScalar.cast .Usize (w32 d 16)) 4#usize
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2,↓known r4,↓known r5,↓known r6],.inr ⟨rfl,room short fun p is w => ?_⟩⟩
    obtain ⟨_,f1,_,f3,f4,_,f2⟩ := facts is w; rw [v5,c16]; simp only [UScalar.ofNatCore_val_eq]; omega
  rw [c16,v5] at v6 i6; rw [c16] at b6
  simp only [UScalar.ofNatCore_val_eq] at v6 i6 b6
  obtain ⟨x7,r7,b7⟩ : ∃ r, core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) d ⟨o6⟩ = ok (some r) ∧ r.val = part d.val o6.val (d.val.length - o6.val) := by
    have h : o6.val ≤ d.val.length := by omega
    refine ⟨d.drop o6,by simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,h],?_⟩
    simp [part,Stub.field]
  have l7 : x7.val.length = d.val.length - o6.val := by rw [b7]; exact part_length _ _ _ (by omega)
  have test : core.num.Usize.is_multiple_of x7.len 4#usize = ok (decide (4 ∣ x7.val.length)) := by
    simp [core.num.Usize.is_multiple_of,UScalar.is_multiple_of,Nat.dvd_iff_mod_eq_zero]; rfl
  by_cases even : 4 ∣ x7.val.length
  swap
  · refine ⟨none,by follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2,↓known r4,↓known r5,↓known r6,↓known r7,↓known test,even,decide_false],.inr ⟨rfl,fun ⟨_,p,is,w⟩ => ?_⟩⟩
    obtain ⟨_,f1,_,f3,f4,_,f2⟩ := facts is w
    exact even ⟨p.personalities.val.length,by omega⟩
  obtain ⟨k,kv⟩ := even
  obtain ⟨y2,z2,w2⟩ := casts.read4 d x2 place o1.val _ (by omega) (by omega) b2
  obtain ⟨y1,z1,w1⟩ := casts.read8 d x1 place 24 _ (by decide) i1 b1
  obtain ⟨y3,z3,w3⟩ := casts.read4 d x3 place o2.val _ (by omega) (by omega) b3
  obtain ⟨y4,z4,w4⟩ := casts.read4 d x4 place o3.val _ (by omega) (by omega) b4
  obtain ⟨y5,z5,w5⟩ := casts.read4 d x5 place o4.val _ (by omega) (by omega) b5
  obtain ⟨y6,z6,w6⟩ := casts.read4 d x6 place o5.val _ (by omega) (by omega) b6
  obtain ⟨y7,z7,w7⟩ := casts.read4 d x7 place o6.val k (by omega) (by omega) (by rw [b7]; congr 1; omega)
  have lens : ∀ (x : Slice Std.U8) (y : Slice Std.U32) (a n : Nat), x.val = part d.val a (n * 4) → a + n * 4 ≤ d.val.length → x.val = words4 y.val → y.val.length = n := fun x y a n h1 h2 h3 => by
    have h4 := part_length d.val a (n * 4) h2
    rw [← h1,h3,words4_length] at h4; omega
  have n2' := lens x2 y2 _ _ b2 (by omega) w2; have n3' := lens x3 y3 _ _ b3 (by omega) w3; have n4' := lens x4 y4 _ _ b4 (by omega) w4
  have n5' := lens x5 y5 _ _ b5 (by omega) w5; have n6' := lens x6 y6 _ _ b6 (by omega) w6
  have n1' : y1.val.length = words.val := by
    have h4 := part_length d.val 24 (words.val * 8) i1
    rw [← b1,w1,words8_length] at h4; omega
  have low : ∀ a, num d.val a 4 < 2 ^ 32 := fun a => num_lt _ _ 4
  refine ⟨some ⟨lld,y2,y3,y1,y4,y5,y6,y7⟩,?_,.inl ⟨_,rfl,?_,⟨⟨⟨by simp only [n3']; omega,by simp only [n3']; have := low 0; omega⟩,by simp only [n4',n1'],by simp only [n2']; exact low _,by simp only [n1']; have := low 8; omega,by simp only [n5']; exact low _,by simp only [n6']; exact low _⟩,n3',n1',rfl⟩⟩⟩
  · have d4 : (4 ∣ x7.val.length) := ⟨k,kv⟩
    follow [t,↓reduceIte,↓known g20,n,Bool.false_eq_true,↓known place,↓known g0,↓known g4,↓known g8,↓known g12,↓known g16,e1,m1,e2,m2,↓known r1,↓known r2,↓known q1,↓known r3,↓known q2,↓known r4,↓known r5,↓known r6,↓known r7,↓known test,d4,decide_true,
      ↓known z1,↓known z2,↓known z3,↓known z4,↓known z5,↓known z6,↓known z7]
  · have join : ∀ a n b m, b = a + n → part d.val a n ++ part d.val b m = part d.val a (n + m) := fun a n b m h => by subst h; exact part_join _ _ _ _
    have c0 : count sections.val = part d.val 0 4 := by rw [num_count d 0 (by omega),s1]
    have c4 := num_count d 4 (by omega)
    have c8 : count words.val = part d.val 8 4 := by rw [num_count d 8 (by omega),s2]
    have c12 := num_count d 12 (by omega)
    have c16 := num_count d 16 (by omega)
    have c20 : count (revisionWord lld).val = part d.val 20 4 := by rw [num_count d 20 (by omega),rev]
    simp only [layout,head,n1',n2',n3',n5',n6',← w1,← w2,← w3,← w4,← w5,← w6,← w7,Nat.add_sub_cancel,c0,← c4,c8,← c12,← c16,c20]
    rw [b1,b2,b3,b4,b5,b6,b7,join 0 4 4 4 rfl,join 0 _ 8 4 rfl,join 0 _ 12 4 rfl,join 0 _ 16 4 rfl,join 0 _ 20 4 rfl,join 0 _ 24 _ rfl,join 0 _ _ _ (by omega),join 0 _ _ _ (by omega),
      join 0 _ _ _ (by omega),join 0 _ _ _ (by omega),join 0 _ _ _ (by omega),join 0 _ _ _ (by omega)]
    exact (part_all _ _ (by omega)).symm

/-- The convenience reader always asks for GNU mode. -/
theorem gc_default (d : Slice Std.U8) (sections words : Std.Usize) :
    GcPreParts.decode (σ := σ) d sections words = GcPreParts.decode_for (σ := σ) d sections words false := by
  rfl

/-- A GC table cannot be replayed under the other linker's frame rules. -/
theorem gc_wrong_mode (casts : Casts σ) (d : Slice Std.U8) (sections words : Std.Usize) (lld : Bool)
    {b : Bool} (place : aligned (σ := σ) d = ok b) {p : GcPreParts} (whole : Whole p)
    (bytes : d.val = layout p) (other : p.lld ≠ lld) :
    GcPreParts.decode_for (σ := σ) d sections words lld = ok none := by
  obtain ⟨o,read,⟨q,_,stored,wanted⟩ | ⟨rfl,_⟩⟩ := gc_read casts d sections words lld place
  · have same := layout_unique whole wanted.whole (bytes.symm.trans stored)
    exact (other (same ▸ wanted.mode)).elim
  · exact read

#print axioms layout_unique
#print axioms gc_written
#print axioms gc_read
#print axioms gc_default
#print axioms gc_wrong_mode
end CacheGc
