import CacheClaims
import CacheChecks
import CacheRows

/-! An entry as a link reads it: skipped if its checksum does not fit, and otherwise with the regions that it names. -/
open Aeneas Aeneas.Std Result
namespace CacheFound
open CacheImage CacheClaims CacheFields CacheChecks CacheRows bald_input_cache_writer bald_input_cache_writer.bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One round of the loop that blanks the fields which a relink rewrites. -/
private theorem blanks (e : Array Std.U8 152#usize) (a b : Std.Usize) (l : List (core.ops.range.Range Std.Usize)) (order : a.val ≤ b.val) (inside : b.val ≤ 152) :
    ∃ e' : Array Std.U8 152#usize, e'.val = blank e.val a.val (b.val - a.val) ∧
      entry_key_check_loop.body (⟨⟨a,b⟩ :: l⟩ : core.array.iter.IntoIter _ 4#usize) e = ok (.cont (⟨l⟩,e')) := by
  have len : e.val.length = 152 := by simp
  obtain ⟨⟨s,back⟩,cut,sv,sl,put⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a,b⟩ e.to_slice
    (by exact order) (by change b.val ≤ e.to_slice.val.length; simp [Array.to_slice]; exact inside))
  obtain ⟨z,fill,zl,zv⟩ := Straight.result (core.slice.Slice.fill.spec core.clone.CloneU8 s 0#u8 (by simp))
  have zlen : z.val.length = b.val - a.val := by
    have : s.val.length = b.val - a.val := sl
    rw [zv]; simpa [Slice.length] using this
  have whole : (back z).val = blank e.val a.val (b.val - a.val) := by
    rw [put,Slice.setSlice!_val]
    have fits : min z.val.length (e.val.length - a.val) = b.val - a.val := by omega
    have es : e.to_slice.val = e.val := by simp [Array.to_slice]
    have same : s.length = b.val - a.val := sl
    simp only [es,List.setSlice!,fits,blank]
    rw [zv,same]; simp
  have wl : (back z).val.length = 152 := by rw [whole,blank_length _ _ _ (by omega),len]
  refine ⟨Array.from_slice e (back z),?_,?_⟩
  · rw [← whole]
    simp [Array.from_slice,wl]
  · simp only [entry_key_check_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok,core.array.Array.index_mut,core.ops.index.IndexMutSlice,core.slice.index.Slice.index_mut,cut,fill]

private theorem masks (e : Array Std.U8 152#usize) : ∃ e' : Array Std.U8 152#usize, e'.val = masked e.val ∧
    entry_key_check_loop (⟨[⟨12#usize,16#usize⟩,⟨24#usize,32#usize⟩,⟨44#usize,48#usize⟩,⟨84#usize,88#usize⟩]⟩ : core.array.iter.IntoIter _ 4#usize) e = ok e' := by
  obtain ⟨e1,v1,r1⟩ := blanks e 12#usize 16#usize [⟨24#usize,32#usize⟩,⟨44#usize,48#usize⟩,⟨84#usize,88#usize⟩] (by decide) (by decide)
  obtain ⟨e2,v2,r2⟩ := blanks e1 24#usize 32#usize [⟨44#usize,48#usize⟩,⟨84#usize,88#usize⟩] (by decide) (by decide)
  obtain ⟨e3,v3,r3⟩ := blanks e2 44#usize 48#usize [⟨84#usize,88#usize⟩] (by decide) (by decide)
  obtain ⟨e4,v4,r4⟩ := blanks e3 84#usize 88#usize [] (by decide) (by decide)
  refine ⟨e4,by rw [v4,v3,v2,v1]; rfl,?_⟩
  have stop : entry_key_check_loop.body (⟨[]⟩ : core.array.iter.IntoIter _ 4#usize) e4 = ok (.done e4) := by
    simp only [entry_key_check_loop.body,core.array.iter.IntoIter.next,uncurry,bind_ok,bind_tc_ok]
  rw [entry_key_check_loop,loop.eq_def]; simp only [r1,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r2,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r3,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [r4,bind_ok,bind_tc_ok]
  rw [loop.eq_def]; simp only [stop,bind_ok,bind_tc_ok]

theorem key_exact {hash : Checksum} (is : Checks σ hash) (d : Slice Std.U8) (i : Nat) (a : Std.Usize) (av : a.val = entryAt i) (path : Slice Std.U8)
    (room : entryAt i + 152 ≤ d.val.length) :
    entry_key_check (σ := σ) d a path = ok (some ⟨keyCheck hash (slot d.val i) path.val⟩) := by
  obtain ⟨o,run,spec⟩ := region_exact d a 152#usize
  rw [ite_eq_left (by rw [av]; exact room)] at spec
  obtain ⟨r,rfl,rv⟩ := spec
  have len : r.val.length = 152 := by rw [rv]; exact part_length _ _ _ (by rw [av]; exact room)
  obtain ⟨e,copy,ev⟩ := Stub.array (n := 152#usize) r len
  obtain ⟨m,mv,mask⟩ := masks e
  have ms : (Array.to_slice m).val = masked (slot d.val i) := by
    have : (Array.to_slice m).val = m.val := by simp [Array.to_slice]
    rw [this,mv,ev,rv,av]; rfl
  have h1 := is path
  have h2 := is (Array.to_slice m)
  rw [ms] at h2
  have list : (Array.make 4#usize [(⟨12#usize,16#usize⟩ : core.ops.range.Range Std.Usize),⟨24#usize,32#usize⟩,⟨44#usize,48#usize⟩,⟨84#usize,88#usize⟩]).val =
    [⟨12#usize,16#usize⟩,⟨24#usize,32#usize⟩,⟨44#usize,48#usize⟩,⟨84#usize,88#usize⟩] := by simp [Array.make]
  unfold entry_key_check
  simp only [global_simps]
  follow [↓known run,↓known copy,ok_option,core.array.iter.IntoIter.into_iter,list,↓known mask,↓known h1,↓known h2]
  rfl

/-- What rustc says about the two records in the tables: `symbol` bytes for a global symbol, at multiples of `align`. -/
structure Layout (σ : Type) [Foreign σ] [Calls σ] (symbol align : Nat) : Prop where
  size : ∃ n, core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok n ∧ n.val = symbol
  aligned : ∃ n, core.mem.align_of (σ := σ) bald_input_facts.member.GsymMeta = ok n ∧ n.val = align
  length : core.mem.align_of (σ := σ) (bald_input_types.SectionNameLength (σ := σ)) = ok 4#usize

theorem times (n w : Std.Usize) : ∃ o, lift (Std.Usize.checked_mul n w) = ok o ∧
    ((∃ m, o = some m ∧ m.val = n.val * w.val) ∨ o = none ∧ Std.Usize.max < n.val * w.val) := by
  have spec := Std.Usize.checked_mul_bv_spec n w
  refine ⟨_,rfl,?_⟩
  cases e : Std.Usize.checked_mul n w with
  | none => rw [e] at spec; exact .inr ⟨rfl,spec⟩
  | some m => rw [e] at spec; exact .inl ⟨m,rfl,spec.2.1⟩

private theorem place (d : Slice Std.U8) (a n k : Std.Usize) (t : Table) (width : Nat) (at_ : a.val = t.at_) (count : n.val = t.count * width) :
    ∃ o, aligned d a n k = ok o ∧
      ((∃ r, o = some r ∧ r.val = Table.bytes d.val width t ∧ Within d.val width k.val t) ∨ o = none ∧ ¬ Within d.val width k.val t) := by
  obtain ⟨o,run,spec⟩ := aligned_exact d a n k
  refine ⟨o,run,?_⟩
  rw [at_,count] at spec
  split_ifs at spec with fits
  · obtain ⟨r,rfl,rv⟩ := spec; exact .inl ⟨r,rfl,rv,fits⟩
  · exact .inr ⟨spec,fits⟩

theorem check_at (d : Slice Std.U8) (i : Nat) (a k : Std.Usize) (av : a.val = entryAt i) (small : k.val + 4 ≤ 152) (room : entryAt i + 152 ≤ d.val.length) :
    ∃ v : Std.U32, (∃ b, a + k = ok b ∧ Std.Usize.wrapping_add a k = b ∧ bald_binary_read.read_u32_le d b = ok (some v)) ∧ v.val = num (slot d.val i) k.val 4 := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨b,add,wadd,bv⟩ := Straight.plusSize a k (by omega)
  refine ⟨w32 d b.val,⟨b,add,wadd,read32 d b (by omega)⟩,?_⟩
  rw [w32_val,bv,av]
  simp only [num,slot]
  rw [part_part _ _ _ _ _ (by exact small)]

/-- The regions of an entry and its checksums are those of its input. -/
structure Found (symbol align : Nat) (d : Slice Std.U8) (i : Nat) (x : CacheRow) : Prop where
  place : x.offset.val = entryAt i
  row : Row (slot d.val i) (entryOf x.record)
  bounded : Bounded symbol align d.val (entryOf x.record)
  regions : (⟨entryOf x.record,x.regions.path.val,[x.regions.meta.val,x.regions.sig.val,x.regions.seclens.val],
    [x.regions.gcpre.val,x.regions.mergescan.val],x.regions.patch.val⟩ : Input) = input symbol d.val (entryOf x.record)
  names : x.checks.names.val = num (slot d.val i) 100 4
  tables : x.checks.tables.val = num (slot d.val i) 68 4
  patch : x.checks.patch.val = num (slot d.val i) 84 4

def pathFits (d : Slice Std.U8) (r : Entry) : Prop := r.path.at_ + r.path.count ≤ d.val.length

/-- **What `row_at` returns, for any bytes.** An entry that reaches outside of the file fails the whole cache. One whose
checksum does not fit is skipped. Any other is given with its regions. -/
theorem row_exact {hash : Checksum} (is : Checks σ hash) {symbol align : Nat} (layout : Layout σ symbol align) (d : Slice Std.U8) (i : Std.Usize) :
    ∃ o, row_at (σ := σ) d i = ok o ∧
      ((∃ x, o = some (some x) ∧ entryAt i.val + 152 ≤ d.val.length ∧ Found symbol align d i.val x ∧
          (keyCheck hash (slot d.val i.val) x.regions.path.val).toNat = num (slot d.val i.val) 44 4) ∨
        (∃ r, o = some none ∧ entryAt i.val + 152 ≤ d.val.length ∧ Row (slot d.val i.val) r ∧ pathFits d r ∧
          (keyCheck hash (slot d.val i.val) (Table.bytes d.val 1 r.path)).toNat ≠ num (slot d.val i.val) 44 4) ∨
        (o = none ∧ ¬ (entryAt i.val + 152 ≤ d.val.length ∧ Fits (slot d.val i.val) ∧ ∀ r, Row (slot d.val i.val) r → pathFits d r ∧ Bounded symbol align d.val r))) := by
  obtain ⟨o,dec,spec⟩ := entry_read d i
  unfold row_at
  simp only [global_simps]
  rcases spec with ⟨e,rfl,room,at_,row⟩ | ⟨rfl,out⟩
  swap
  · exact ⟨none,by
    follow [↓known dec],.inr (.inr ⟨rfl,fun ⟨a,b,_⟩ => out ⟨a,b⟩⟩)⟩
  obtain ⟨p,path,pspec⟩ := region_exact d e.record.path_offset e.record.path_len
  split_ifs at pspec with inside
  swap
  · subst pspec
    exact ⟨none,by
    follow [↓known dec,↓known path],.inr (.inr ⟨rfl,fun ⟨_,_,all⟩ => inside (all _ row).1⟩)⟩
  obtain ⟨p,rfl,pv⟩ := pspec
  have pv : p.val = Table.bytes d.val 1 (entryOf e.record).path := by rw [pv]; simp [Table.bytes,entryOf]
  have key := key_exact is d i.val e.wire_offset at_ p room
  obtain ⟨k,⟨b,add,wadd,read⟩,kv⟩ := check_at d i.val e.wire_offset 44#usize at_ (by decide) room
  have wadd' : lift (Std.Usize.wrapping_add e.wire_offset 44#usize) = ok b := congrArg ok wadd
  by_cases same : (⟨keyCheck hash (slot d.val i.val) p.val⟩ : Std.U32) = k
  swap
  · have diff : ((⟨keyCheck hash (slot d.val i.val) p.val⟩ : Std.U32) != k) = true := by simpa using same
    refine ⟨some none,by
      follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,diff,↓reduceIte],.inr (.inl ⟨_,rfl,room,row,inside,fun h => same ?_⟩)⟩
    rw [← pv] at h
    exact UScalar.eq_of_val_eq (by rw [kv]; exact h)
  have fit : ((⟨keyCheck hash (slot d.val i.val) p.val⟩ : Std.U32) != k) = false := by simpa using same
  have refuse : ¬ Bounded symbol align d.val (entryOf e.record) → ¬ (entryAt i.val + 152 ≤ d.val.length ∧ Fits (slot d.val i.val) ∧
      ∀ r, Row (slot d.val i.val) r → pathFits d r ∧ Bounded symbol align d.val r) := fun no ⟨_,_,all⟩ => no (all _ row).2
  obtain ⟨w,size,wv⟩ := layout.size
  obtain ⟨g,unit,gv⟩ := layout.aligned
  have top : d.val.length ≤ Std.Usize.max := d.property
  have big : ∀ {t : Table} {width al n : Nat}, n = t.count * width → Std.Usize.max < n → ¬ Within d.val width al t := fun h m ⟨r,_⟩ => by omega
  obtain ⟨o,m1,s1⟩ := times e.record.metadata_count w
  rcases s1 with ⟨n1,rfl,v1⟩ | ⟨rfl,v1⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1],
      .inr (.inr ⟨rfl,refuse fun h => big (by rw [wv]; rfl) v1 h.names⟩)⟩
  obtain ⟨o,m2,s2⟩ := times e.record.signature_count w
  rcases s2 with ⟨n2,rfl,v2⟩ | ⟨rfl,v2⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2],
      .inr (.inr ⟨rfl,refuse fun h => big (by rw [wv]; rfl) v2 h.signatures⟩)⟩
  obtain ⟨o,m3,s3⟩ := times e.record.section_lengths_count 4#usize
  rcases s3 with ⟨n3,rfl,v3⟩ | ⟨rfl,v3⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3],
      .inr (.inr ⟨rfl,refuse fun h => big rfl v3 h.lengths⟩)⟩
  obtain ⟨o,a1,t1⟩ := place d e.record.metadata_offset n1 g (entryOf e.record).names symbol rfl (by rw [v1,wv]; rfl)
  rcases t1 with ⟨r1,rfl,b1,c1⟩ | ⟨rfl,c1⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1],.inr (.inr ⟨rfl,refuse fun h => c1 (gv ▸ h.names)⟩)⟩
  obtain ⟨o,a2,t2⟩ := place d e.record.signature_offset n2 g (entryOf e.record).signatures symbol rfl (by rw [v2,wv]; rfl)
  rcases t2 with ⟨r2,rfl,b2,c2⟩ | ⟨rfl,c2⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1,↓known a2],.inr (.inr ⟨rfl,refuse fun h => c2 (gv ▸ h.signatures)⟩)⟩
  obtain ⟨o,a3,t3⟩ := place d e.record.section_lengths_offset n3 4#usize (entryOf e.record).lengths 4 rfl v3
  have four := layout.length
  rcases t3 with ⟨r3,rfl,b3,c3⟩ | ⟨rfl,c3⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1,↓known a2,↓known four,↓known a3],.inr (.inr ⟨rfl,refuse fun h => c3 h.lengths⟩)⟩
  obtain ⟨o,a4,t4⟩ := place d e.record.gc_precompute_offset e.record.gc_precompute_len 8#usize (entryOf e.record).reach 1 rfl (by simp [entryOf])
  rcases t4 with ⟨r4,rfl,b4,c4⟩ | ⟨rfl,c4⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1,↓known a2,↓known four,↓known a3,↓known a4],.inr (.inr ⟨rfl,refuse fun h => c4 h.reach⟩)⟩
  obtain ⟨o,a5,t5⟩ := place d e.record.merge_scan_offset e.record.merge_scan_len 8#usize (entryOf e.record).merged 1 rfl (by simp [entryOf])
  rcases t5 with ⟨r5,rfl,b5,c5⟩ | ⟨rfl,c5⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1,↓known a2,↓known four,↓known a3,↓known a4,↓known a5],.inr (.inr ⟨rfl,refuse fun h => c5 h.merged⟩)⟩
  obtain ⟨o,a6,t6⟩ := place d e.record.patch_offset e.record.patch_len 8#usize (entryOf e.record).patch 1 rfl (by simp [entryOf])
  rcases t6 with ⟨r6,rfl,b6,c6⟩ | ⟨rfl,c6⟩
  swap
  · exact ⟨none,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,↓known unit,↓known a1,↓known a2,↓known four,↓known a3,↓known a4,↓known a5,↓known a6],.inr (.inr ⟨rfl,refuse fun h => c6 h.patch⟩)⟩
  obtain ⟨k1,⟨_,add1,wadd1,read1⟩,kv1⟩ := check_at d i.val e.wire_offset 100#usize at_ (by decide) room
  obtain ⟨k2,⟨_,add2,wadd2,read2⟩,kv2⟩ := check_at d i.val e.wire_offset 68#usize at_ (by decide) room
  obtain ⟨k3,⟨_,add3,wadd3,read3⟩,kv3⟩ := check_at d i.val e.wire_offset 84#usize at_ (by decide) room
  have wadd1 : lift (Std.Usize.wrapping_add e.wire_offset 100#usize) = ok _ := congrArg ok wadd1
  have wadd2 : lift (Std.Usize.wrapping_add e.wire_offset 68#usize) = ok _ := congrArg ok wadd2
  have wadd3 : lift (Std.Usize.wrapping_add e.wire_offset 84#usize) = ok _ := congrArg ok wadd3
  have bounded : Bounded symbol align d.val (entryOf e.record) :=
    ⟨⟨by simpa [entryOf] using inside,one_dvd _⟩,gv ▸ c1,gv ▸ c2,c3,c4,c5,c6⟩
  refine ⟨_,by
    follow [↓known dec,↓known path,↓known key,↓known add,↓known wadd',↓known read,fit,Bool.false_eq_true,↓reduceIte,↓known size,↓known m1,↓known m2,↓known m3,
      ↓known unit,↓known a1,↓known a2,↓known four,↓known a3,↓known a4,↓known a5,↓known a6,↓known add1,↓known wadd1,↓known read1,↓known add2,↓known wadd2,↓known read2,
      ↓known add3,↓known wadd3,↓known read3]
    rfl,.inl ⟨_,rfl,room,⟨at_,row,bounded,?_,kv1,kv2,kv3⟩,?_⟩⟩
  · simp only [input,pv,b1,b2,b3,b4,b5,b6]
  · exact (congrArg UScalar.val same).trans kv

#print axioms key_exact
#print axioms row_exact
end CacheFound
