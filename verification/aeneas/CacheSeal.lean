import CacheFound
import CacheEncode

/-! The checksums of an entry as the shipped code stores them, once every region is in its place. -/
open Aeneas Aeneas.Std Result
namespace CacheSeal
open CacheImage CacheClaims CacheFields CacheWrites CacheChecks CacheRows CacheFound CacheEncode bald_input_cache_format
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem masked_get (b : Bytes) (len : b.length = 152) (i : Nat) : (masked b)[i]? =
    if (12 ≤ i ∧ i < 16) ∨ (24 ≤ i ∧ i < 32) ∨ (44 ≤ i ∧ i < 48) ∨ (84 ≤ i ∧ i < 88) then some 0#u8 else b[i]? := by
  have l1 := blank_length b 12 4 (by omega)
  have l2 := blank_length (blank b 12 4) 24 8 (by omega)
  have l3 := blank_length (blank (blank b 12 4) 24 8) 44 4 (by omega)
  unfold masked
  rw [blank_get _ _ _ _ (by omega),blank_get _ _ _ _ (by omega),blank_get _ _ _ _ (by omega),blank_get _ _ _ _ (by omega)]
  split_ifs <;> first | rfl | omega

/-- Storing inside of a part. -/
theorem put_part (d x : Bytes) (a n k : Nat) (inside : k + x.length ≤ n) (room : a + n ≤ d.length) : part (put d (a + k) x) a n = put (part d a n) k x := by
  have len := part_length d a n room
  apply List.ext_getElem?
  intro j
  rw [put_get _ _ _ (by omega)]
  simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get d (a + k) x (by omega)]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

/-- The checksum of an entry does not cover itself. -/
theorem masked_put (b x : Bytes) (len : b.length = 152) (lx : x.length = 4) : masked (put b 44 x) = masked b := by
  apply List.ext_getElem?
  intro i
  rw [masked_get _ (by rw [put_length,len]),masked_get _ len,put_get _ _ _ (by omega)]
  split_ifs <;> first | rfl | omega

/-- The fields of an entry are apart from its four checksums. -/
theorem row_keep {b c : Bytes} {r : Entry} (row : Row b r)
    (keep : ∀ a n, (a + n ≤ 44 ∨ 48 ≤ a) → (a + n ≤ 68 ∨ 72 ≤ a) → (a + n ≤ 84 ∨ 88 ≤ a) → (a + n ≤ 100 ∨ 104 ≤ a) → part c a n = part b a n) : Row c r := by
  have k : ∀ a n, (a + n ≤ 44 ∨ 48 ≤ a) → (a + n ≤ 68 ∨ 72 ≤ a) → (a + n ≤ 84 ∨ 88 ≤ a) → (a + n ≤ 100 ∨ 104 ≤ a) → num c a n = num b a n :=
    fun a n h1 h2 h3 h4 => by rw [num,keep a n h1 h2 h3 h4,num]
  obtain ⟨a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13,a14⟩ := row
  constructor <;> simp (disch := decide) only [k, *]

/-- A region of the file that starts behind entry `i`. -/
structure Region (d : Bytes) (i width : Nat) (t : Table) : Prop where
  inside : t.at_ + t.count * width ≤ d.length
  behind : entryAt i + 152 ≤ t.at_

structure Regions (symbol : Nat) (d : Bytes) (i : Nat) (r : Entry) : Prop where
  path : Region d i 1 r.path
  names : Region d i symbol r.names
  signatures : Region d i symbol r.signatures
  lengths : Region d i 4 r.lengths
  reach : Region d i 1 r.reach
  merged : Region d i 1 r.merged
  patch : Region d i 1 r.patch

private theorem region (d : Slice Std.U8) (i : Nat) (a n : Std.Usize) (t : Table) (width : Nat) (at_ : a.val = t.at_) (count : n.val = t.count * width)
    (is : Region d.val i width t) : ∃ r, CacheEntryRecord.seal_at.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeOptionShared1SliceU8.call d (a,n) = ok (some r) ∧ r.val = Table.bytes d.val width t := by
  obtain ⟨o,run,spec⟩ := region_exact d a n
  rw [at_,count,ite_eq_left is.inside] at spec
  obtain ⟨r,rfl,rv⟩ := spec
  refine ⟨r,?_,rv⟩
  have same : ∀ o, CacheEntryRecord.seal_at.closure.Insts.CoreOpsFunctionFnPairUsizeUsizeOptionShared1SliceU8.call d (a,n) = o ↔ region_path d a n = o := fun o => Iff.rfl
  exact (same _).mpr run

private theorem product {n w : Std.Usize} {k : Nat} (fits : n.val * w.val ≤ k) (top : k ≤ Std.Usize.max) :
    ∃ m, lift (Std.Usize.checked_mul n w) = ok (some m) ∧ m.val = n.val * w.val := by
  obtain ⟨o,run,⟨m,rfl,mv⟩ | ⟨_,big⟩⟩ := times n w
  · exact ⟨m,run,mv⟩
  · omega

/-- **What `seal_at` stores**: the checksums of an entry, in which all of its regions are bound. -/
theorem seal_exact {hash : Checksum} (is : Checks σ hash) {symbol : Std.Usize} (size : core.mem.size_of (σ := σ) bald_input_facts.member.GsymMeta = ok symbol)
    (d : Slice Std.U8) (i : Std.Usize) (seed : Option Std.U32) (seeded : ∀ s, seed = some s → s = ⟨hash (keys d.val)⟩) (room : entryAt i.val + 152 ≤ d.val.length)
    (fits : Fits (slot d.val i.val)) (r : Entry) (row : Row (slot d.val i.val) r) (regions : Regions symbol.val d.val i.val r) :
    ∃ e, CacheEntryRecord.seal_at (σ := σ) d i seed = ok (some (),e) ∧ e.val.length = d.val.length ∧
      (∀ a n, a + n ≤ entryAt i.val ∨ entryAt i.val + 152 ≤ a → part e.val a n = part d.val a n) ∧ Row (slot e.val i.val) r ∧
      (keyCheck hash (slot e.val i.val) (Table.bytes d.val 1 r.path)).toNat = num (slot e.val i.val) 44 4 ∧
      (namesCheck hash (input symbol.val d.val r).names).toNat = num (slot e.val i.val) 100 4 ∧
      (tableCheck hash (keys d.val) (input symbol.val d.val r).names (input symbol.val d.val r).rest).toNat = num (slot e.val i.val) 68 4 ∧
      (hash (input symbol.val d.val r).patch).toNat = num (slot e.val i.val) 84 4 := by
  have top : d.val.length ≤ Std.Usize.max := d.property
  obtain ⟨o,dec,⟨x,rfl,_,at_,row'⟩ | ⟨_,no⟩⟩ := entry_read d i
  swap
  · exact absurd ⟨room,fits⟩ no
  obtain rfl := row_unique row' row
  have entries := entries_offset
  simp only [global_simps] at entries
  have long : 8456 ≤ d.val.length := by simp only [entryAt,entriesAt,headerLength,keysLength,entryLength] at room; omega
  obtain ⟨o,kget,kspec⟩ := get_exact d 248#usize 8456#usize
  rw [ite_eq_left ⟨by decide,long⟩] at kspec
  obtain ⟨ks,rfl,kv⟩ := kspec
  have kv : ks.val = keys d.val := kv
  obtain ⟨n1,m1,v1⟩ := product (n := x.record.metadata_count) (w := symbol) (k := d.val.length) (by have := regions.names.inside; simp only [entryOf] at this; omega) top
  obtain ⟨n2,m2,v2⟩ := product (n := x.record.signature_count) (w := symbol) (k := d.val.length) (by have := regions.signatures.inside; simp only [entryOf] at this; omega) top
  obtain ⟨n3,m3,v3⟩ := product (n := x.record.section_lengths_count) (w := 4#usize) (k := d.val.length) (by have := regions.lengths.inside; simp only [entryOf] at this; exact Nat.le_trans (Nat.le_add_left _ _) this) top
  obtain ⟨r1,a1,b1⟩ := region d i.val x.record.metadata_offset n1 _ symbol.val rfl v1 regions.names
  obtain ⟨r2,a2,b2⟩ := region d i.val x.record.signature_offset n2 _ symbol.val rfl v2 regions.signatures
  obtain ⟨r3,a3,b3⟩ := region d i.val x.record.section_lengths_offset n3 _ 4 rfl v3 regions.lengths
  obtain ⟨r4,a4,b4⟩ := region d i.val x.record.gc_precompute_offset x.record.gc_precompute_len _ 1 rfl (by simp [entryOf]) regions.reach
  obtain ⟨r5,a5,b5⟩ := region d i.val x.record.merge_scan_offset x.record.merge_scan_len _ 1 rfl (by simp [entryOf]) regions.merged
  obtain ⟨r6,a6,b6⟩ := region d i.val x.record.patch_offset x.record.patch_len _ 1 rfl (by simp [entryOf]) regions.patch
  have names := names_exact is r1 r2 r3
  have seedRun : core.option.Option.unwrap_or_else (CacheEntryRecord.seal_at.closure_1.Insts.CoreOpsFunctionFnOnceTupleU32 (σ := σ)) seed ks = ok ⟨hash (keys d.val)⟩ := by
    cases seed with
    | some s => rw [seeded s rfl]; rfl
    | none =>
      have := is ks
      rw [kv] at this
      exact this
  have tables := tables_exact is [r1.val,r2.val,r3.val] (keys d.val) r4 r5
  have patch := is r6
  have n1' : [r1.val,r2.val,r3.val] = (input symbol.val d.val (entryOf x.record)).names := by rw [b1,b2,b3]; rfl
  have n2' : [r4.val,r5.val] = (input symbol.val d.val (entryOf x.record)).rest := by rw [b4,b5]; rfl
  have n3' : r6.val = (input symbol.val d.val (entryOf x.record)).patch := b6
  -- The three checksums of the regions.
  have sum := Std.Usize.checked_add_bv_spec x.wire_offset 152#usize
  cases e : Std.Usize.checked_add x.wire_offset 152#usize with
  | none => rw [e] at sum; have : Std.Usize.max < x.wire_offset.val + 152 := sum; omega
  | some m =>
  rw [e] at sum
  have mv : m.val = x.wire_offset.val + 152 := sum.2.1
  have e : lift (Std.Usize.checked_add x.wire_offset 152#usize) = ok (some m) := congrArg ok e
  obtain ⟨b,back,cut,bv,set⟩ := get_mut_exact d x.wire_offset m (by omega) (by omega)
  rw [mv,Nat.add_sub_cancel_left,at_] at bv
  have bv : b.val = slot d.val i.val := bv
  have l0 : b.val.length = 152 := by rw [bv]; exact part_length _ _ _ room
  obtain ⟨w1,s1,e1⟩ := put32 b 100#usize ⟨namesCheck hash [r1.val,r2.val,r3.val]⟩ (by rw [l0]; decide)
  have l1 : w1.val.length = 152 := by rw [e1,put_length,l0]
  obtain ⟨w2,s2,e2⟩ := put32 w1 68#usize ⟨tableCheck hash (keys d.val) [r1.val,r2.val,r3.val] [r4.val,r5.val]⟩ (by rw [l1]; decide)
  have l2 : w2.val.length = 152 := by rw [e2,put_length,l1]
  obtain ⟨w3,s3,e3⟩ := put32 w2 84#usize ⟨hash r6.val⟩ (by rw [l2]; decide)
  have l3 : w3.val.length = 152 := by rw [e3,put_length,l2]
  obtain ⟨d1,def1⟩ : ∃ y, y = back (some w3) := ⟨_,rfl⟩
  have dv : d1.val = put d.val (entryAt i.val) w3.val := by rw [def1,set w3 (by omega),at_]
  have dl : d1.val.length = d.val.length := by rw [dv,put_length]
  have fit : entryAt i.val + w3.val.length ≤ d.val.length := by omega
  have slot1 : slot d1.val i.val = w3.val := by
    have := part_self d.val (entryAt i.val) w3.val fit
    rw [l3] at this; rw [slot,dv]; exact this
  -- The entry with its path.
  obtain ⟨o,path,pspec⟩ := region_exact d1 x.record.path_offset x.record.path_len
  have inside := regions.path.inside
  have behind := regions.path.behind
  simp only [entryOf,Nat.mul_one] at inside behind
  rw [dl,ite_eq_left inside] at pspec
  obtain ⟨p,rfl,pv⟩ := pspec
  have pv : p.val = Table.bytes d.val 1 (entryOf x.record).path := by
    rw [pv,dv,part_other _ _ _ _ _ fit (.inr (by omega))]; simp [Table.bytes,entryOf]
  have key := key_exact is d1 i.val x.wire_offset at_ p (by omega)
  obtain ⟨k,add,wadd,kv'⟩ := Straight.plusSize x.wire_offset 44#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have kv' : k.val = entryAt i.val + 44 := by rw [kv',at_]; rfl
  have wadd : lift (Std.Usize.wrapping_add x.wire_offset 44#usize) = ok k := congrArg ok wadd
  obtain ⟨f,s4,e4⟩ := put32 d1 k ⟨keyCheck hash (slot d1.val i.val) p.val⟩ (by omega)
  have fl : f.val.length = d.val.length := by rw [e4,put_length,dl]
  have room4 : k.val + (le32 ⟨keyCheck hash (slot d1.val i.val) p.val⟩).length ≤ d1.val.length := by rw [le32_length]; omega
  have slot2 : slot f.val i.val = put w3.val 44 (le32 ⟨keyCheck hash (slot d1.val i.val) p.val⟩) := by
    rw [← slot1]
    simp only [slot,e4,kv']
    exact put_part d1.val _ (entryAt i.val) 152 44 (by rw [le32_length]; decide) (by omega)
  have other : ∀ a n, (a + n ≤ 44 ∨ 48 ≤ a) → part (slot f.val i.val) a n = part w3.val a n := fun a n h => by
    rw [slot2,part_other _ _ _ _ _ (by rw [le32_length]; omega) (by rw [le32_length]; exact h)]
  have key4 : num (slot f.val i.val) 44 4 = (keyCheck hash w3.val p.val).toNat := by rw [slot2,num_self32 _ _ _ (by omega),slot1]; rfl
  refine ⟨f,?_,fl,fun a n apart => ?_,row_keep row fun a n h1 h2 h3 h4 => ?_,?_,?_,?_,?_⟩
  · unfold CacheEntryRecord.seal_at
    simp only [global_simps]
    follow [↓known dec,↓known entries,↓known kget,↓known size,↓known m1,↓known a1,↓known m2,↓known a2,↓known m3,↓known a3,↓known names,↓known seedRun,↓known a4,↓known a5,↓known tables,
      ↓known a6,↓known patch,↓known e,↓known cut,↓known (branch_some b),↓known s1,↓known s2,↓known s3,← def1,↓known path,↓known key,↓known add,↓known wadd,↓known s4]
  · rw [e4,part_other _ _ _ _ _ room4 (by rw [le32_length]; omega),dv,part_other _ _ _ _ _ fit (by omega)]
  · rw [other a n h1,e3,part_other _ _ _ _ _ (by rw [le32_length,l2]; decide) (by rw [le32_length]; exact h3),e2,
      part_other _ _ _ _ _ (by rw [le32_length,l1]; decide) (by rw [le32_length]; exact h2),e1,part_other _ _ _ _ _ (by rw [le32_length,l0]; decide) (by rw [le32_length]; exact h4),bv]
  · rw [key4,← pv]
    unfold keyCheck
    rw [slot2,masked_put _ _ l3 (le32_length _)]
  · rw [num,other 100 4 (by decide),← num,e3,UScalar.ofNatCore_val_eq,num_other32 _ _ _ _ _ (by rw [l2]; decide) (by decide),e2,UScalar.ofNatCore_val_eq,
      num_other32 _ _ _ _ _ (by rw [l1]; decide) (by decide),e1,UScalar.ofNatCore_val_eq,num_self32 _ _ _ (by rw [l0]; decide),n1']; rfl
  · rw [num,other 68 4 (by decide),← num,e3,UScalar.ofNatCore_val_eq,num_other32 _ _ _ _ _ (by rw [l2]; decide) (by decide),e2,UScalar.ofNatCore_val_eq,
      num_self32 _ _ _ (by rw [l1]; decide),n1',n2']; rfl
  · rw [num,other 84 4 (by decide),← num,e3,UScalar.ofNatCore_val_eq,num_self32 _ _ _ (by rw [l2]; decide),n3']; rfl

#print axioms seal_exact
end CacheSeal
