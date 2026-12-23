import FastFields
import DelayArm64

/-! Import thunks: the code is the reference linker's result for the same
instructions with empty fields, and nothing changes if it is refused. -/
open Aeneas Aeneas.Std Result bald_pe_fast_reloc bald_pe_fast_reloc.thunk
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
open PeLink.Reloc (Rule Place Target low insert bits)
open FastStore
open DelayStore (filled Fills near)
open DelayArm64 (page offset branch adrp add adr_word add_word branch_word page_fills offset_fills branch_fills quarter
  multiple contains)
namespace FastThunks
set_option linter.unusedSimpArgs false

/-- The rule of IMAGE_REL_ARM64_PAGEOFFSET_12L. -/
def access : Rule := ⟨.pageOffset,.access⟩

/-- `ldr xN, [xN]` -/
def load (register : Nat) : Nat := 0xf9400000+register*33

/-- `br x16`, and the first two bytes of a jump through a slot on x64 and x86. -/
def go16 : List UInt8 := leBytes 4 0xd61f0200
def jump : List UInt8 := leBytes 2 0x25ff

theorem same_adr : @bald_pe_fast_reloc.bald_aarch64_encoding.patch_adr = bald_pe_delay_import.bald_aarch64_encoding.patch_adr := rfl
theorem same_field : @bald_pe_fast_reloc.bald_aarch64_encoding.patch_field = bald_pe_delay_import.bald_aarch64_encoding.patch_field := rfl

/-- A writer puts `bytes` at the start of the code, or refuses and changes nothing. -/
def Writes (m : Result (core.result.Result Unit Fault × Slice Std.U8)) (code : Slice Std.U8) (bytes : List UInt8)
    (facts : Prop) : Prop :=
  ∃ r out, m = ok (r,out) ∧ (∀ e, r = .Err e → out = code) ∧
    (r = .Ok () → bytes.length ≤ code.val.length ∧ raw out.val = store (raw code.val) 0 bytes ∧ facts)

theorem Writes.stop (code : Slice Std.U8) (e : Fault) {bytes : List UInt8} {p : Prop} :
    Writes (ok (.Err e,code)) code bytes p := ⟨_,_,rfl,fun _ _ => rfl,nofun⟩

/-- A store right after another. -/
theorem after {l x y : List UInt8} {k : Nat} (is : k = x.length) (room : k+y.length ≤ l.length) :
    store (store l 0 x) k y = store l 0 (x ++ y) := by
  subst is
  have r1 : 0+x.length ≤ l.length := by omega
  apply List.ext_getElem?
  intro i
  rw [PeStore.store_get (by rw [PeStore.store_length r1]; exact room),PeStore.store_get r1,
    PeStore.store_get (by simp; omega)]
  simp only [List.length_append,Nat.sub_zero,Nat.zero_le,true_and,Nat.zero_add]
  split_ifs <;> first | rfl | omega | (rw [List.getElem?_append_right (by omega)]) | (rw [List.getElem?_append_left (by omega)])

/-- `put_at` of a 32-bit word that goes on from what is there. -/
theorem next32 {code cur : Slice Std.U8} {x : List UInt8} (is : raw cur.val = store (raw code.val) 0 x)
    (k : Std.Usize) (v : Std.U32) (at_ : k.val = x.length) (room : k.val+4 ≤ code.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U32.Insts.Bald_binary_readEndianIntArrayU84TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) cur k v = ok r ∧
      raw r.val = store (raw code.val) 0 (x ++ leBytes 4 v.val) := by
  have len : cur.val.length = code.val.length := by
    rw [← PeBytes.raw_length,is,PeStore.store_length (by rw [PeBytes.raw_length]; omega),PeBytes.raw_length]
  obtain ⟨r,put,are⟩ := put32 cur k v (by omega)
  exact ⟨r,put,by rw [are,is,after at_ (by rw [PeBytes.raw_length,PeLink.Tables.leBytes_length]; exact room)]⟩

private theorem empty (code : Slice Std.U8) : raw code.val = store (raw code.val) 0 [] := by simp [store]

theorem pages_run (a b : Std.U64) : ∃ d, pages a b = ok d ∧ d.val = (b.val/4096 : Nat)-((a.val/4096 : Nat) : Int) := by
  have shift (x : Std.U64) : ∃ y : Std.U64, x >>> 12#i32 = ok y ∧
      Std.U64.wrapping_shr x (IScalar.hcast .U32 12#i32) = y ∧ (UScalar.hcast .I64 y).val = (x.val/4096 : Nat) := by
    refine ⟨_,Straight.shr x 12#i32 (by decide),Straight.shrU64 x 12#i32 (by decide),?_⟩
    have hx : x.val < 2^64 := by scalar_tac
    have small : (x.bv >>> 12).toNat = x.val/4096 := by
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]; rfl
    rw [UScalar.hcast_val_eq]
    change Int.bmod ((x.bv >>> 12).toNat : Int) (2^64) = _
    rw [small]
    simp only [Int.bmod_def]; split_ifs <;> omega
  obtain ⟨x,gox,wx,isx⟩ := shift b
  obtain ⟨y,goy,wy,isy⟩ := shift a
  have ha : a.val < 2^64 := by scalar_tac
  have hb : b.val < 2^64 := by scalar_tac
  obtain ⟨d,sub,wsub,isd⟩ := Straight.minusI64 (UScalar.hcast .I64 x) (UScalar.hcast .I64 y) (by omega) (by omega)
  exact ⟨d,by simp only [pages,gox,goy,wx,wy,lift,bind_ok,sub,wsub],by rw [isd,isx,isy]⟩

/-- The registers of the thunks. -/
def Known (r : Std.U32) : Prop := r = 10#u32 ∨ r = 11#u32 ∨ r = 16#u32

theorem adrp_run {r : Std.U32} (h : Known r) (a b : Std.U64) (low_ : b.val < 2^63)
    (inside : -2^20 ≤ (b.val/4096 : Nat)-((a.val/4096 : Nat) : Int) ∧ (b.val/4096 : Nat)-((a.val/4096 : Nat) : Int) < 2^20) :
    ∃ w, thunk.adrp r a b = ok w ∧ w.val = filled page a.val b.val (adrp r.val) ∧ Fills page a.val b.val (adrp r.val) := by
  obtain ⟨d,god,isd⟩ := pages_run a b
  obtain ⟨u,gou,isu⟩ := adr_word (2415919104#u32 ||| r) d (by rcases h with rfl | rfl | rfl <;> decide)
    (by rcases h with rfl | rfl | rfl <;> decide) (by rcases h with rfl | rfl | rfl <;> decide)
  have fills := page_fills (register := r.val) (by rcases h with rfl | rfl | rfl <;> decide) low_ inside
  refine ⟨u,by simp only [thunk.adrp,lift,bind_ok,god,same_adr,gou],?_,fills.1⟩
  rw [fills.2,isu,isd]
  congr 2; rcases h with rfl | rfl | rfl <;> decide

theorem add_run {r : Std.U32} (h : Known r) (b : Std.U64) (low_ : b.val < 2^63) :
    ∃ w, thunk.add r b = ok w ∧ ∀ place, w.val = filled offset place b.val (add r.val) ∧ Fills offset place b.val (add r.val) := by
  obtain ⟨s,gos,wgos,iss⟩ : ∃ s, r <<< 5#i32 = ok s ∧
      Std.U32.wrapping_shl r (IScalar.hcast .U32 5#i32) = s ∧ (2432696320#u32 ||| s ||| r) = ⟨BitVec.ofNat 32 (add r.val)⟩ := by
    rcases h with rfl | rfl | rfl <;> exact ⟨_,Straight.shl _ _ (by decide),Straight.shlU32 _ _ (by decide),by decide⟩
  obtain ⟨v,gov,isv⟩ := add_word (2432696320#u32 ||| s ||| r) (UScalar.cast .U32 b)
    (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide) (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide)
  refine ⟨v,by simp only [thunk.add,lift,bind_ok,gos,wgos,same_field,gov],fun place => ?_⟩
  have fills := offset_fills (register := r.val) (place := place) (by rcases h with rfl | rfl | rfl <;> decide) low_
  refine ⟨?_,fills.1⟩
  rw [fills.2,isv,iss,UScalar.cast_val_eq]
  congr 1
  · rcases h with rfl | rfl | rfl <;> decide
  · change b.val%2^32%4096 = _; omega

theorem load_run {r : Std.U32} (h : Known r) (b : Std.U64) (low_ : b.val < 2^63) (whole : b.val%8 = 0) :
    ∃ w, thunk.load r b = ok w ∧ ∀ place, w.val = filled access place b.val (load r.val) ∧ Fills access place b.val (load r.val) := by
  obtain ⟨s,gos,wgos,iss⟩ : ∃ s, r <<< 5#i32 = ok s ∧
      Std.U32.wrapping_shl r (IScalar.hcast .U32 5#i32) = s ∧ (4181721088#u32 ||| s ||| r) = ⟨BitVec.ofNat 32 (load r.val)⟩ := by
    rcases h with rfl | rfl | rfl <;> exact ⟨_,Straight.shl _ _ (by decide),Straight.shlU32 _ _ (by decide),by decide⟩
  obtain ⟨y,goy,wgoy,isy⟩ : ∃ y : Std.U64, b >>> 3#i32 = ok y ∧
      Std.U64.wrapping_shr b (IScalar.hcast .U32 3#i32) = y ∧ (UScalar.cast .U32 y &&& 511#u32).val = b.val/8%512 := by
    refine ⟨_,Straight.shr b 3#i32 (by decide),Straight.shrU64 b 3#i32 (by decide),?_⟩
    change (((b.bv >>> 3).setWidth 32) &&& 511#32).toNat = _
    rw [BitVec.toNat_and,show (511#32).toNat = 2^9-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
    change b.val/8%2^32%512 = _; omega
  obtain ⟨v,gov,isv⟩ := add_word (4181721088#u32 ||| s ||| r) (UScalar.cast .U32 y &&& 511#u32)
    (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide) (by rw [iss]; rcases h with rfl | rfl | rfl <;> decide)
  refine ⟨v,by simp only [thunk.load,lift,bind_ok,gos,wgos,goy,wgoy,same_field,gov],fun place => ?_⟩
  have none : PeLink.Reloc.Field.read .access (load r.val) = 0 := by rcases h with rfl | rfl | rfl <;> decide
  have scale : PeLink.Reloc.scale (load r.val) = 3 := by rcases h with rfl | rfl | rfl <;> decide
  have sign : Int.bmod (b.val : Int) (2^64) = b.val := by simp only [Int.bmod_def]; split_ifs <;> omega
  have fills : Fills access place b.val (load r.val) ∧ filled access place b.val (load r.val) =
      PeLink.Reloc.insert (load r.val) 10 12 (b.val/8%512) := by
    refine Fills.of (DelayStore.applied (v := (b.val%4096 : Nat)) ?_ ?_)
    · simp only [Rule.value,access,PeLink.Reloc.Formula.compute,none,sign]
      exact congrArg Except.ok (by push_cast; omega)
    · simp only [access,PeLink.Reloc.Field.write,scale]
      rw [show decide (0 ≤ ((b.val%4096 : Nat) : Int) ∧ _) = true from decide_eq_true (by omega),
        show decide (((b.val%4096 : Nat) : Int)%_ = 0) = true from decide_eq_true (by push_cast; omega)]
      refine congrArg Except.ok (congrArg (PeLink.Reloc.insert _ 10 12) ?_)
      change ((((b.val%4096 : Nat) : Int))/((8 : Nat) : Int)).toNat = _
      omega
  refine ⟨?_,fills.1⟩
  rewrite [fills.2,isv,iss,isy,Nat.mod_eq_of_lt (by omega : b.val/8%512 < 4096)]
  refine congrArg (fun w => PeLink.Reloc.insert w 10 12 (b.val/8%512)) ?_
  rcases h with rfl | rfl | rfl <;> decide

private theorem eighth {b : Std.U64} (h : b &&& 7#u64 = 0#u64) : b.val%8 = 0 := by
  have h := congrArg UScalar.val h
  change (b.bv &&& 7#64).toNat = 0 at h
  rwa [BitVec.toNat_and,show (7#64).toNat = 2^3-1 from rfl,Nat.and_two_pow_sub_one_eq_mod] at h

/-- `adrp x16, slot; ldr x16, [x16, slot]; br x16` -/
def arm64Bytes (place slot : Nat) : List UInt8 :=
  leBytes 4 (filled page place slot (adrp 16)) ++ leBytes 4 (filled access (place+4) slot (load 16)) ++ go16

theorem arm64_writes (code : Slice Std.U8) (rva slot : Std.U64) (low_ : rva.val < 2^62) :
    Writes (write_arm64 code rva slot) code (arm64Bytes rva.val slot.val)
      (Fills page rva.val slot.val (adrp 16) ∧ Fills access (rva.val+4) slot.val (load 16)) := by
  unfold write_arm64
  dsimp only
  split_ifs with short
  · exact .stop _ _
  have room : 12 ≤ code.val.length := by
    have : ¬ code.len.val < 12 := short
    simpa using this
  obtain ⟨d,god,isd⟩ := pages_run rva slot
  have one : 1#i64 <<< 20#i32 = ok 1048576#i64 := by rw [Straight.sal _ _ (by decide)]; rfl
  have neg : Std.I64.wrapping_neg 1048576#i64 = (-1048576)#i64 := by decide
  have pos : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 20#i32) = 1048576#i64 := by decide
  have m1 : massert (¬ ((1048576#i64 : Std.I64) = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
  have m2 : massert (IScalar.hcast .U32 20#i32 < (64#u32 : Std.U32)) = ok () := Straight.holds _ (by decide)
  simp only [god,bind_ok,lift,one,neg,pos,m1,m2,contains]
  by_cases inside : ((-1048576)#i64 : Std.I64).val ≤ d.val ∧ d.val < (1048576#i64 : Std.I64).val
  swap
  · rw [show decide _ = false from decide_eq_false inside]; exact .stop _ _
  rw [show decide _ = true from decide_eq_true inside]
  have inside : -2^20 ≤ d.val ∧ d.val < 2^20 := inside
  rw [isd] at inside
  by_cases whole : slot &&& 7#u64 = 0#u64
  swap
  · rw [show ((slot &&& 7#u64) != 0#u64) = true by simpa using whole]; exact .stop _ _
  rw [show ((slot &&& 7#u64) != 0#u64) = false by simpa using whole]
  have near_ : slot.val < 2^63 := by omega
  obtain ⟨u,gou,isu,fu⟩ := adrp_run (.inr (.inr rfl)) rva slot near_ inside
  obtain ⟨v,gov,isv⟩ := load_run (.inr (.inr rfl)) slot near_ (eighth whole)
  obtain ⟨c1,p1,a1⟩ := next32 (empty code) 0#usize u rfl (by change 0+4 ≤ _; omega)
  obtain ⟨c2,p2,a2⟩ := next32 a1 4#usize v (by simp) (by change 4+4 ≤ _; omega)
  obtain ⟨c3,p3,a3⟩ := next32 a2 8#usize 3592356352#u32 (by simp) (by change 8+4 ≤ _; omega)
  simp only [ite_true,Bool.false_eq_true,ite_false,gou,p1,gov,p2,p3,bind_ok]
  refine ⟨_,_,rfl,nofun,fun _ => ⟨by simp [arm64Bytes,go16]; omega,?_,fu,(isv _).2⟩⟩
  rw [a3,isu,(isv (rva.val+4)).1]; rfl

/-- `jmp [slot]`, by its distance on x64 and by its address on x86. -/
def amd64Bytes (place slot : Nat) : List UInt8 := jump ++ leBytes 4 (filled near (place+2) slot 0)

private theorem start (code : Slice Std.U8) (room : 6 ≤ code.val.length) :
    ∃ r, bald_binary_read.endian.ByteOrder.put_at.default
        (bald_binary_read.endian.Order.Insts.Bald_binary_readEndianByteOrder false)
        U16.Insts.Bald_binary_readEndianIntArrayU82TryFromSliceError
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeUsizeSlice Std.U8)) code 0#usize 9727#u16 = ok r ∧
      raw r.val = store (raw code.val) 0 jump :=
  put16 code 0#usize 9727#u16 (by change 0+2 ≤ _; omega)

theorem amd64_writes (code : Slice Std.U8) (rva slot : Std.U64) :
    Writes (write_amd64 code rva slot) code (amd64Bytes rva.val slot.val) (Fills near (rva.val+2) slot.val 0) := by
  unfold write_amd64
  dsimp only
  split_ifs with short
  · exact .stop _ _
  have room : 6 ≤ code.val.length := by
    have : ¬ code.len.val < 6 := short
    simpa using this
  have spec := Std.U64.checked_add_bv_spec rva 6#u64
  cases h : Std.U64.checked_add rva 6#u64 with
  | none => simp only [lift,bind_ok,h]; exact .stop _ _
  | some e =>
  rw [h] at spec
  have ise : e.val = rva.val+6 := spec.2.1
  obtain ⟨r,gor,fr,wr⟩ := Straight.result (core.convert.num.TryFromI64U64.try_from.step_spec e)
  obtain ⟨t,got,ft,wt⟩ := Straight.result (core.convert.num.TryFromI64U64.try_from.step_spec slot)
  simp only [lift,bind_ok,h,gor,got]
  by_cases small : e.val ≤ Std.I64.max ∧ slot.val ≤ Std.I64.max
  swap
  · rcases r with a | _
    · rcases t with b | _
      · exfalso
        rcases Classical.not_and_iff_not_or_not.mp small with s | s
        · exact absurd (wr (by scalar_tac)) nofun
        · exact absurd (wt (by scalar_tac)) nofun
      · exact .stop _ _
    · exact .stop _ _
  obtain ⟨a,rfl,isa⟩ := fr (by scalar_tac)
  obtain ⟨b,rfl,isb⟩ := ft (by scalar_tac)
  simp only
  have s1 : e.val < 2^63 := by scalar_tac
  have s2 : slot.val < 2^63 := by scalar_tac
  obtain ⟨d,sub,wsub,isd⟩ := Straight.minusI64 b a (by omega) (by omega)
  simp only [sub,wsub,lift,bind_ok,core.convert.num.TryFromI32I64.try_from]
  split_ifs with fits
  swap
  · simp only [bind_ok]; exact .stop _ _
  obtain ⟨c1,p1,a1⟩ := start code room
  have len : c1.val.length = code.val.length := by
    rw [← PeBytes.raw_length,a1,PeStore.store_length (by rw [PeBytes.raw_length]; simp [jump]; omega),PeBytes.raw_length]
  obtain ⟨c2,p2,a2⟩ := put_signed c1 2#usize (I32.ofIntCore d.val fits) (by change 2+4 ≤ _; omega)
  simp only [bind_ok,p1,p2]
  have wrote : Rule.apply near ⟨0,rva.val+2⟩ {rva := Int.bmod slot.val (2^64)} 0 0 = .ok (low 32 d.val) := by
    have sign : Int.bmod (slot.val : Int) (2^64) = slot.val := by simp only [Int.bmod_def]; split_ifs <;> omega
    refine DelayStore.applied (v := d.val) ?_ ?_
    · simp only [Rule.value,near,PeLink.Reloc.Formula.compute,PeLink.Reloc.Field.read,sign]
      exact congrArg Except.ok (by rw [show PeLink.Reloc.extend (8*4) 0 = 0 by decide]; push_cast; omega)
    · simp only [near,PeLink.Reloc.Field.write,PeLink.Reloc.Fit.holds]
      rw [show decide _ = true from decide_eq_true (by constructor <;> push_cast <;> scalar_tac)]
      rfl
  obtain ⟨ok_,is⟩ := Fills.of wrote
  refine ⟨_,_,rfl,nofun,fun _ => ⟨by simp [amd64Bytes,jump]; omega,?_,ok_⟩⟩
  rw [a2,a1,show (I32.ofIntCore d.val fits).val = d.val from I32.ofInt_val_eq fits,amd64Bytes,is]
  exact after (by simp [jump]) (by rw [PeBytes.raw_length,PeLink.Tables.leBytes_length]; exact room)

theorem i386_writes (code : Slice Std.U8) (slot : Std.U32) :
    Writes (write_i386 code slot) code (jump ++ leBytes 4 slot.val) True := by
  unfold write_i386
  dsimp only
  split_ifs with short
  · exact .stop _ _
  have room : 6 ≤ code.val.length := by
    have : ¬ code.len.val < 6 := short
    simpa using this
  obtain ⟨c1,p1,a1⟩ := start code room
  obtain ⟨c2,p2,a2⟩ := next32 a1 2#usize slot (by simp [jump]) (by change 2+4 ≤ _; omega)
  simp only [p1,p2,bind_ok]
  exact ⟨_,_,rfl,nofun,fun _ => ⟨by simp [jump]; omega,a2,trivial⟩⟩

/-- `adrp x11, iat; ldr x11, [x11, iat]; adrp x10, exit; add x10, x10, exit` -/
def loadBytes (place iat exit : Nat) : List UInt8 :=
  leBytes 4 (filled page place iat (adrp 11)) ++ leBytes 4 (filled access (place+4) iat (load 11)) ++
    leBytes 4 (filled page (place+8) exit (adrp 10)) ++ leBytes 4 (filled offset (place+12) exit (add 10))

def LoadsFill (place iat exit : Nat) : Prop :=
  Fills page place iat (adrp 11) ∧ Fills access (place+4) iat (load 11) ∧
    Fills page (place+8) exit (adrp 10) ∧ Fills offset (place+12) exit (add 10)

theorem loads_run (code : Slice Std.U8) (rva iat exit : Std.U64) (room : 16 ≤ code.val.length)
    (h : rva.val+28 < 2^32 ∧ iat.val < 2^32 ∧ exit.val < 2^32) (whole : iat.val%8 = 0) :
    ∃ out, write_loads code rva iat exit = ok out ∧ raw out.val = store (raw code.val) 0 (loadBytes rva.val iat.val exit.val) ∧
      LoadsFill rva.val iat.val exit.val := by
  obtain ⟨p,add8,wadd8,isp⟩ := Straight.plus64 rva 8#u64 (by change rva.val+8 ≤ _; scalar_tac)
  have isp : p.val = rva.val+8 := isp
  obtain ⟨w1,g1,i1,f1⟩ := adrp_run (.inr (.inl rfl)) rva iat (by omega) (by omega)
  obtain ⟨w2,g2,i2⟩ := load_run (.inr (.inl rfl)) iat (by omega) whole
  obtain ⟨w3,g3,i3,f3⟩ := adrp_run (.inl rfl) p exit (by omega) (by omega)
  obtain ⟨w4,g4,i4⟩ := add_run (.inl rfl) exit (by omega)
  obtain ⟨c1,p1,a1⟩ := next32 (empty code) 0#usize w1 rfl (by change 0+4 ≤ _; omega)
  obtain ⟨c2,p2,a2⟩ := next32 a1 4#usize w2 (by simp) (by change 4+4 ≤ _; omega)
  obtain ⟨c3,p3,a3⟩ := next32 a2 8#usize w3 (by simp) (by change 8+4 ≤ _; omega)
  obtain ⟨c4,p4,a4⟩ := next32 a3 12#usize w4 (by simp) (by change 12+4 ≤ _; omega)
  rw [isp] at i3 f3
  refine ⟨c4,by simp only [write_loads,g1,p1,g2,p2,add8,wadd8,lift,g3,p3,g4,p4,bind_ok],?_,f1,(i2 _).2,f3,(i4 _).2⟩
  rw [a4,i1,(i2 (rva.val+4)).1,i3,(i4 (rva.val+12)).1]; rfl

/-- A check thunk branches to the helper, or goes there through x16. -/
def checkBytes (size place iat exit helper : Nat) : List UInt8 :=
  loadBytes place iat exit ++
    if size = 20 then leBytes 4 (filled branch (place+16) helper 0x14000000)
    else leBytes 4 (filled page (place+16) helper (adrp 16)) ++ leBytes 4 (filled offset (place+20) helper (add 16)) ++ go16

def CheckFills (size place iat exit helper : Nat) : Prop :=
  LoadsFill place iat exit ∧
    if size = 20 then Fills branch (place+16) helper 0x14000000
    else Fills page (place+16) helper (adrp 16) ∧ Fills offset (place+20) helper (add 16)

theorem check_writes (code : Slice Std.U8) (rva iat exit helper : Std.U64)
    (h : rva.val+28 < 2^32 ∧ iat.val < 2^32 ∧ exit.val < 2^32) (far : helper.val < 2^32) :
    Writes (write_check code rva iat exit helper) code (checkBytes code.val.length rva.val iat.val exit.val helper.val)
      (CheckFills code.val.length rva.val iat.val exit.val helper.val) := by
  unfold write_check
  simp only [lift,bind_ok]
  by_cases whole : iat &&& 7#u64 = 0#u64
  swap
  · rw [show ((iat &&& 7#u64) != 0#u64) = true by simpa using whole]; exact .stop _ _
  rw [show ((iat &&& 7#u64) != 0#u64) = false by simpa using whole]
  obtain ⟨p,add16,wadd16,isp⟩ := Straight.plus64 rva 16#u64 (by change rva.val+16 ≤ _; scalar_tac)
  have isp : p.val = rva.val+16 := isp
  have narrow (x : Std.U64) (s : x.val < 2^33) : (UScalar.hcast .I64 x).val = (x.val : Int) := by
    rw [UScalar.hcast_val_eq]
    change Int.bmod (x.val : Int) (2^64) = _
    simp only [Int.bmod_def]; split_ifs <;> omega
  have c1 := narrow helper (by omega)
  have c2 := narrow p (by omega)
  obtain ⟨d,sub,wsub,isd⟩ := Straight.minusI64 (UScalar.hcast .I64 helper) (UScalar.hcast .I64 p) (by omega) (by omega)
  have len : code.len.val = code.val.length := by simp
  simp only [Bool.false_eq_true,ite_false,add16,wadd16,bind_ok,sub,wsub]
  by_cases short : code.len = CHECK
  · rw [ite_eq_left short]
    have size : code.val.length = 20 := by rw [← len,short,CHECK]; rfl
    have one : 1#i64 <<< 27#i32 = ok 134217728#i64 := by rw [Straight.sal _ _ (by decide)]; rfl
    have neg : Std.I64.wrapping_neg 134217728#i64 = (-134217728)#i64 := by decide
    have pos : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 27#i32) = 134217728#i64 := by decide
    have m1 : massert (¬ ((134217728#i64 : Std.I64) = (-9223372036854775808)#i64)) = ok () := Straight.holds _ (by decide)
    have m2 : massert (IScalar.hcast .U32 27#i32 < (64#u32 : Std.U32)) = ok () := Straight.holds _ (by decide)
    by_cases even : d &&& 3#i64 = 0#i64
    swap
    · rw [show ((d &&& 3#i64) != 0#i64) = true by simpa using even]; exact .stop _ _
    rw [show ((d &&& 3#i64) != 0#i64) = false by simpa using even]
    simp only [Bool.false_eq_true,ite_false,one,neg,pos,m1,m2,contains,bind_ok]
    by_cases inside : ((-134217728)#i64 : Std.I64).val ≤ d.val ∧ d.val < (134217728#i64 : Std.I64).val
    swap
    · rw [show decide _ = false from decide_eq_false inside]; exact .stop _ _
    rw [show decide _ = true from decide_eq_true inside]
    obtain ⟨out,run,are,fill⟩ := loads_run code rva iat exit (by omega) h (eighth whole)
    obtain ⟨y,goy,wgoy,isy⟩ := quarter d
    obtain ⟨w,gow,isw⟩ := branch_word (IScalar.hcast .U32 y)
    have sign : Int.bmod (helper.val : Int) (2^64) = helper.val := by simp only [Int.bmod_def]; split_ifs <;> omega
    have fills := branch_fills (place := rva.val+16) (target := helper.val) (v := d.val) (by rw [sign]; push_cast; omega)
      (multiple even) inside
    obtain ⟨c,put,is⟩ := next32 are 16#usize w (by simp [loadBytes]) (by change 16+4 ≤ _; omega)
    simp only [ite_true,run,goy,wgoy,same_field,gow,put,bind_ok]
    refine ⟨_,_,rfl,nofun,fun _ => ⟨by simp [checkBytes,size,loadBytes],?_,fill,by rw [ite_eq_left size]; exact fills.1⟩⟩
    rw [is,isw,isy,← fills.2,checkBytes,ite_eq_left size]
  rw [ite_eq_right short]
  by_cases long : code.len = CHECK_EXTENDED
  · rw [ite_eq_left long]
    have size : code.val.length = 28 := by rw [← len,long,CHECK_EXTENDED]; rfl
    obtain ⟨out,run,are,fill⟩ := loads_run code rva iat exit (by omega) h (eighth whole)
    obtain ⟨w5,g5,i5,f5⟩ := adrp_run (.inr (.inr rfl)) p helper (by omega) (by omega)
    obtain ⟨w6,g6,i6⟩ := add_run (.inr (.inr rfl)) helper (by omega)
    obtain ⟨c5,p5,a5⟩ := next32 are 16#usize w5 (by simp [loadBytes]) (by change 16+4 ≤ _; omega)
    obtain ⟨c6,p6,a6⟩ := next32 a5 20#usize w6 (by simp [loadBytes]) (by change 20+4 ≤ _; omega)
    obtain ⟨c7,p7,a7⟩ := next32 a6 24#usize 3592356352#u32 (by simp [loadBytes]) (by change 24+4 ≤ _; omega)
    rw [isp] at i5 f5
    have other : ¬ code.val.length = 20 := by omega
    simp only [run,g5,p5,g6,p6,p7,bind_ok]
    refine ⟨_,_,rfl,nofun,fun _ => ⟨by simp [checkBytes,size,loadBytes,go16],?_,fill,by
      rw [ite_eq_right other]; exact ⟨f5,(i6 _).2⟩⟩⟩
    rw [a7,i5,(i6 (rva.val+20)).1,checkBytes,ite_eq_right other]
    simp only [List.append_assoc]; rfl
  · rw [ite_eq_right long]; exact .stop _ _

/-- The writer for both 64-bit machines. -/
theorem import_writes (code : Slice Std.U8) (arm : Bool) (rva slot : Std.U64) (low_ : rva.val < 2^62) :
    Writes (write_import_thunk code arm rva slot) code
      (if arm then arm64Bytes rva.val slot.val else amd64Bytes rva.val slot.val)
      (if arm then Fills page rva.val slot.val (adrp 16) ∧ Fills access (rva.val+4) slot.val (load 16)
        else Fills near (rva.val+2) slot.val 0) := by
  cases arm
  · exact amd64_writes code rva slot
  · exact arm64_writes code rva slot low_

#print axioms load_run
#print axioms amd64_writes
#print axioms import_writes
#print axioms i386_writes
#print axioms check_writes

end FastThunks
