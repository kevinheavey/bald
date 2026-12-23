import MachoSign
import MachoBytes
import MachoLinkTablesSign

/-! The embedded signature that Bald writes is the reference linker's. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoLink.Tables (be bigRecord directoryFields writeSignature nameBytes spelled pageCount Seal)
open MachoBytes (raw)
namespace MachoSeal
variable {σ : Type} [Foreign σ]

/-! ### Appending -/

abbrev Buffer := alloc.vec.Vec Std.U8

/-- The code appends `w`, if it fits. -/
def Puts (out : Buffer) (w : List UInt8) (run : Result Buffer) : Prop :=
  out.val.length + w.length ≤ Std.Usize.max → ∃ v, run = ok v ∧ raw v.val = raw out.val ++ w ∧ v.val.length = out.val.length + w.length

private theorem puts (out : Buffer) (s : Slice Std.U8) : Puts out (raw s.val) (push out s) := by
  intro room
  rw [MachoBytes.raw_length] at room
  obtain ⟨v,run,is⟩ := Straight.result
    (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 out s (fun _ _ => rfl) (by simpa using room))
  exact ⟨v,by unfold push; exact run,by rw [is,MachoBytes.raw_append],by rw [is]; simp⟩

/-! ### Big-endian numbers -/

private theorem be_last : ∀ (n v : Nat), be (n + 1) v = be n (v / 256) ++ [UInt8.ofNat (v % 256)]
  | 0, v => by simp [be]
  | n + 1, v => by
    rw [be,be_last n v,be,Nat.div_div_eq_div_mul,Nat.pow_succ']; rfl

private theorem be_reverse : ∀ (n v : Nat), be n v = (MachoLink.Tables.le n v).reverse
  | 0, _ => rfl
  | n + 1, v => by rw [be_last,MachoLink.Tables.le,List.reverse_cons,be_reverse n]

private theorem reversed (n : Nat) (h : n % 8 = 0) (v : BitVec n) :
    raw (v.toBEBytes.map (@UScalar.mk .U8)) = be (n / 8) v.toNat := by
  have same : (v.toLEBytes.map (@UScalar.mk .U8)).map Std.U8.bv = v.toLEBytes := by
    rw [List.map_map]; exact List.map_id _
  have value := Stub.little (v.toLEBytes.map (@UScalar.mk .U8))
  rw [same,BitVec.fromLEBytes_toLEBytes h] at value
  rw [be_reverse,BitVec.toBEBytes,List.map_reverse]
  have : raw (v.toLEBytes.map (@UScalar.mk .U8)).reverse = (raw (v.toLEBytes.map (@UScalar.mk .U8))).reverse := by
    simp [raw]
  rw [this,MachoBytes.raw_unsigned,← value]
  congr 2
  · simp; omega

private theorem be32 (v : Std.U32) : raw (Array.to_slice (core.num.U32.to_be_bytes v)).val = be 4 v.val := by
  refine Eq.trans ?_ (reversed 32 (by decide) v.bv)
  simp [Array.to_slice,core.num.U32.to_be_bytes]

private theorem be64 (v : Std.U64) : raw (Array.to_slice (core.num.U64.to_be_bytes v)).val = be 8 v.val := by
  refine Eq.trans ?_ (reversed 64 (by decide) v.bv)
  simp [Array.to_slice,core.num.U64.to_be_bytes]

/-! ### Sizes -/

private theorem narrow32 (x : Std.Usize) :
    (x.val < 2 ^ 32 ∧ ∃ y : Std.U32, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok y) ∧ y.val = x.val) ∨
      (¬ x.val < 2 ^ 32 ∧ ∃ e, core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Err e)) := by
  have top : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max,U32.numBits]
  unfold core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from core.num.tryFromUScalar
  by_cases h : x.val < 2 ^ 32
  · refine .inl ⟨h,_,ite_eq_left (by omega),?_⟩
    change (x.bv.setWidth 32).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h
  · exact .inr ⟨h,_,ite_eq_right (by omega)⟩

private theorem adds (x y : Std.Usize) :
    (∃ z, Std.Usize.checked_add x y = some z ∧ z.val = x.val + y.val) ∨
      (Std.Usize.checked_add x y = none ∧ Std.Usize.max < x.val + y.val) := by
  have := Usize.checked_add_bv_spec x y
  cases h : Std.Usize.checked_add x y with
  | none => rw [h] at this; exact .inr ⟨rfl,this⟩
  | some z => rw [h] at this; exact .inl ⟨z,rfl,this.2.1⟩

private theorem multiplies (x y : Std.Usize) :
    (∃ z, Std.Usize.checked_mul x y = some z ∧ z.val = x.val * y.val) ∨
      (Std.Usize.checked_mul x y = none ∧ Std.Usize.max < x.val * y.val) := by
  have := Usize.checked_mul_bv_spec x y
  cases h : Std.Usize.checked_mul x y with
  | none => rw [h] at this; exact .inr ⟨rfl,this⟩
  | some z => rw [h] at this; exact .inl ⟨z,rfl,this.2.1⟩

private theorem nul (b : Std.U8) : (0 : UInt8) = UInt8.ofBitVec b.bv ↔ b = 0#u8 := by
  rw [UScalar.eq_equiv_bv_eq,← UInt8.toBitVec_inj]
  exact eq_comm

private theorem holds_nul (s : Slice Std.U8) :
    core.slice.Slice.contains core.cmp.PartialEqU8 s 0#u8 = ok (decide (0 ∈ raw s.val)) := by
  unfold core.slice.Slice.contains
  generalize s.val = l
  induction l with
  | nil => rfl
  | cons b l ih =>
    have same : 0 ∈ raw (b :: l) ↔ b = 0#u8 ∨ 0 ∈ raw l := by
      rw [← nul]; simp [raw]
    rw [List.anyM_cons]
    by_cases e : b = 0#u8
    · subst e; simp [same]; rfl
    · have : core.cmp.PartialEqU8.eq 0#u8 b = ok false := by
        simpa using (Ne.symm e : 0#u8 ≠ b)
      rw [this]; simp [ih,same,e]

private theorem small_size : 2 ^ 32 - 1 ≤ Std.Usize.max := by
  have := Usize.bounds_eq
  simp [U32.max,U64.max,U32.numBits,U64.numBits] at this
  omega

/-- Follow Rust's `?` with the given steps. -/
local macro "follow" "[" steps:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$steps,*,lift,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,core.option.Option.ok_or,
    core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,
    core.convert.FromSame.from,size.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefusal.call_once,
    size.closure_1.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefusal.call_once,
    size.closure_2.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefusal.call_once])

private theorem refused {α ε : Type} {run : Result (core.result.Result α ε)} {p : Prop} {q : α → Prop} (no : ¬ p)
    (h : ∃ e, run = ok (.Err e)) : ∃ r, run = ok r ∧ ((p ∧ ∃ s, r = .Ok s ∧ q s) ∨ (¬ p ∧ ∃ e, r = .Err e)) := by
  obtain ⟨e,h⟩ := h; exact ⟨_,h,.inr ⟨no,e,rfl⟩⟩

/-- The lengths in the headers, when all of them fit in 32 bits. -/
private theorem sizes (ident : Slice Std.U8) (n : Std.Usize) : ∃ r, size ident n = ok r ∧
    (((0 ∉ raw ident.val ∧ 109 + ident.val.length + 32 * n.val < 2 ^ 32) ∧ ∃ s, r = .Ok s ∧ s.slots.val = n.val ∧
        s.directory.val = 89 + ident.val.length + 32 * n.val ∧ s.total.val = 109 + ident.val.length + 32 * n.val) ∨
      (¬ (0 ∉ raw ident.val ∧ 109 + ident.val.length + 32 * n.val < 2 ^ 32) ∧ ∃ e, r = .Err e)) := by
  have big : 2 ^ 32 - 1 ≤ Std.Usize.max := small_size
  have len : (Slice.len ident).val = ident.val.length := by simp
  obtain ⟨c1,a1,w1,is1⟩ := Straight.plusSize CD_HEADER 1#usize (by unfold CD_HEADER; change 88 + 1 ≤ _; omega)
  obtain ⟨c2,a2,w2,is2⟩ := Straight.plusSize SUPERBLOB_HEADER BLOB_INDEX (by
    unfold SUPERBLOB_HEADER BLOB_INDEX; change 12 + 8 ≤ _; omega)
  replace is1 : c1.val = 89 := by rw [is1]; unfold CD_HEADER; rfl
  replace is2 : c2.val = 20 := by rw [is2]; unfold SUPERBLOB_HEADER BLOB_INDEX; rfl
  by_cases clean : 0 ∈ raw ident.val
  · refine ⟨.Err .Nul,?_,.inr ⟨fun h => h.1 clean,_,rfl⟩⟩
    simp only [size,holds_nul,clean,decide_true,bind_ok,ite_true]
  have start := holds_nul ident
  simp only [clean,decide_false] at start
  have wide : (32#usize : Std.Usize).val = 32 := rfl
  have product := multiplies n 32#usize
  rw [wide] at product
  obtain ⟨x1,s1,v1⟩ | ⟨s1,over⟩ := product
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1]; rfl⟩
  obtain ⟨x2,s2,v2⟩ | ⟨s2,over⟩ := adds c1 (Slice.len ident)
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2]; rfl⟩
  obtain ⟨x3,s3,v3⟩ | ⟨s3,over⟩ := adds x2 x1
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2,s3]; rfl⟩
  obtain ⟨x4,s4,v4⟩ | ⟨s4,over⟩ := adds x3 c2
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2,s3,a2,w2,s4]; rfl⟩
  obtain ⟨_,y1,t1,z1⟩ | ⟨over,_,t1⟩ := narrow32 x3
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2,s3,a2,w2,s4,t1]; rfl⟩
  obtain ⟨_,y2,t2,z2⟩ | ⟨over,_,t2⟩ := narrow32 n
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2,s3,a2,w2,s4,t1,t2]; rfl⟩
  obtain ⟨_,y3,t3,z3⟩ | ⟨over,_,t3⟩ := narrow32 x4
  case inr =>
    exact refused (by omega) ⟨_,by follow [size,start,s1,a1,w1,s2,s3,a2,w2,s4,t1,t2,t3]; rfl⟩
  refine ⟨.Ok ⟨y2,y1,y3⟩,?_,.inl ⟨⟨clean,by omega⟩,_,rfl,z2,by change y1.val = _; omega,by change y3.val = _; omega⟩⟩
  follow [size,start,s1,a1,w1,s2,s3,a2,w2,s4,t1,t2,t3]

/-! ### The reference's signature -/

private theorem exact_name (l : List UInt8) : CoreLink.letters (spelled l) = l.map UInt8.toNat := by
  have : spelled l = CoreLink.ofLetters (l.map UInt8.toNat) := by
    simp [spelled,CoreLink.spell,MachoLink.Tables.file]
  rw [this]
  exact CoreLink.letters_exact (by simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt)

private theorem name_ok (l : List UInt8) (h : 0 ∉ l) : nameBytes (spelled l) = .ok l := by
  have all : ((CoreLink.letters (spelled l)).all fun c => 0 < c && c < 256) = true := by
    rw [exact_name,List.all_map,List.all_eq_true]
    intro c hc
    have : c.toNat ≠ 0 := fun e => h ((UInt8.toNat_inj.mp e : c = 0) ▸ hc)
    have := c.toNat_lt
    simp; omega
  have same : (CoreLink.plain (spelled l)).data.toList = l := by
    simp only [CoreLink.plain,exact_name,Array.toList_map,List.map_map]
    exact (List.map_congr_left fun c _ => by simp).trans (List.map_id l)
  simp only [nameBytes,all,same]; rfl

private theorem name_error (l : List UInt8) (h : 0 ∈ l) : ∃ e, nameBytes (spelled l) = .error e := by
  have all : ((CoreLink.letters (spelled l)).all fun c => 0 < c && c < 256) = false := by
    rw [exact_name,List.all_map,List.all_eq_false]
    exact ⟨0,h,by simp⟩
  simp only [nameBytes,all]; exact ⟨_,rfl⟩

private theorem record_ok : ∀ {r : List (Nat × Nat)}, (∀ f ∈ r, f.2 < 256 ^ f.1) →
    bigRecord r = .ok (r.flatMap fun f => be f.1 f.2)
  | [], _ => rfl
  | (n,v) :: r, h => by
    have first : v < 256 ^ n := h (n,v) (by simp)
    have rest := record_ok (r := r) fun f hf => h f (List.mem_cons_of_mem _ hf)
    simp only [bigRecord,first,decide_true,rest]; rfl

private theorem record_error : ∀ {r : List (Nat × Nat)}, (∃ f ∈ r, ¬ f.2 < 256 ^ f.1) → ∃ e, bigRecord r = .error e
  | (n,v) :: r, h => by
    by_cases first : v < 256 ^ n
    · obtain ⟨e,rest⟩ := record_error (r := r) (by
        obtain ⟨f,mem,big⟩ := h
        rcases List.mem_cons.mp mem with rfl | mem
        · exact absurd first big
        · exact ⟨f,mem,big⟩)
      simp only [bigRecord,first,decide_true,rest]; exact ⟨_,rfl⟩
    · simp only [bigRecord,first,decide_false]; exact ⟨_,rfl⟩

/-- The bytes of a hash. -/
def digest (h : Array Std.U8 32#usize) : ByteArray := ⟨(raw h.val).toArray⟩

/-- What Bald signs, as the reference describes it. -/
def asked (ident : Slice Std.U8) (limit base size : Std.U64) (main : Bool) (hashes : Slice (Array Std.U8 32#usize)) : Seal :=
  ⟨⟨spelled (raw ident.val),0x20002,limit.val,4096,(hashes.val.map digest).toArray⟩,base.val,size.val,if main then 1 else 0⟩

def heading (len count : Nat) : List (Nat × Nat) :=
  [(4,0xfade0cc0),(4,20+(88+len+1+32*count)),(4,1),(4,0),(4,20)]

/-- The bytes of those numbers. -/
abbrev numbers (r : List (Nat × Nat)) : List UInt8 := r.flatMap fun f => be f.1 f.2

private theorem unfolded (ident : Slice Std.U8) (limit base size : Std.U64) (main : Bool)
    (hashes : Slice (Array Std.U8 32#usize)) (count : hashes.val.length = pageCount limit.val 4096) :
    writeSignature (asked ident limit base size main hashes) = (nameBytes (spelled (raw ident.val))).bind fun found =>
      (bigRecord (heading found.length hashes.val.length)).bind fun head =>
        (bigRecord (directoryFields (asked ident limit base size main hashes) found.length)).bind fun fields =>
          .ok (head ++ (fields ++ ((found ++ [0]) ++ hashes.val.flatMap fun h => raw h.val))) := by
  have power : 2 ^ Nat.log2 4096 = 4096 := by decide +kernel
  have each : (hashes.val.map digest).toArray.toList.all (·.size = 32) = true := by
    rw [List.all_eq_true]
    intro d hd
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp (by simpa using hd)
    simp [digest,ByteArray.size]
  have flat : (hashes.val.map digest).toArray.toList.flatMap (·.data.toList) = hashes.val.flatMap fun h => raw h.val := by
    simp [List.flatMap_map,digest]
  have number : (hashes.val.map digest).toArray.size = hashes.val.length := by simp
  unfold writeSignature
  simp only [asked,power,decide_true,flat,number,count]
  simp only [each]
  rfl

private theorem written (ident : Slice Std.U8) (limit base size : Std.U64) (main : Bool)
    (hashes : Slice (Array Std.U8 32#usize)) (count : hashes.val.length = pageCount limit.val 4096)
    (clean : 0 ∉ raw ident.val) (small : limit.val < 2 ^ 32)
    (room : 109 + ident.val.length + 32 * hashes.val.length < 2 ^ 32) :
    writeSignature (asked ident limit base size main hashes) =
      .ok (numbers (heading ident.val.length hashes.val.length) ++
        (numbers (directoryFields (asked ident limit base size main hashes) ident.val.length) ++
          ((raw ident.val ++ [0]) ++ hashes.val.flatMap fun h => raw h.val))) := by
  have b := base.hBounds
  have z := size.hBounds
  rw [unfolded _ _ _ _ _ _ count,name_ok _ clean]
  simp only [Except.bind,MachoBytes.raw_length]
  rw [record_ok (by simp [heading]; omega)]
  simp only
  rw [record_ok]
  simp only [directoryFields,asked,List.forall_mem_cons]
  have power : Nat.log2 4096 = 12 := by decide +kernel
  simp [power]
  simp at b z
  split_ifs <;> omega

private theorem unwritten (ident : Slice Std.U8) (limit base size : Std.U64) (main : Bool)
    (hashes : Slice (Array Std.U8 32#usize))
    (no : ¬ (hashes.val.length = pageCount limit.val 4096 ∧ 0 ∉ raw ident.val ∧ limit.val < 2 ^ 32 ∧
      109 + ident.val.length + 32 * hashes.val.length < 2 ^ 32)) :
    ∃ e, writeSignature (asked ident limit base size main hashes) = .error e := by
  by_cases count : hashes.val.length = pageCount limit.val 4096
  · rw [unfolded _ _ _ _ _ _ count]
    by_cases clean : 0 ∈ raw ident.val
    · obtain ⟨e,bad⟩ := name_error _ clean
      rw [bad]; exact ⟨e,rfl⟩
    rw [name_ok _ clean]
    simp only [Except.bind,MachoBytes.raw_length]
    by_cases room : 109 + ident.val.length + 32 * hashes.val.length < 2 ^ 32
    · obtain ⟨e,bad⟩ := record_error (r := directoryFields (asked ident limit base size main hashes) ident.val.length)
        ⟨(4,limit.val),by simp [directoryFields,asked],fun h => no ⟨count,clean,h,room⟩⟩
      rw [bad]
      cases bigRecord (heading ident.val.length hashes.val.length) <;> exact ⟨_,rfl⟩
    · obtain ⟨e,bad⟩ := record_error (r := heading ident.val.length hashes.val.length)
        ⟨(4,20 + (88 + ident.val.length + 1 + 32 * hashes.val.length)),by simp [heading],by simp; omega⟩
      rw [bad]; exact ⟨e,rfl⟩
  · have number : (hashes.val.map digest).toArray.size = hashes.val.length := by simp
    have power : 2 ^ Nat.log2 4096 = 4096 := by decide +kernel
    unfold writeSignature
    simp only [asked,number,count,power,decide_true,decide_false]
    exact ⟨_,rfl⟩

/-! ### Bald's signature -/

/-- The rest of `encode` appends `w`, if it fits. -/
def Ends (out : Buffer) (w : List UInt8) (run : Result (core.result.Result Buffer Refusal)) : Prop :=
  out.val.length + w.length ≤ Std.Usize.max → ∃ v, run = ok (.Ok v) ∧ raw v.val = raw out.val ++ w

private theorem step {out : Buffer} {s : Slice Std.U8} {w t : List UInt8}
    {f : Buffer → Result (core.result.Result Buffer Refusal)} (is : raw s.val = w) (rest : ∀ v, Ends v t (f v)) :
    Ends out (w ++ t) (push out s >>= f) := by
  intro room
  subst is
  rw [List.length_append] at room
  obtain ⟨v,run,wrote,len⟩ := puts out s (by omega)
  obtain ⟨z,more,all⟩ := rest v (by omega)
  exact ⟨z,by rw [run,bind_tc_ok]; exact more,by rw [all,wrote,List.append_assoc]⟩

/-- All page hashes as one slice, if memory can hold them. -/
private theorem flattened (hashes : Slice (Array Std.U8 32#usize)) (room : 32 * hashes.val.length ≤ Std.Usize.max) :
    ∃ s : Slice Std.U8, core.slice.SliceArray.as_flattened hashes = ok s ∧
      raw s.val = hashes.val.flatMap fun h => raw h.val := by
  have size : (hashes.val.flatMap (·.val)).length = 32 * hashes.val.length := by
    simp [List.length_flatMap,Nat.mul_comm]
  refine ⟨Slice.from (hashes.val.flatMap (·.val)) (by omega),?_,?_⟩
  · unfold core.slice.SliceArray.as_flattened
    exact dite_eq_left (by omega)
  · rw [Slice.from_val]
    simp [raw,List.map_flatMap]

private theorem narrow64 (x : Std.U64) :
    (x.val < 2 ^ 32 ∧ ∃ y : Std.U32, core.convert.num.TryFromU32U64.try_from x = ok (.Ok y) ∧ y.val = x.val) ∨
      (¬ x.val < 2 ^ 32 ∧ ∃ e, core.convert.num.TryFromU32U64.try_from x = ok (.Err e)) := by
  have top : UScalar.max .U32 = 2 ^ 32 - 1 := by simp [U32.max,U32.numBits]
  unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
  by_cases h : x.val < 2 ^ 32
  · refine .inl ⟨h,_,ite_eq_left (by omega),?_⟩
    change (x.bv.setWidth 32).toNat = x.bv.toNat
    rw [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt h
  · exact .inr ⟨h,_,ite_eq_right (by omega)⟩

private theorem last {α : Type} {out : Buffer} {w : List UInt8} {first : Result α} {i : α} {run : α → Result Buffer}
    (start : first = ok i) (h : Puts out w (run i)) : Ends out w (first >>= fun i => run i >>= fun v => ok (.Ok v)) := by
  intro room
  obtain ⟨v,run,wrote,_⟩ := h room
  exact ⟨v,by rw [start,bind_tc_ok,run,bind_tc_ok],wrote⟩

private theorem slots (x : Std.U32) : ∃ p, 1#u32 <<< bald_macho_types.CS_PAGE_SIZE_LOG2 = ok p ∧
    Std.U32.wrapping_shl 1#u32 (UScalar.cast .U32 bald_macho_types.CS_PAGE_SIZE_LOG2) = p ∧
    ∃ n, core.num.U32.div_ceil x p = ok n ∧ n.val = pageCount x.val 4096 := by
  refine ⟨4096#u32,?_,?_,?_⟩
  · unfold bald_macho_types.CS_PAGE_SIZE_LOG2; rfl
  · unfold bald_macho_types.CS_PAGE_SIZE_LOG2; rfl
  · obtain ⟨n,run,lo,hi⟩ := Straight.result (core.num.U32.div_ceil.spec_bounds x 4096#u32 (by decide))
    refine ⟨n,run,?_⟩
    change x.val ≤ n.val * 4096 at lo
    change n.val * 4096 < x.val + 4096 at hi
    unfold pageCount; omega

/-- `encode` writes the reference's signature, and refuses what it refuses. -/
theorem encode_signs (ident : Slice Std.U8) (len : Std.Usize) (limit base size : Std.U64) (main : Bool)
    (hashes : Slice (Array Std.U8 32#usize)) (inside : limit.val ≤ len.val) :
    match writeSignature (asked ident limit base size main hashes) with
    | .ok w => ∃ out, encode ident len limit base size main hashes = ok (.Ok out) ∧ raw out.val = w
    | .error _ => ∃ e, encode ident len limit base size main hashes = ok (.Err e) := by
  have kind : bald_macho_types.CS_ADHOC ||| bald_macho_types.CS_LINKER_SIGNED = 0x20002#u32 := by
    unfold bald_macho_types.CS_ADHOC bald_macho_types.CS_LINKER_SIGNED; rfl
  have cast : (UScalar.cast .U64 len).val = len.val := by simp
  have fine : ¬ limit > UScalar.cast .U64 len := by
    intro h; have : (UScalar.cast .U64 len).val < limit.val := h; omega
  obtain ⟨small,x,t1,z1⟩ | ⟨wide,_,t1⟩ := narrow64 limit
  case inr =>
    obtain ⟨_,bad⟩ := unwritten ident limit base size main hashes fun h => wide h.2.2.1
    rw [bad]
    exact ⟨_,by simp only [encode]; follow [t1,encode.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefusal.call_once]; rfl⟩
  obtain ⟨p,shift,wshift,n,divide,pages⟩ := slots x
  rw [z1] at pages
  have grow : (UScalar.cast .Usize n).val = n.val := by simp
  obtain ⟨r,run,⟨⟨clean,room⟩,z,rfl,zs,zd,zt⟩ | ⟨no,e,rfl⟩⟩ := sizes ident (UScalar.cast .Usize n)
  case inr =>
    obtain ⟨_,bad⟩ := unwritten ident limit base size main hashes fun h => no ⟨h.2.1,by
      rw [grow,pages,← h.1]; exact h.2.2.2⟩
    rw [bad]
    exact ⟨_,by simp only [encode]; follow [t1,fine,shift,wshift,divide,run]; rfl⟩
  rw [grow] at room zs zd zt
  by_cases count : hashes.val.length = n.val
  case neg =>
    obtain ⟨_,bad⟩ := unwritten ident limit base size main hashes fun h => count (by rw [h.1,pages])
    have differ : (Slice.len hashes != UScalar.cast .Usize n) = true := by
      rw [bne_iff_ne]
      intro h; exact count (by rw [← grow,← h]; simp)
    rw [bad]
    exact ⟨_,by simp only [encode]; follow [t1,fine,shift,wshift,divide,run,differ]; rfl⟩
  have same : (Slice.len hashes != UScalar.cast .Usize n) = false := by
    rw [bne_eq_false_iff_eq,UScalar.eq_equiv,grow]; simpa using count
  rw [written ident limit base size main hashes (by rw [count,pages]) clean small (by omega)]
  have big := small_size
  have hc : (UScalar.cast .U32 CD_HEADER).val = 88 := by unfold CD_HEADER; simp
  have hl : (UScalar.cast .U32 (Slice.len ident)).val = ident.val.length := by
    change ((Slice.len ident).bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    have : (Slice.len ident).bv.toNat = ident.val.length := by simp
    rw [this]; exact Nat.mod_eq_of_lt (by omega)
  have top : Std.U32.max = 2 ^ 32 - 1 := by simp [U32.max,U32.numBits]
  obtain ⟨o1,p1,q1,r1⟩ := Straight.plus32 (UScalar.cast .U32 CD_HEADER) (UScalar.cast .U32 (Slice.len ident)) (by omega)
  obtain ⟨o2,p2,q2,r2⟩ := Straight.plus32 o1 1#u32 (by change _ + 1 ≤ _; omega)
  replace r2 : o2.val = o1.val + 1 := r2
  obtain ⟨o3,p3,q3,r3⟩ := Straight.plusSize SUPERBLOB_HEADER BLOB_INDEX (by
    unfold SUPERBLOB_HEADER BLOB_INDEX; change 12 + 8 ≤ _; omega)
  have o3 : (UScalar.cast .U32 o3).val = 20 := by
    have : o3.val = 20 := by rw [r3]; unfold SUPERBLOB_HEADER BLOB_INDEX; rfl
    change (o3.bv.setWidth 32).toNat = 20
    rw [BitVec.toNat_setWidth]; change o3.val % _ = 20; rw [this]
  have flag : (if main then ok bald_macho_types.CS_EXECSEG_MAIN_BINARY else ok 0#u64) =
      ok (if main then 1#u64 else 0#u64) := by
    unfold bald_macho_types.CS_EXECSEG_MAIN_BINARY; cases main <;> rfl
  have flag' : (if main then 1#u64 else 0#u64 : Std.U64).val = if main then 1 else 0 := by cases main <;> rfl
  suffices h : Ends (alloc.vec.Vec.with_capacity Std.U8 (UScalar.cast .Usize z.total))
      (numbers (heading ident.val.length hashes.val.length) ++
        (numbers (directoryFields (asked ident limit base size main hashes) ident.val.length) ++
          ((raw ident.val ++ [0]) ++ hashes.val.flatMap fun h => raw h.val)))
      (encode ident len limit base size main hashes) by
    have none : (alloc.vec.Vec.with_capacity Std.U8 (UScalar.cast .Usize z.total)).val = [] := rfl
    obtain ⟨v,run,wrote⟩ := h (by
      have flat : (hashes.val.flatMap fun h => raw h.val).length = 32 * hashes.val.length := by
        simp [List.length_flatMap,Nat.mul_comm]
      rw [none]
      simp only [List.length_append,flat]
      simp [numbers,heading,directoryFields]
      omega)
    rw [none] at wrote
    exact ⟨v,run,wrote⟩
  simp only [encode]
  follow [t1,fine,shift,wshift,divide,run,same,kind,p1,q1,p2,q2,p3,q3,flag]
  have power : Nat.log2 4096 = 12 := by decide +kernel
  simp only [numbers,heading,directoryFields,asked,List.flatMap_cons,List.flatMap_nil,List.append_assoc,List.append_nil,
    List.size_toArray,List.length_map,power]
  refine step ((be32 _).trans (congrArg (be 4) (by unfold bald_macho_types.CSMAGIC_EMBEDDED_SIGNATURE; rfl))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by omega))) fun _ => ?_
  refine step (be32 _) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by unfold bald_macho_types.CSSLOT_CODEDIRECTORY; rfl))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) o3)) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by unfold bald_macho_types.CSMAGIC_CODEDIRECTORY; rfl))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by omega))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by unfold bald_macho_types.CODEDIRECTORY_VERSION; rfl))) fun _ => ?_
  refine step (be32 _) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by omega))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) hc)) fun _ => ?_
  refine step (be32 _) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) (by omega))) fun _ => ?_
  refine step ((be32 _).trans (congrArg (be 4) z1)) fun _ => ?_
  have joined : ∀ t, be 1 32 ++ (be 1 2 ++ (be 1 0 ++ (be 1 12 ++ (be 4 0 ++ (be 4 0 ++ (be 4 0 ++ (be 4 0 ++ (be 8 0 ++ t)))))))) =
      [32,2,0,12] ++ (List.replicate 24 0 ++ t) := fun _ => rfl
  rw [joined]
  refine step (by unfold bald_macho_types.CS_HASHTYPE_SHA256 bald_macho_types.CS_PAGE_SIZE_LOG2; rfl) fun _ => ?_
  refine step (by simp [Array.to_slice,raw]) fun _ => ?_
  refine step (be64 _) fun _ => ?_
  refine step (be64 _) fun _ => ?_
  refine step ((be64 _).trans (congrArg (be 8) flag')) fun _ => ?_
  refine step (rfl) fun _ => ?_
  refine step (by rfl) fun out => ?_
  obtain ⟨all,flat,are⟩ := flattened hashes (by omega)
  rw [← are]
  exact last flat (puts out all)



/-- `encode` refuses a limit past the end of the file. -/
theorem encode_beyond (ident : Slice Std.U8) (len : Std.Usize) (limit base size : Std.U64) (main : Bool)
    (hashes : Slice (Array Std.U8 32#usize)) (outside : len.val < limit.val) :
    ∃ e, encode ident len limit base size main hashes = ok (.Err e) := by
  have far : limit > UScalar.cast .U64 len := by
    change (UScalar.cast .U64 len).val < limit.val
    have cast : (UScalar.cast .U64 len).val = len.val := by simp
    omega
  obtain ⟨_,x,t1,_⟩ | ⟨_,_,t1⟩ := narrow64 limit
  · exact ⟨_,by simp only [encode]; follow [t1,far,ite_true]; rfl⟩
  · exact ⟨_,by simp only [encode]; follow [t1,encode.closure.Insts.CoreOpsFunctionFnOnceTupleTryFromIntErrorRefusal.call_once]; rfl⟩

#print axioms encode_signs
#print axioms encode_beyond
end MachoSeal
