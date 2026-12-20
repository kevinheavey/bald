import RelrSparseBounds

/-! The replacement linker's ELF64 RELA reader. The checked slice is
extracted. The unaligned POD copy is specialized to the packed layout. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.Mixed
open decode Edit Reader Replay

def readRow (s : Bytes) (p : Nat) : Rela :=
  { offset := scalar (field s p 8)
    kind := scalar (field s (p+8) 4)
    sym := scalar (field s (p+12) 4)
    addend := ⟨BitVec.ofNat 64 (field s (p+16) 8)⟩ }

theorem infoLayout (r : Rela) :
    octets 8 (infoBits r) = octets 4 r.kind.val ++ octets 4 r.sym.val := by
  have bound : r.kind.val < 2^32 := r.kind.bv.isLt
  rw [infoBits, Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt bound]
  simp [octets, Nat.div_div_eq_div_mul]
  omega

/-- Reading the 24 bytes produced by the extracted encoder recovers the
record, including high symbol bits and negative addends. -/
theorem readEncoded (s : Bytes) (p : Nat) (r : Rela) (a : Std.Array Std.U8 24#usize)
    (encoded : r.encode = ok a) (stored : (s.val.drop p).take 24 = a.val) :
    readRow s p = r := by
  have e := encodeRow r
  rw [encoded, WP.spec_ok] at e
  rw [← stored, wire, infoLayout] at e
  have part (i n : Nat) (hi : i + n ≤ 24) :
      field s (p+i) n = value (((octets 8 r.offset.val ++
        (octets 4 r.kind.val ++ octets 4 r.sym.val) ++ octets 8 r.addend.bv.toNat).drop i).take n) := by
    rw [← e]
    simp [field, ← List.map_drop, ← List.map_take, List.drop_take, List.drop_drop,
      List.take_take, show n ≤ 24 - i by omega]
  have off : field s p 8 = r.offset.val := by
    have h := part 0 8 (by decide)
    have fit : r.offset.val < 2^64 := r.offset.bv.isLt
    simp [octets, value] at h
    omega
  have k : field s (p+8) 4 = r.kind.val := by
    have h := part 8 4 (by decide)
    have fit : r.kind.val < 2^32 := r.kind.bv.isLt
    simp [octets, value] at h
    omega
  have sym : field s (p+12) 4 = r.sym.val := by
    have h := part 12 4 (by decide)
    have fit : r.sym.val < 2^32 := r.sym.bv.isLt
    simp [octets, value] at h
    omega
  have signed : field s (p+16) 8 = r.addend.bv.toNat := by
    have h := part 16 8 (by decide)
    have fit : r.addend.bv.toNat < 2^64 := r.addend.bv.isLt
    simp [octets, value] at h
    omega
  simp [readRow, off, k, sym, signed, asScalar]

#print axioms readEncoded

def readRows (s : Bytes) (p size : Nat) : List Rela :=
  (List.range (size / 24)).map fun i => readRow s (p + i * 24)

theorem sliceRow (s data : Bytes) (base size pos : Nat)
    (part : data.val = (s.val.drop base).take size) (fits : pos + 24 ≤ size) :
    readRow data pos = readRow s (base + pos) := by
  have fields (i n : Nat) (h : i + n ≤ 24) :
      field data (pos+i) n = field s (base+pos+i) n := by
    simp [field, part, List.drop_take, List.drop_drop, List.take_take, Nat.add_assoc,
      show n ≤ size - (pos+i) by omega]
  have first := fields 0 8 (by decide)
  simp only [Nat.add_zero] at first
  rw [readRow, readRow, first, fields 8 4 (by decide), fields 12 4 (by decide), fields 16 8 (by decide)]

private theorem concatValue (xs ys : List Nat) :
    value (xs ++ ys) = value xs + 256^xs.length * value ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.cons_append, value, ih, List.length_cons, pow_succ]
    ring

private theorem info (s : Bytes) (p : Nat) (fits : p + 8 ≤ s.val.length) :
    field s p 8 = field s p 4 + 2^32 * field s (p+4) 4 := by
  have len : ((s.val.drop p).take 4).length = 4 := by simp; omega
  unfold field
  rw [show 8 = 4+4 by rfl, List.take_add, List.map_append, concatValue, List.length_map, len,
    List.drop_drop]
  rfl

private theorem narrow (x : Std.U64) (h : x.val < 2^32) :
    core.convert.num.TryFromU32U64.try_from x =
      ok (.Ok (scalar x.val)) := by
  unfold core.convert.num.TryFromU32U64.try_from core.num.tryFromUScalar
  split
  · rfl
  · scalar_tac

-- Only the unchecked build uses wrapping_shr.
set_option linter.unusedSimpArgs false in
private theorem symEq (r : RawRela) : r.sym = ok (scalar (r.r_info.val / 2^32)) := by
  let x : Std.U64 := ⟨r.r_info.bv >>> 32⟩
  have eq : x.val = r.r_info.val / 2^32 := by
    change (r.r_info.bv >>> 32).toNat = _
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    rfl
  have hi : r.r_info.val < 2^64 := r.r_info.bv.isLt
  have shift : (r.r_info >>> 32#i32 : Result Std.U64) = ok x := rfl
  have wrap : r.r_info.wrapping_shr (IScalar.hcast .U32 32#i32) = x := rfl
  simp [RawRela.sym, lift, shift, wrap, narrow x (by omega), eq, core.result.Result.expect]

private theorem typeEq (r : RawRela) : r.rtype = ok (scalar (r.r_info.val % 2^32)) := by
  let x := r.r_info &&& core.convert.num.FromU64U32.from core.num.U32.MAX
  have eq : x.val = r.r_info.val % 2^32 := by
    change r.r_info.val &&& (2^32-1) = _
    exact Nat.and_two_pow_sub_one_eq_mod _ _
  have h : x.val < 2^32 := by omega
  simp only [RawRela.rtype, lift, bind_ok]
  rw [narrow x h, bind_ok, eq]
  rfl

private theorem rawEq (s : Bytes) (len : s.val.length = 24) :
    ∃ r, read_unaligned s = ok r ∧ Rela.from_le r = ok (readRow s 0) := by
  obtain ⟨off, ro, ho⟩ := read64 s 0#usize (by simp [len])
  obtain ⟨bits, ri, hi⟩ := read64 s 8#usize (by simp [len])
  obtain ⟨add, ra, ha⟩ := read64 s 16#usize (by simp [len])
  simp at ho hi ha
  have first : field s 8 4 < 2^32 := fieldBound _ _ 4
  have unpack : field s 8 8 = field s 8 4 + 2^32 * field s 12 4 := info s 8 (by omega)
  have kind : bits.val % 2^32 = field s 8 4 := by omega
  have sym : bits.val / 2^32 = field s 12 4 := by omega
  refine ⟨⟨off, bits, UScalar.hcast .I64 add⟩, ?_, ?_⟩
  · have native (i : Std.Usize) : native_at s i = u64_at s i := by rfl
    simp [read_unaligned, native, ro, ri, ra, core.option.Option.unwrap, lift]
  · simp only [Rela.from_le, core.num.U64.native_identity, core.num.I64.native_identity, lift,
      Rela.Insts.CoreConvertFromRawRela.from, symEq, typeEq, bind_ok, kind, sym,
      readRow, Nat.zero_add, ← ho, ← ha, asScalar]
    simp [UScalar.hcast]

private theorem sliceEq (s : Bytes) (p : Std.Usize) :
    decode.slice s p 24#usize = ok (Reader.window s p.val 24) := by
  have mx := s.property
  have add := Std.Usize.checked_add_bv_spec p 24#usize
  cases h : Std.Usize.checked_add p 24#usize with
  | none =>
    rw [h] at add
    simp at add
    simp [decode.slice, range_end, lift, h, core.option.Option.filter, core.option.Try.branch,
      core.option.FromResidual.from_residual, Reader.window, show ¬p.val + 24 ≤ s.val.length by omega]
  | some x =>
    rw [h] at add
    have e : x.val = p.val + 24 := by simpa using add.2.1
    simp [decode.slice, range_end, lift, h, core.option.Option.filter,
      range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,
      core.option.Try.branch, core.option.FromResidual.from_residual, Reader.window, e,
      core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index, List.slice]
    split_ifs <;> simp_all

/-- Any byte offset, including unaligned, truncated and overflowing ranges. -/
theorem readAt (s : Bytes) (p : Std.Usize) :
    Rela.read s p = ok (if p.val + 24 ≤ s.val.length then some (readRow s p.val) else none) := by
  simp only [Rela.read, pod, RELA_SIZE, sliceEq, bind_ok, Reader.window]
  split
  · rename_i h
    let part := (s.val.drop p.val).take 24
    have len : part.length = 24 := by simp [part]; omega
    let data := Slice.from part (by rw [len]; scalar_tac)
    obtain ⟨r, read, conv⟩ := rawEq data (by simpa [data] using len)
    have eq := sliceRow s data p.val 24 0 (by simp [data, part]) (by decide)
    simp only [Nat.add_zero] at eq
    unfold data part at read conv eq
    simp [core.option.Try.branch, read, core.option.Option.map,
      P.Insts.CoreOpsFunctionFnOnceTupleRawRelaRela.call_once, conv, eq]
  · simp [core.option.Try.branch, core.option.FromResidual.from_residual, core.option.Option.map]

theorem roundTrip (s : Bytes) (p : Std.Usize) (r : Rela) (a : Std.Array Std.U8 24#usize)
    (encoded : r.encode = ok a) (stored : (s.val.drop p.val).take 24 = a.val) :
    Rela.read s p = ok (some r) := by
  have len := congrArg List.length stored
  simp at len
  rw [readAt, ite_eq_left (by omega), readEncoded s p.val r a encoded stored]

/-- PLT callers take complete chunks and pass each one to Rela::read at offset zero. -/
def chunks (s : Bytes) : List Nat → Result (List Rela)
  | [] => ok []
  | i :: is => do
    let part ← decode.slice s (InPlace.idx (i*24)) 24#usize
    match part with
    | none => fail .panic
    | some data =>
      let row ← Rela.read data 0#usize
      match row with
      | none => fail .panic
      | some r =>
        let rest ← chunks s is
        ok (r :: rest)

private theorem chunksEq (s : Bytes) (is : List Nat) (fits : ∀ i ∈ is, i < s.val.length / 24) :
    chunks s is = ok (is.map fun i => readRow s (i*24)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have h := fits _ List.mem_cons_self
    have bound := s.property
    have idx := InPlace.idxVal (i*24) (by omega)
    have part : ∃ t, decode.slice s (InPlace.idx (i*24)) 24#usize = ok (some t) ∧
        t.val = (s.val.drop (i*24)).take 24 := by
      rw [sliceEq, Reader.window, idx, dite_eq_left (by omega)]
      exact ⟨_, rfl, by simp⟩
    obtain ⟨data, read, eq⟩ := part
    have len : data.val.length = 24 := by simp [eq]; omega
    have one := sliceRow s data (i*24) 24 0 eq (by decide)
    simp [chunks, read, readAt, len, one, ih (fun j hj => fits j (List.mem_cons_of_mem _ hj))]

theorem readChunks (s : Bytes) :
    chunks s (List.range (s.val.length / 24)) = ok (readRows s 0 s.val.length) := by
  rw [chunksEq s _ (by simp)]
  simp [readRows]

#print axioms readAt
#print axioms roundTrip
#print axioms readChunks
end Relr.Extracted.Mixed
