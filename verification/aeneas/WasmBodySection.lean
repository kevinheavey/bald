import WasmBodyCode

/-! The code section: its number of functions, the linker's own bodies and those of the inputs. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_image_code LinkBytes bald_par
open CoreLink (Codec putAll)
namespace WasmBody
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bodies of the inputs, as `emit` asks for them. -/
abbrev natives : bodies.Bodies Native := Native.Insts.Bald_wasm_image_codeBodiesBodies

/-- What Rust's types say of the functions that stay foreign here: none changes the length of the bytes that it is lent. -/
structure Lengths : Prop where
  write : ∀ (p : bald_wasm_image_code.bald_wasm_patch.PatchSource) offsets s r t, bald_wasm_image_code.bald_wasm_patch.PatchSource.write p offsets s = ok (r, t) → t.val.length = s.val.length
  rewrite : ∀ (n : Native) k s r t, Native.rewrite n k s = ok (r, t) → t.val.length = s.val.length
  slot : ∀ s n t, bald_wasm_incr_fingerprint.fill_slot s n = ok t → t.val.length = s.val.length

theorem index_to {s : Slice Std.U8} {n : Std.Usize} {x} {back}
    (h : core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s ⟨n⟩ = ok (x, back)) :
    n.val ≤ s.val.length ∧ x.val = s.val.take n.val ∧
      ∀ t : Slice Std.U8, t.val.length = n.val → (back t).val = t.val ++ s.val.drop n.val := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.index_mut _ _ = _ at h
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut at h
  split at h
  rotate_left
  · simp at h
  next le =>
  cases same h
  have le : n.val ≤ s.val.length := by simpa using le
  refine ⟨le, by simp [List.slice], fun t len => ?_⟩
  show (Slice.from _ _).val = _
  rw [Slice.from_val]
  unfold List.setSlice!
  simp only [List.take_zero, List.nil_append, Nat.sub_zero, Nat.zero_add]
  rw [show min t.val.length s.val.length = t.val.length by omega, List.take_length, len]

/-- What `write` does for one function: a body that keeps its size is patched where it is, and may have room after it. -/
theorem native_write {n : Native} {oi ci : Std.Usize} {s t : Slice Std.U8} {r}
    (run : natives.write n (oi, ci) s = ok (r, t)) :
    (Native.names_segments n (oi, ci) = ok true ∧ Native.rewrite n (oi, ci) s = ok (r, t)) ∨
    Native.names_segments n (oi, ci) = ok false ∧ ∃ source size, bald_wasm_image_code.bald_wasm_patch.Patcher.code n.patcher oi ci = ok source ∧
      bald_wasm_image_code.bald_wasm_patch.PatchSource.size source = ok size ∧
      ((∃ e, r = .Err e ∧ t = s) ∨ size.val ≤ s.val.length ∧ ∃ (x x' : Slice Std.U8) (r' : _) (t' : Slice Std.U8), x.val = s.val.take size.val ∧
        bald_wasm_image_code.bald_wasm_patch.PatchSource.write source n.code_offsets x = ok (r', x') ∧
        (x'.val.length = size.val → t'.val = x'.val ++ s.val.drop size.val) ∧
        ((∃ e, r = .Err e ∧ t = t') ∨ r' = .Ok () ∧ (t = t' ∧ (r = .Ok () → t'.val.length ≤ size.val) ∨
          r = .Ok () ∧ bald_wasm_incr_fingerprint.fill_slot t' size = ok t ∧ size.val < t'.val.length))) := by
  change Native.Insts.Bald_wasm_image_codeBodiesBodies.write n (oi, ci) s = _ at run
  unfold Native.Insts.Bald_wasm_image_codeBodiesBodies.write at run
  unbind run with seg, hseg
  cases seg with
  | true => exact .inl ⟨hseg, run⟩
  | false =>
  refine .inr ⟨hseg, ?_⟩
  simp only [Bool.false_eq_true, ite_false] at run
  unbind run with source, hs
  unbind run with size, hz
  refine ⟨source, size, hs, hz, ?_⟩
  unbind run with c, hc
  cases not_ok hc
  split at run
  · unbind run with a, ha
    simp [anyhow.__private.format_err] at run
    exact .inl ⟨_, run.1.symm, run.2.symm⟩
  next le =>
  refine .inr ⟨by simpa using le, ?_⟩
  unbind run with ⟨x, back⟩, hx
  obtain ⟨_, x_, back_⟩ := index_to hx
  simp only [uncurry_apply_pair] at run
  unbind run with ⟨r', x'⟩, hw
  refine ⟨x, x', r', back x', x_, hw, back_ x', ?_⟩
  cases r' with
  | Err e =>
    simp [residual] at run
    exact .inl ⟨_, run.1.symm, run.2.symm⟩
  | Ok u =>
  simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
  split at run
  · next more =>
    unbind run with y, hy
    unbind run with o, ho
    unbind run with q, hq
    unbind run with q', hq'
    split at run
    · unbind run with a, ha
      simp [anyhow.__private.format_err] at run
      exact .inl ⟨_, run.1.symm, run.2.symm⟩
    · unbind run with t', ht
      cases same run
      exact .inr ⟨rfl, .inr ⟨rfl, ht, by simpa using more⟩⟩
  · next more =>
    cases same run
    exact .inr ⟨rfl, .inl ⟨rfl, fun _ => by simpa using more⟩⟩

theorem keeps (l : Lengths) (n : Native) : Keeps natives n := by
  intro ⟨oi, ci⟩ s r t run
  rcases native_write run with ⟨_, run⟩ | ⟨_, source, size, _, _, ⟨_, _, rfl⟩ | ⟨le, x, x', r', t', x_, hw, join, rest⟩⟩
  · exact l.rewrite _ _ _ _ _ run
  · rfl
  · have len := l.write _ _ _ _ _ hw
    have x_len : x.val.length = size.val := by rw [x_, List.length_take]; omega
    have t_len : t'.val.length = s.val.length := by
      rw [join (by omega), List.length_append, List.length_drop]; omega
    rcases rest with ⟨_, _, rfl⟩ | ⟨_, ⟨rfl, _⟩ | ⟨_, slot, _⟩⟩
    · exact t_len
    · exact t_len
    · rw [l.slot _ _ _ slot, t_len]

theorem puts_ok {out w : Buffer} {s : ByteArray} {r : Result Buffer} (h : Puts out s r) (room : out.val.length+s.size ≤ Std.Usize.max)
    (run : r = ok w) : bytes w.val = bytes out.val ++ s := by
  obtain ⟨w', run', wrote⟩ := h room
  cases same (run'.symm.trans run)
  exact wrote

theorem extended {v w : alloc.vec.Vec Std.U8} {s : Slice Std.U8} (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w) :
    w.val = v.val ++ s.val := by
  obtain ⟨w', run, wrote⟩ : ∃ w', alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok w' ∧ w'.val = v.val ++ s.val := by
    by_cases fits : v.val.length+s.val.length ≤ Std.Usize.max
    · exact Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (fun _ _ => rfl) (by simpa using fits))
    · unfold alloc.vec.Vec.extend_from_slice at h
      rw [dite_eq_right (by simpa using fits)] at h
      simp at h
  cases same (run.symm.trans h)
  exact wrote

theorem split_ok {α : Type} {s x y : Slice α} {n : Std.Usize} (h : core.slice.Slice.split_at s n = ok (x, y)) :
    x.val = s.val.take n.val ∧ y.val = s.val.drop n.val := by
  unfold core.slice.Slice.split_at at h
  split at h
  · cases same h; simp [List.splitAt_eq]
  · simp at h

theorem wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  have := x.hBounds
  simp only [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have : (2 : Nat)^32 ≤ 2^UScalarTy.Usize.numBits := Nat.pow_le_pow_right (by decide) (by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])
  exact Nat.lt_of_lt_of_le ‹_› this

/-- What `native` makes of the functions, those with a changed signature first. -/
def host (input : Input) (padded : alloc.vec.Vec Bool) (base : Std.Usize) : Native :=
  { patcher := input.patcher, code_offsets := input.code_offsets, passive_ids := input.passive_ids, element_ids := input.element_ids, padded, base }

/-- **The bodies of the inputs**, with the linker's traps between them. -/
theorem native_ok (l : Lengths) {par : Par} {input : Input} {output out : Buffer} {base : Std.Usize}
    (room : base.val+input.code_offset.val ≤ Std.Usize.max)
    (run : native par input output base = ok (.Ok (), out)) :
    out.val.length = base.val+input.code_offset.val ∧ ∃ padded, padding input.patcher = ok padded ∧ ∃ ts us,
      Rows natives (host input padded base) output.val.length (input.functions.val.take input.signature_prefix.val) ts ∧
      Rows natives (host input padded base) (output.val.length+(text ts).size+input.code_middle.val.length)
        (input.functions.val.drop input.signature_prefix.val) us ∧
      bytes out.val = bytes output.val ++ text ts ++ bytes input.code_middle.val ++ text us := by
  unfold native at run
  unbind run with padded, hp
  unbind run with ⟨sig, rest⟩, hs
  obtain ⟨sig_, rest_⟩ := split_ok hs
  simp only [uncurry_apply_pair] at run
  unbind run with o, ho
  suffices both : ∀ {stop i1 : Std.Usize} {output1 output2 : Buffer},
      bodies.code_bodies natives par output sig stop (host input padded base) input.pool = ok (.Ok (), output1) →
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 output1 input.code_middle = ok output2 → i1.val = base.val+input.code_offset.val →
      bodies.code_bodies natives par output2 rest i1 (host input padded base) input.pool = ok (.Ok (), out) →
      out.val.length = base.val+input.code_offset.val ∧ ∃ ts us,
        Rows natives (host input padded base) output.val.length (input.functions.val.take input.signature_prefix.val) ts ∧
        Rows natives (host input padded base) (output.val.length+(text ts).size+input.code_middle.val.length)
          (input.functions.val.drop input.signature_prefix.val) us ∧
        bytes out.val = bytes output.val ++ text ts ++ bytes input.code_middle.val ++ text us by
    cases o with
    | none =>
      dsimp only at run
      unbind run with ⟨r, output1⟩, h1
      cases r with
      | Err e => simp [residual] at run
      | Ok u =>
      simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
      unbind run with output2, h2
      unbind run with i, hi
      unbind run with i1, hi1
      have i_ : i.val = input.code_offset.val := by rw [lifted hi]; exact wide _
      have i1_ := plus (by first | exact .inl hi1 | exact .inr hi1) (by omega)
      obtain ⟨len, ts, us, all⟩ := both h1 h2 (by omega) run
      exact ⟨len, padded, hp, ts, us, all⟩
    | some last =>
      dsimp only at run
      unbind run with r, hr
      cases r with
      | Err e => simp [residual] at run
      | Ok r =>
      simp only [branch_ok, bind_ok] at run
      unbind run with ⟨r, output1⟩, h1
      cases r with
      | Err e => simp [residual] at run
      | Ok u =>
      simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
      unbind run with output2, h2
      unbind run with i, hi
      unbind run with i1, hi1
      have i_ : i.val = input.code_offset.val := by rw [lifted hi]; exact wide _
      have i1_ := plus (by first | exact .inl hi1 | exact .inr hi1) (by omega)
      obtain ⟨len, ts, us, all⟩ := both h1 h2 (by omega) run
      exact ⟨len, padded, hp, ts, us, all⟩
  intro stop i1 output1 output2 one middle i1_ two
  obtain ⟨len1, ts, rows1, wrote1⟩ := code_bodies_ok natives _ (keeps l _) one
  obtain ⟨len2, us, rows2, wrote2⟩ := code_bodies_ok natives _ (keeps l _) two
  have middle := extended middle
  have at_ : output2.val.length = output.val.length+(text ts).size+input.code_middle.val.length := by
    have := congrArg ByteArray.size wrote1
    rw [ByteArray.size_append, bytes_size, bytes_size] at this
    rw [middle, List.length_append, this]
  rw [at_, rest_] at rows2
  rw [sig_] at rows1
  exact ⟨by omega, ts, us, rows1, rows2, by rw [wrote2, middle, bytes_append, wrote1]⟩

theorem uint_same : @bald_wasm_image_code.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl
theorem section_same : @bald_wasm_image_code.bald_wasm_binary.binary.section = @_root_.bald_wasm_binary.binary.section := rfl

theorem uint_ok {out w : Buffer} {n : Std.U32} (room : out.val.length+5 ≤ Std.Usize.max)
    (run : bald_wasm_image_code.bald_wasm_binary.binary.uint out n = ok w) : bytes w.val = bytes out.val ++ Codec.u32.put n.val := by
  rw [uint_same] at run
  have five : (Codec.u32.put n.val).size ≤ 5 := by
    obtain ⟨field, k, _, small, is⟩ := WasmBytes.uint_bytes_put n
    rw [← is, bytes_size, List.length_take]; omega
  exact puts_ok (WasmBytes.uint_put out n) (by omega) run

theorem u32_size (n : Nat) (h : n < 2^32) : (Codec.u32.put n).size ≤ 5 := by
  obtain ⟨field, k, _, few, is⟩ := WasmBytes.uint_bytes_put ⟨BitVec.ofNat 32 n⟩
  have : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
    show (BitVec.ofNat 32 n).toNat = n
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  rw [this] at is
  rw [← is, bytes_size, List.length_take]; omega

theorem ten : raw 10#u8 = 10 := rfl

theorem section_ok {out w : Buffer} {s : Slice Std.U8} (room : out.val.length+6+s.val.length ≤ Std.Usize.max) (few : s.val.length < 2^32)
    (run : bald_wasm_image_code.bald_wasm_binary.binary.section out 10#u8 s = ok w) :
    bytes w.val = bytes out.val ++ (CoreLink.single 10 ++ Codec.blob.put (bytes s.val)) := by
  rw [section_same] at run
  have five := u32_size s.val.length few
  have := (Puts.push out 10#u8).bind fun w => WasmBytes.blob_put w s few
  rw [ten] at this
  refine puts_ok this ?_ run
  have : (Codec.blob.put (bytes s.val)).size = (Codec.u32.put s.val.length).size+s.val.length := by
    rw [blob_size, ByteArray.size_append, bytes_size]; rfl
  rw [ByteArray.size_append, this]
  show _+(1+_) ≤ _
  omega

/-- The section's contents. The bodies of the inputs, `ts` and `us`, are where layout planned them. -/
def Contents (input : Input) (base : Std.Usize) (c : ByteArray) : Prop :=
  ∃ ts us padded, padding input.patcher = ok padded ∧
    c = Codec.u32.put input.function_count.val ++ bytes input.code_prefix.val ++ text ts ++ bytes input.code_middle.val ++ text us ++
      bytes input.code_tail.val ∧
    c.size = input.code_offset.val+input.code_tail.val.length ∧
    let at_ := base.val+(Codec.u32.put input.function_count.val).size+input.code_prefix.val.length
    Rows natives (host input padded base) at_ (input.functions.val.take input.signature_prefix.val) ts ∧
    Rows natives (host input padded base) (at_+(text ts).size+input.code_middle.val.length) (input.functions.val.drop input.signature_prefix.val) us

theorem contents_ok (l : Lengths) {par : Par} {input : Input} {output out : Buffer} {base : Std.Usize} (plain : input.compressed = false)
    (here : output.val.length = base.val) (room : base.val+5+input.code_offset.val ≤ Std.Usize.max)
    (run : contents par input output base = ok (.Ok (), out)) :
    ∃ c, Contents input base c ∧ bytes out.val = bytes output.val ++ c := by
  unfold contents at run
  unbind run with o1, h1
  unbind run with o2, h2
  rw [plain] at run
  simp only [Bool.false_eq_true, ite_false] at run
  unbind run with ⟨r, o3⟩, h3
  cases r with
  | Err e => simp [residual] at run
  | Ok u =>
  simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
  unbind run with o4, h4
  cases same run
  have one := uint_ok (by omega) h1
  have two := extended h2
  have four := extended h4
  obtain ⟨len, padded, hp, ts, us, rows1, rows2, wrote⟩ := native_ok l (by omega) h3
  have at_ : o2.val.length = base.val+(Codec.u32.put input.function_count.val).size+input.code_prefix.val.length := by
    have := congrArg ByteArray.size one
    rw [ByteArray.size_append, bytes_size, bytes_size] at this
    rw [two, List.length_append, this, here]
  rw [at_] at rows1 rows2
  have whole : bytes out.val = bytes output.val ++ (Codec.u32.put input.function_count.val ++ bytes input.code_prefix.val ++ text ts ++
      bytes input.code_middle.val ++ text us ++ bytes input.code_tail.val) := by
    rw [four, bytes_append, wrote, two, bytes_append, one]
    simp only [ByteArray.append_assoc]
  refine ⟨_, ⟨ts, us, padded, hp, rfl, ?_, rows1, rows2⟩, whole⟩
  have := congrArg ByteArray.size whole
  rw [ByteArray.size_append, bytes_size, bytes_size, four, List.length_append, len] at this
  omega

omit [Calls σ] in
theorem direct_ok {input : Input} {o} (run : direct_size input = ok o) :
    o = none ∨ ∃ size, o = some size ∧ size.val = input.code_offset.val+input.code_tail.val.length := by
  unfold direct_size at run
  split at run
  · exact .inl (same run).symm
  unbind run with k, hk
  split at run
  · exact .inl (same run).symm
  unbind run with i, hi
  unbind run with s, hs
  have i_ : i.val = input.code_offset.val := by rw [lifted hi]; exact wide _
  have sum := Std.Usize.checked_add_bv_spec i (Slice.len input.code_tail)
  rw [← lifted hs] at sum
  cases s with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual] at run; exact .inl run.symm
  | some s =>
    obtain ⟨_, sum, _⟩ := sum
    simp only [core.option.Try.branch, bind_ok] at run
    unbind run with r, hr
    rcases small hr with ⟨n, rfl, n_⟩ | rfl
    · simp [core.result.Result.ok] at run
      exact .inr ⟨n, run.symm, by rw [n_, sum, i_]; simp⟩
    · simp [core.result.Result.ok] at run
      exact .inl run.symm

/-- **The code section.** What `emit` appends is one section with its shortest size, or nothing if there are no functions. -/
theorem emit_ok (l : Lengths) {par : Par} {input : Input} {output out p p' : Buffer} (plain : input.compressed = false)
    (room : output.val.length+16+input.code_offset.val+input.code_tail.val.length < 2^32)
    (run : emit par input output p = ok (.Ok (), out, p')) :
    if input.function_count.val = 0 then out = output else
      ∃ base c, base.val < 2^32 ∧ Contents input base c ∧ bytes out.val = bytes output.val ++ (CoreLink.single 10 ++ Codec.blob.put c) := by
  have big : (2 : Nat)^32 ≤ Std.Usize.max+1 := by scalar_tac
  unfold emit at run
  unbind run with p1, hc
  have p1_ : p1.val = [] := by
    unfold alloc.vec.Vec.clear at hc
    simpa using congrArg (·.val) (same hc).symm
  split at run
  · next none_ =>
    cases same run
    rw [ite_eq_left (by rw [none_]; rfl)]
  next some_ =>
  rw [ite_eq_right (by intro z; exact some_ (UScalar.eq_of_val_eq z))]
  unbind run with o, ho
  rcases direct_ok ho with rfl | ⟨size, rfl, size_⟩
  · dsimp only at run
    unbind run with ⟨r, p2⟩, h
    cases r with
    | Err e => simp [residual] at run
    | Ok u =>
    simp only [uncurry_apply_pair, branch_ok, bind_ok] at run
    unbind run with out', hs
    cases same run
    obtain ⟨c, contents, wrote⟩ := contents_ok l plain (by rw [p1_]; rfl) (by show 0+5+_ ≤ _; omega) h
    rw [p1_, bytes_nil, ByteArray.empty_append] at wrote
    have few : p'.val.length = input.code_offset.val+input.code_tail.val.length := by
      obtain ⟨_, _, _, _, _, few, _⟩ := contents
      rw [← few, ← wrote, bytes_size]
    have deref_ : (alloc.vec.Vec.deref p').val = p'.val := Slice.from_val _ _
    have done := section_ok (by rw [deref_]; omega) (by rw [deref_]; omega) hs
    rw [deref_, wrote] at done
    exact ⟨_, c, by decide, contents, done⟩
  · dsimp only at run
    unbind run with i1, h1
    unbind run with o1, h2
    unbind run with output1, h3
    have output1_ : output1 = output := by
      cases o1 with
      | none => exact (same h3).symm
      | some more =>
        dsimp only at h3
        unbind h3 with ⟨_, w⟩, hw
        have w_ : output = w := (Prod.mk.inj (same hw)).2
        rw [← same h3, w_]
    subst output1_
    unbind run with output2, h4
    unbind run with output3, h5
    unbind run with ⟨r, output4⟩, h6
    cases same run
    have two := pushed h4
    have two_len : output2.val.length = output1.val.length+1 := by rw [two]; simp
    have three := uint_ok (by omega) h5
    have five := u32_size size.val (by omega)
    have three_len := congrArg ByteArray.size three
    rw [ByteArray.size_append, bytes_size, bytes_size] at three_len
    have base_ : (alloc.vec.Vec.len output3).val = output3.val.length := by simp
    obtain ⟨c, contents, wrote⟩ := contents_ok l plain base_.symm (by rw [base_]; omega) h6
    have few : c.size = size.val := by
      obtain ⟨_, _, _, _, _, few, _⟩ := contents
      rw [few, size_]
    refine ⟨_, c, by rw [base_]; omega, contents, ?_⟩
    rw [wrote, three, two, bytes_append]
    show _ = _ ++ (_ ++ (Codec.u32.put c.size ++ c))
    rw [few]
    simp only [ByteArray.append_assoc]
    rfl

#print axioms emit_ok

end WasmBody
