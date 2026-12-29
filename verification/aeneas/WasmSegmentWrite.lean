import WasmSegments
import WasmRun
import WasmBytes

/-! The data section, as `emit_data` writes it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_segments WasmRun LinkBytes
open CoreLink (Codec putAll)
open core.iter.traits.iterator
namespace WasmData
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

variable {σ : Type} [Foreign σ] [Calls σ]

theorem puts_ok {out w : Buffer} {s : ByteArray} {r : Result Buffer} (h : Puts out s r) (room : out.val.length+s.size ≤ Std.Usize.max)
    (run : r = ok w) : bytes w.val = bytes out.val ++ s := by
  obtain ⟨w', run', wrote⟩ := h room
  cases same (run'.symm.trans run)
  exact wrote

theorem signed_size {n : Int} {k : Nat} (small : -(64*128^k : Nat) ≤ n ∧ n < (64*128^k : Nat)) : (CoreLink.putSigned n).size ≤ k+1 := by
  induction k generalizing n with
  | zero =>
    rw [CoreLink.putSigned, ite_eq_left (by simpa using small)]
    exact Nat.le_refl _
  | succ k ih =>
    rw [CoreLink.putSigned]
    split
    · exact Nat.le_add_left 1 _
    · have := @ih (n/128) (by rw [Nat.pow_succ] at small; push_cast at small ⊢; omega)
      rw [ByteArray.size_append]
      show 1+_ ≤ _
      omega

/-- A segment of a data section: its address, or none if it is passive. -/
abbrev Piece := Option Std.U64 × Slice Std.U8

/-- The instruction for an address. Its operand is signed. -/
def constant (wide : Bool) (a : Nat) : WasmLink.Tables.Constant := if wide then .i64 (Int.bmod a (2^64)) else .i32 (Int.bmod a (2^32))

/-- The start of a segment. `n` is the size of its bytes. -/
def head (wide : Bool) (address : Option Std.U64) (n : Nat) : ByteArray :=
  (match address with
    | none => Codec.u32.put 1
    | some a => Codec.u32.put 0 ++ WasmLink.Tables.expression [constant wide a.val]) ++
    Codec.u32.put n

def piece (wide : Bool) (p : Piece) : ByteArray := head wide p.1 p.2.val.length ++ bytes p.2.val

/-- Its address has room in an address. -/
def Fits (wide : Bool) (p : Piece) : Prop := p.2.val.length < 2^32 ∧ (wide = false → ∀ a, p.1 = some a → a.val < 2^32)

theorem u32_size {n : Nat} (h : n < 2^32) : (Codec.u32.put n).size ≤ 5 := by
  obtain ⟨field, k, _, few, is⟩ := WasmBytes.uint_bytes_put ⟨BitVec.ofNat 32 n⟩
  have : (⟨BitVec.ofNat 32 n⟩ : Std.U32).val = n := by
    show (BitVec.ofNat 32 n).toNat = n
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  rw [this] at is
  rw [← is, bytes_size, List.length_take]; omega

theorem expression_size (wide : Bool) (a : Nat) : (WasmLink.Tables.expression [constant wide a]).size ≤ 12 := by
  have narrow : ∀ v : Int, WasmLink.Tables.expression [.i32 v] = CoreLink.single 65 ++ CoreLink.putSigned v ++ CoreLink.single 11 := fun v => by
    simp [WasmLink.Tables.expression, WasmLink.Tables.constants, WasmLink.Tables.constant, Codec.signed, Codec.choice, WasmLink.Tables.constantArm,
      WasmLink.Tables.Constant.tag, Codec.byte]; rfl
  have wide_ : ∀ v : Int, WasmLink.Tables.expression [.i64 v] = CoreLink.single 66 ++ CoreLink.putSigned v ++ CoreLink.single 11 := fun v => by
    simp [WasmLink.Tables.expression, WasmLink.Tables.constants, WasmLink.Tables.constant, Codec.signed, Codec.choice, WasmLink.Tables.constantArm,
      WasmLink.Tables.Constant.tag, Codec.byte]; rfl
  have bound : ∀ v : Int, -(2^63) ≤ v → v < 2^63 → (CoreLink.putSigned v).size ≤ 10 := fun v lo hi =>
    signed_size (k := 9) (by constructor <;> norm_num at * <;> omega)
  have low := @Int.le_bmod a (2^64) (by decide)
  have high := @Int.bmod_lt a (2^64) (by decide)
  have low' := @Int.le_bmod a (2^32) (by decide)
  have high' := @Int.bmod_lt a (2^32) (by decide)
  have one := bound (Int.bmod a (2^64)) (by omega) (by omega)
  have two := bound (Int.bmod a (2^32)) (by omega) (by omega)
  cases wide <;> simp only [constant, Bool.false_eq_true, ite_true, ite_false, narrow, wide_, ByteArray.size_append, CoreLink.size_single] <;> omega

theorem head_size (wide : Bool) (address : Option Std.U64) {n : Nat} (small : n < 2^32) : (head wide address n).size ≤ 24 := by
  have := u32_size small
  have one := u32_size (n := 1) (by decide)
  have zero := u32_size (n := 0) (by decide)
  cases address with
  | none => simp only [head, ByteArray.size_append]; omega
  | some a =>
    have := expression_size wide a.val
    simp only [head, ByteArray.size_append]; omega

theorem uint_same : @bald_wasm_segments.bald_wasm_binary.binary.uint = @_root_.bald_wasm_binary.binary.uint := rfl

theorem uint_ok {out w : Buffer} {n : Std.U32} (room : out.val.length+5 ≤ Std.Usize.max)
    (run : bald_wasm_segments.bald_wasm_binary.binary.uint out n = ok w) : bytes w.val = bytes out.val ++ Codec.u32.put n.val := by
  rw [uint_same] at run
  have := u32_size (n := n.val) (by scalar_tac)
  exact puts_ok (WasmBytes.uint_put out n) (by omega) run

theorem checked_ok {a : Std.U64} {wide : Bool} {r}
    (run : bald_wasm_segments.bald_wasm_binary.binary.Pointer.checked a wide = ok r) :
    (∃ p, r = .Ok p ∧ (∀ out w, bald_wasm_segments.bald_wasm_binary.binary.Pointer.expression p out = ok w → out.val.length+12 ≤ Std.Usize.max →
      bytes w.val = bytes out.val ++ WasmLink.Tables.expression [constant wide a.val]) ∧ (wide = false → a.val < 2^32)) ∨ ∃ e, r = .Err e := by
  have writes : ∀ (p : _root_.bald_wasm_binary.binary.Pointer), WasmBytes.address p = constant wide a.val → ∀ out w,
      _root_.bald_wasm_binary.binary.Pointer.expression p out = ok w → out.val.length+12 ≤ Std.Usize.max →
      bytes w.val = bytes out.val ++ WasmLink.Tables.expression [constant wide a.val] := by
    intro p is out w run room
    have := expression_size wide a.val
    rw [← is] at this ⊢
    exact puts_ok (WasmBytes.expression_put out p) (by omega) run
  unfold bald_wasm_segments.bald_wasm_binary.binary.Pointer.checked at run
  cases wide with
  | true =>
    cases same run
    exact .inl ⟨_, rfl, writes (.Wide a) (by simp [WasmBytes.address, constant, UScalar.hcast_val_eq]), nofun⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at run
    unbind run with r', hr
    obtain ⟨r'', run', fits, big⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec a)
    cases same (run'.symm.trans hr)
    by_cases le : a.val ≤ Std.U32.max
    · obtain ⟨n, rfl, value⟩ := fits le
      rw [branch_ok, bind_ok] at run
      cases same run
      exact .inl ⟨_, rfl, writes (.Narrow n) (by simp [WasmBytes.address, constant, UScalar.hcast_val_eq, value]), fun _ => by scalar_tac⟩
    · rw [big (by omega), branch_err, bind_ok] at run
      exact .inr (residual_err run)

theorem header_ok {h h' : Buffer} {a : Option Std.U64} {n : Std.Usize} {wide : Bool}
    (run : segments.segment_header h a n wide = ok (.Ok (), h')) :
    bytes h'.val = head wide a n.val ∧ n.val < 2^32 ∧ (wide = false → ∀ x, a = some x → x.val < 2^32) := by
  have big : (2 : Nat)^32 ≤ Std.Usize.max+1 := by scalar_tac
  unfold segments.segment_header at run
  unbind run with h1, c1
  have h1_ : h1.val = [] := by
    unfold alloc.vec.Vec.clear at c1
    simpa using congrArg (·.val) (same c1).symm
  unbind run with i, hi
  unbind run with h2, c2
  have h2_ := uint_ok (by rw [h1_]; simp; omega) c2
  rw [h1_, bytes_nil, ByteArray.empty_append] at h2_
  have few := congrArg ByteArray.size h2_
  rw [bytes_size] at few
  cases a with
  | none =>
    cases lifted hi
    dsimp only at run
    unbind run with r, hr
    rcases small hr with ⟨x, rfl, hx⟩ | rfl
    · rw [branch_ok, bind_ok] at run
      dsimp only at run
      unbind run with h3, c3
      cases same run
      have h3_ := uint_ok (by have := u32_size (n := 1) (by decide); rw [few]; change (Codec.u32.put 1).size+5 ≤ _; omega) c3
      refine ⟨?_, by scalar_tac, nofun⟩
      rw [h3_, h2_, hx]; rfl
    · rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r1, hr1
      obtain ⟨f, rfl⟩ := residual_err hr1
      cases same run
  | some a =>
    cases lifted hi
    dsimp only at run
    unbind run with r, hr
    rcases checked_ok hr with ⟨p, rfl, writes, fits⟩ | ⟨e, rfl⟩
    rotate_left
    · rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r1, hr1
      obtain ⟨f, rfl⟩ := residual_err hr1
      cases same run
    rw [branch_ok, bind_ok] at run
    dsimp only at run
    unbind run with h3, c3
    have two := u32_size (n := 0) (by decide)
    have few : h2.val.length = (Codec.u32.put 0).size := few
    have h3_ := writes _ _ c3 (by omega)
    have more := congrArg ByteArray.size h3_
    have := expression_size wide a.val
    rw [ByteArray.size_append, bytes_size, bytes_size] at more
    unbind run with r, hr
    rcases small hr with ⟨x, rfl, hx⟩ | rfl
    · rw [branch_ok, bind_ok] at run
      dsimp only at run
      unbind run with h4, c4
      cases same run
      refine ⟨?_, by scalar_tac, fun w x e => by cases e; exact fits w⟩
      rw [uint_ok (by omega) c4, h3_, h2_, hx]; rfl
    · rw [branch_err, bind_ok] at run
      dsimp only at run
      unbind run with r1, hr1
      obtain ⟨f, rfl⟩ := residual_err hr1
      cases same run

theorem piece_size (wide : Bool) (p : Piece) : (piece wide p).size = (head wide p.1 p.2.val.length).size+p.2.val.length := by
  rw [piece, ByteArray.size_append, bytes_size]

theorem cleared {v w : Buffer} (h : alloc.vec.Vec.clear v = ok w) : w.val = [] := by
  unfold alloc.vec.Vec.clear at h
  simpa using congrArg (·.val) (same h).symm

theorem wide_val (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (by scalar_tac)

variable {I : Type} {it : Iterator I Piece}

/-- The sizes add up, and no segment is too long. -/
theorem size_loop {wide : Bool} {ps : List Piece} {i : I} (all : it.Yields i ps) {h : Buffer} {count : Std.U32} {size : Std.Usize} {r}
    (run : segments.data_header_loop it i wide h count size = ok (.Ok r)) :
    (∀ p ∈ ps, Fits wide p) ∧ count.val+ps.length < 2^32 ∧
    if count.val+ps.length = 0 then r = none else
      ∃ (h' : Buffer) (n : Std.Usize), r = some (h', n) ∧ n.val < 2^32 ∧
        n.val = size.val+(putAll (piece wide) ps).size+(Codec.u32.put (count.val+ps.length)).size ∧
        bytes h'.val = CoreLink.single 11 ++ (Codec.u32.put n.val ++ Codec.u32.put (count.val+ps.length)) := by
  have big : (2 : Nat)^32 ≤ Std.Usize.max+1 := by scalar_tac
  induction ps generalizing i h count size with
  | nil =>
    cases all with | nil stop =>
    unfold segments.data_header_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.data_header_loop.body at hx
    rw [stop, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    refine ⟨nofun, by scalar_tac, ?_⟩
    split at hx
    next zero =>
      cases same hx
      cases same run
      simp [zero]
    next some_ =>
    have some_ : ¬count.val = 0 := fun z => some_ (UScalar.eq_of_val_eq z)
    unbind hx with h1, c1
    have h1_ := cleared c1
    unbind hx with h2, c2
    have h2_ := uint_ok (by rw [h1_]; simp; omega) c2
    rw [h1_, bytes_nil, ByteArray.empty_append] at h2_
    unbind hx with o1, ho1
    have sum := Std.Usize.checked_add_bv_spec size h2.len
    rw [← lifted ho1] at sum
    unbind hx with r1, hr1
    cases o1 with
    | none =>
      cases same hr1
      fails hx
      cases same hx
      cases same run
    | some all_ =>
    cases same hr1
    passes hx
    unbind hx with r1, hr1
    unbind hx with r2, hr2
    rcases small hr1 with ⟨n, rfl, hn⟩ | rfl
    rotate_left
    · cases same hr2
      fails hx
      cases same hx
      cases same run
    cases same hr2
    passes hx
    unbind hx with h3, c3
    have h3_ := cleared c3
    unbind hx with h4, c4
    have h4_ := pushed c4
    rw [h3_, List.nil_append] at h4_
    unbind hx with h5, c5
    have h5_ := uint_ok (by rw [h4_]; simp; omega) c5
    unbind hx with h6, c6
    have five := congrArg ByteArray.size h5_
    rw [ByteArray.size_append, bytes_size, bytes_size, h4_] at five
    have := u32_size (n := n.val) (by scalar_tac)
    have h6_ := uint_ok (by rw [five]; simp; omega) c6
    unbind hx with i1, hi1
    cases same hx
    cases same run
    have i1_ : i1.val = n.val := by rw [lifted hi1]; exact wide_val _
    have two := congrArg ByteArray.size h2_
    rw [bytes_size] at two
    rw [ite_eq_right (by simpa using some_)]
    refine ⟨h6, i1, rfl, by scalar_tac, ?_, ?_⟩
    · rw [i1_, hn, sum.2.1, show h2.len.val = _ from two]
      simp [putAll]
    · rw [h6_, h5_, h4_, i1_, ByteArray.append_assoc]
      rfl
  | cons p ps ih =>
    cases all with | cons next_ rest =>
    unfold segments.data_header_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.data_header_loop.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    obtain ⟨address, body⟩ := p
    unbind hx with o1, ho1
    have more := Std.U32.checked_add_bv_spec count 1#u32
    rw [← lifted ho1] at more
    unbind hx with r1, hr1
    cases o1 with
    | none =>
      cases same hr1
      fails hx
      cases same hx
      cases same run
    | some count' =>
    cases same hr1
    passes hx
    unbind hx with y, one
    obtain ⟨r1, h1⟩ := y
    simp only [uncurry_apply_pair] at hx
    cases r1 with
    | Err e =>
      fails hx
      cases same hx
      cases same run
    | Ok u =>
    passes hx
    obtain ⟨h1_, small_, low⟩ := header_ok one
    unbind hx with o2, ho2
    unbind hx with o3, ho3
    unbind hx with r2, hr2
    have sum : ∀ z, o3 = some z → z.val = size.val+h1.val.length+body.val.length := by
      intro z e
      have a := Std.Usize.checked_add_bv_spec size h1.len
      rw [← lifted ho2] at a
      cases o2 with
      | none => cases same ho3; cases e
      | some y =>
        have b := Std.Usize.checked_add_bv_spec y body.len
        rw [← same (show ok (Std.Usize.checked_add y body.len) = ok o3 from ho3)] at e
        rw [e] at b
        rw [b.2.1, a.2.1]; rfl
    cases o3 with
    | none =>
      cases same hr2
      fails hx
      cases same hx
      cases same run
    | some size' =>
    cases same hr2
    passes hx
    cases same hx
    obtain ⟨fits, few, out⟩ := ih rest run
    have count_ : count'.val = count.val+1 := more.2.1
    have both : count'.val+ps.length = count.val+(ps.length+1) := by omega
    rw [both] at few out
    refine ⟨List.forall_mem_cons.mpr ⟨⟨small_, fun w a e => low w a e⟩, fits⟩, few, ?_⟩
    rw [List.length_cons]
    split at out
    · omega
    · obtain ⟨h', n, rfl, lt, n_, is⟩ := out
      have h1_len := congrArg ByteArray.size h1_
      rw [bytes_size] at h1_len
      change _ = (head wide address body.val.length).size at h1_len
      rw [ite_eq_right (by omega)]
      refine ⟨h', n, rfl, lt, ?_, is⟩
      rw [n_, sum _ rfl, h1_len, CoreLink.putAll_cons, ByteArray.size_append, piece_size]
      change _ = _+((head wide address body.val.length).size+body.val.length+_)+_
      omega

abbrev vec : core.io.write.Write Buffer := alloc.vec.VecU8.Insts.CoreIoWriteWrite alloc.alloc.Global

theorem write_all_ok {v w : Buffer} {s : Slice Std.U8} {r} (h : vec.write_all v s = ok (r, w)) : r = .Ok () ∧ w.val = v.val ++ s.val := by
  change (do let w ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s; ok (_, w)) = _ at h
  unbind h with u, hu
  cases same h
  exact ⟨rfl, extended hu⟩

theorem write_loop {wide : Bool} {ps : List Piece} {i : I} (all : it.Yields i ps) {out out' h : Buffer} {o}
    (run : segments.write_data_parts_loop vec it i out wide h = ok (out', o)) :
    (o = none → bytes out'.val = bytes out.val ++ putAll (piece wide) ps) ∧ ∀ r, o = some r → ∃ e, r = .Err e := by
  induction ps generalizing i h out with
  | nil =>
    cases all with | nil stop =>
    unfold segments.write_data_parts_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.write_data_parts_loop.body at hx
    rw [stop, bind_ok] at hx
    cases same hx
    cases same run
    exact ⟨fun _ => by simp [putAll], nofun⟩
  | cons p ps ih =>
    cases all with | cons next_ rest =>
    unfold segments.write_data_parts_loop at run
    rw [unroll] at run
    unbind run with x, hx
    dsimp only at hx
    unfold segments.write_data_parts_loop.body at hx
    rw [next_, bind_ok] at hx
    simp only [uncurry_apply_pair] at hx
    obtain ⟨address, body⟩ := p
    unbind hx with y, one
    obtain ⟨r1, h1⟩ := y
    simp only [uncurry_apply_pair] at hx
    cases r1 with
    | Err e =>
      fails hx
      cases same hx
      cases same run
      exact ⟨nofun, fun r e => by cases e; exact ⟨_, rfl⟩⟩
    | Ok u =>
    passes hx
    unbind hx with y, two
    obtain ⟨r2, out1⟩ := y
    simp only [uncurry_apply_pair] at hx
    obtain ⟨rfl, out1_⟩ := write_all_ok two
    passes hx
    unbind hx with y, three
    obtain ⟨r3, out2⟩ := y
    simp only [uncurry_apply_pair] at hx
    obtain ⟨rfl, out2_⟩ := write_all_ok three
    passes hx
    cases same hx
    obtain ⟨good, bad⟩ := ih rest run
    refine ⟨fun e => ?_, bad⟩
    rw [good e, out2_, out1_, CoreLink.putAll_cons, bytes_append, bytes_append, show (alloc.vec.Vec.deref h1).val = h1.val from Slice.from_val _ _,
      (header_ok one).1]
    simp only [piece, ByteArray.append_assoc]
    rfl

/-- **The data section** with these segments, in their order. There is none without segments. -/
theorem emit_ok {clone : core.clone.Clone I} {i : I} {ps : List Piece} (all : it.Yields i ps) (copy : clone.clone i = ok i) {output out : Buffer}
    {wide : Bool} (run : segments.emit_data it clone output i wide = ok (.Ok (), out)) :
    (∀ p ∈ ps, Fits wide p) ∧ ps.length < 2^32 ∧
    if ps = [] then out = output else
      bytes out.val = bytes output.val ++ (CoreLink.single 11 ++ Codec.blob.put (Codec.u32.put ps.length ++ putAll (piece wide) ps)) := by
  unfold segments.emit_data at run
  rw [copy, bind_ok] at run
  unbind run with r, hr
  cases r with
  | Err e =>
    fails run
    cases same run
  | Ok r =>
  passes run
  obtain ⟨fits, few, out_⟩ := size_loop all hr
  change 0+_ < _ at few
  rw [Nat.zero_add] at few
  refine ⟨fits, few, ?_⟩
  change if 0+_ = 0 then _ else _ at out_
  split at out_
  next zero =>
    subst out_
    cases same run
    rw [ite_eq_left (List.eq_nil_of_length_eq_zero (by omega))]
  next some_ =>
  obtain ⟨h', n, rfl, lt, n_, is⟩ := out_
  rw [ite_eq_right (by rintro rfl; exact some_ rfl)]
  simp only [uncurry_apply_pair] at run
  unbind run with i1, h1
  unbind run with output1, h2
  cases same h2
  unfold segments.write_data_parts at run
  unbind run with y, one
  obtain ⟨r1, out1⟩ := y
  simp only [uncurry_apply_pair] at run
  obtain ⟨rfl, out1_⟩ := write_all_ok one
  passes run
  unbind run with y, two
  obtain ⟨out2, o⟩ := y
  simp only [uncurry_apply_pair] at run
  obtain ⟨good, bad⟩ := write_loop all two
  cases o with
  | some r =>
    cases same run
    obtain ⟨e, eq⟩ := bad _ rfl
    cases eq
  | none =>
  cases same run
  rw [good rfl, out1_, bytes_append, show (alloc.vec.Vec.deref h').val = h'.val from Slice.from_val _ _, is]
  change _ = _+_+(Codec.u32.put (0+_)).size at n_
  rw [Nat.zero_add] at n_
  have zero : (0#u32 : Std.U32).val+ps.length = ps.length := Nat.zero_add _
  have size : (Codec.u32.put ps.length ++ putAll (piece wide) ps).size = n.val := by
    rw [n_, ByteArray.size_append]; change _ = 0+_+_; omega
  change _ = _ ++ (_ ++ (Codec.u32.put (ByteArray.size _) ++ _))
  rw [size, zero]
  simp only [ByteArray.append_assoc]

#print axioms emit_ok

end WasmData
