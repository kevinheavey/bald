import PatchHead
import CacheGc

/-! The rows of the tables in a patch blob, and the loops of the reader that take them apart. -/
open Aeneas Aeneas.Std Result
namespace PatchRows
open CacheImage CacheFields CacheWrites CacheEncode bald_input_cache_fingerprint
set_option linter.unusedSimpArgs false

/-- `d` has the bytes `x` at `p`. -/
def At (d : Bytes) (p : Nat) (x : Bytes) : Prop := part d p x.length = x ∧ p + x.length ≤ d.length

theorem at_append {d : Bytes} {p : Nat} {x y : Bytes} : At d p (x ++ y) ↔ At d p x ∧ At d (p + x.length) y := by
  unfold At
  rw [List.length_append,← part_join]
  constructor
  · rintro ⟨same,room⟩
    obtain ⟨a,b⟩ := List.append_inj same (part_length _ _ _ (by omega))
    exact ⟨⟨a,by omega⟩,b,by omega⟩
  · rintro ⟨⟨a,_⟩,b,room⟩
    exact ⟨by rw [a,b],by omega⟩

/-! ### The cursor -/

abbrev Cursor := bald_binary_read.Cursor

theorem add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Std.Usize.max) : ∃ m, Std.Usize.checked_add a b = some m ∧ m.val = a.val + b.val := by
  have sum := Std.Usize.checked_add_bv_spec a b
  cases e : Std.Usize.checked_add a b with
  | none => rw [e] at sum; have : Std.Usize.max < a.val + b.val := sum; omega
  | some m => rw [e] at sum; exact ⟨m,rfl,sum.2.1⟩

theorem range_ok (s : Slice Std.U8) (p n : Std.Usize) (room : p.val + n.val ≤ s.val.length) :
    ∃ m, bald_binary_read.range_end s p n = ok (some m) ∧ m.val = p.val + n.val := by
  have cap : s.val.length ≤ Std.Usize.max := s.property
  obtain ⟨m,sum,mv⟩ := add_ok p n (by omega)
  refine ⟨m,?_,mv⟩
  unfold bald_binary_read.range_end
  simp [lift,sum,core.option.Option.filter,bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
    bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,mv,room]

theorem slice_ok (s : Slice Std.U8) (p n : Std.Usize) (room : p.val + n.val ≤ s.val.length) :
    ∃ r, bald_binary_read.slice s p n = ok (some r) ∧ r.val = part s.val p.val n.val := by
  obtain ⟨m,run,mv⟩ := range_ok s p n room
  obtain ⟨r,cut,rv⟩ := Stub.middle s p m (by omega) (by omega)
  refine ⟨r,?_,by rw [rv,mv,Nat.add_sub_cancel_left]; rfl⟩
  unfold bald_binary_read.slice
  follow [↓known run,↓known (some_try m),core.slice.index.Slice.index,↓known cut]

theorem take_ok (c : Cursor) (n : Std.Usize) {x : Bytes} (len : n.val = x.length) (h : At c.bytes.val c.position.val x) :
    ∃ r e, bald_binary_read.Cursor.take c n = ok (some r,⟨c.bytes,e⟩) ∧ r.val = x ∧ e.val = c.position.val + x.length := by
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  obtain ⟨r,run,rv⟩ := slice_ok c.bytes c.position n (by rw [len]; exact h.2)
  have := h.2
  obtain ⟨e,sum,wrap,ev⟩ := Straight.plusSize c.position n (by omega)
  have wrap : lift (Std.Usize.wrapping_add c.position n) = ok e := congrArg ok wrap
  refine ⟨r,e,?_,by rw [rv,len]; exact h.1,by rw [ev,len]⟩
  unfold bald_binary_read.Cursor.take
  follow [↓known run,↓known (some_try r),↓known sum,↓known wrap]

theorem skip_ok (c : Cursor) (n : Std.Usize) (room : c.position.val + n.val ≤ c.bytes.val.length) :
    ∃ e, bald_binary_read.Cursor.skip c n = ok (some (),⟨c.bytes,e⟩) ∧ e.val = c.position.val + n.val := by
  have len := part_length c.bytes.val c.position.val n.val room
  obtain ⟨r,e,run,_,ev⟩ := take_ok c n (x := part c.bytes.val c.position.val n.val) len.symm ⟨by rw [len],by rw [len]; exact room⟩
  refine ⟨e,?_,by rw [ev,len]⟩
  unfold bald_binary_read.Cursor.skip
  follow [↓known run,core.option.Option.map,bald_binary_read.Cursor.skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Tuple,
    bald_binary_read.Cursor.skip.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Tuple.call_once]

theorem at_num {d : Bytes} {p : Nat} {x : Bytes} (h : At d p x) : num d p x.length = Stub.unsigned x := by rw [num,h.1]

theorem word32 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U32) (h : At s.val k.val (le32 v)) : bald_binary_read.read_u32_le s k = ok (some v) := by
  have room := h.2; rw [le32_length] at room
  obtain ⟨r,run,rv⟩ := slice_ok s k 4#usize (by simpa using room)
  have rv : r.val = le32 v := by rw [rv]; have := h.1; rw [le32_length] at this; exact this
  obtain ⟨a,copy,same⟩ := Stub.array (n := 4#usize) r (by rw [rv,le32_length]; rfl)
  have is : core.num.U32.from_le_bytes a = v := UScalar.eq_of_val_eq (by rw [Stub.word32,same,rv,le32_value])
  unfold bald_binary_read.read_u32_le
  follow [↓known run,↓known (some_try r),↓known copy,core.result.Result.ok,↓known (some_try a),is]

theorem word64 (s : Slice Std.U8) (k : Std.Usize) (v : Std.U64) (h : At s.val k.val (le64 v)) : bald_binary_read.read_u64_le s k = ok (some v) := by
  have room := h.2; rw [le64_length] at room
  obtain ⟨r,run,rv⟩ := slice_ok s k 8#usize (by simpa using room)
  have rv : r.val = le64 v := by rw [rv]; have := h.1; rw [le64_length] at this; exact this
  obtain ⟨a,copy,same⟩ := Stub.array (n := 8#usize) r (by rw [rv,le64_length]; rfl)
  have is : core.num.U64.from_le_bytes a = v := UScalar.eq_of_val_eq (by rw [Stub.word64,same,rv,le64_value])
  unfold bald_binary_read.read_u64_le
  follow [↓known run,↓known (some_try r),↓known copy,core.result.Result.ok,↓known (some_try a),is]

theorem read32_ok (c : Cursor) (v : Std.U32) (h : At c.bytes.val c.position.val (le32 v)) :
    ∃ e, bald_binary_read.Cursor.read_u32_le c = ok (some v,⟨c.bytes,e⟩) ∧ e.val = c.position.val + 4 := by
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  have room := h.2; rw [le32_length] at room
  obtain ⟨e,sum,wrap,ev⟩ := Straight.plusSize c.position 4#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have wrap : lift (Std.Usize.wrapping_add c.position 4#usize) = ok e := congrArg ok wrap
  refine ⟨e,?_,ev⟩
  unfold bald_binary_read.Cursor.read_u32_le
  follow [↓known (word32 _ _ v h),↓known (some_try v),↓known sum,↓known wrap]

theorem read64_ok (c : Cursor) (v : Std.U64) (h : At c.bytes.val c.position.val (le64 v)) :
    ∃ e, bald_binary_read.Cursor.read_u64_le c = ok (some v,⟨c.bytes,e⟩) ∧ e.val = c.position.val + 8 := by
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  have room := h.2; rw [le64_length] at room
  obtain ⟨e,sum,wrap,ev⟩ := Straight.plusSize c.position 8#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have wrap : lift (Std.Usize.wrapping_add c.position 8#usize) = ok e := congrArg ok wrap
  refine ⟨e,?_,ev⟩
  unfold bald_binary_read.Cursor.read_u64_le
  follow [↓known (word64 _ _ v h),↓known (some_try v),↓known sum,↓known wrap]

/-! ### Rows of one width -/

theorem mul_ok (a b : Std.Usize) (h : a.val * b.val ≤ Std.Usize.max) : ∃ m, Std.Usize.checked_mul a b = some m ∧ m.val = a.val * b.val := by
  have sum := Std.Usize.checked_mul_bv_spec a b
  cases e : Std.Usize.checked_mul a b with
  | none => rw [e] at sum; have : Std.Usize.max < a.val * b.val := sum; omega
  | some m => rw [e] at sum; exact ⟨m,rfl,sum.2.1⟩

theorem records_ok {N : Std.Usize} (wide : N ≠ 0#usize) (c : Cursor) (count : Std.Usize) {x : Bytes} (len : x.length = count.val * N.val)
    (h : At c.bytes.val c.position.val x) : ∃ i e, records N c count = ok (some i,⟨c.bytes,e⟩) ∧ i.bytes.val = x ∧ e.val = c.position.val + x.length := by
  have cap : c.bytes.val.length ≤ Std.Usize.max := c.bytes.property
  have room := h.2
  obtain ⟨t,tail,tv⟩ := Stub.tail c.bytes c.position (by omega)
  obtain ⟨m,times,mv⟩ := mul_ok count N (by omega)
  have tl : t.val.length = c.bytes.val.length - c.position.val := by rw [tv,List.length_drop]
  obtain ⟨z,range,zv⟩ := range_ok t 0#usize m (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq,Nat.zero_add] at zv
  obtain ⟨r,cut,rv⟩ := Stub.middle t 0#usize z (by simp) (by omega)
  have rv : r.val = x := by
    rw [rv,tv,zv,mv,← len]; simp only [UScalar.ofNatCore_val_eq,List.drop_zero,Nat.sub_zero]; exact h.1
  obtain ⟨e,skip,ev⟩ := skip_ok c r.len (by change c.position.val + r.val.length ≤ _; rw [rv]; exact room)
  refine ⟨⟨r⟩,e,?_,rv,by rw [ev]; change c.position.val + r.val.length = _; rw [rv]⟩
  unfold records bald_binary_read.Cursor.remaining bald_binary_read.FixedRecordTable.new bald_binary_read.array_end bald_binary_read.FixedRecordTable.iter
    bald_binary_read.FixedRecordTable.impl.bytes
  simp only [core.slice.index.Slice.index]
  rw [known tail]
  simp only [ite_eq_right wide]
  follow [core.slice.index.Slice.index,times,lift,↓known (some_try m),↓known range,↓known (some_try z),↓known cut,↓known (some_try _),↓known skip]

theorem at_get {d : Bytes} {p : Nat} {x : Bytes} (h : At d p x) {j : Nat} (lt : j < x.length) : d[p + j]? = x[j]? := by
  conv => rhs; rw [← h.1]
  rw [part,Stub.field,List.getElem?_take,ite_eq_left lt,List.getElem?_drop]

private theorem index_ok {N : Std.Usize} (a : Std.Array Std.U8 N) (k : Std.Usize) {v : Std.U8} (h : a.val[k.val]? = some v) :
    Std.Array.index_usize a k = ok v := by
  have lt : k.val < a.val.length := (List.getElem?_eq_some_iff.mp h).1
  obtain ⟨r,run,rv⟩ := Straight.result (Std.Array.index_usize_spec a k lt)
  rw [run]; congr 1
  have := List.getElem?_eq_getElem lt
  rw [h] at this
  rw [rv]; exact (Option.some.inj this).symm

theorem field32 {N : Std.Usize} (k : Std.Usize) (r : bald_binary_read.FixedRecord N) (v : Std.U32) (h : At r.bytes.val k.val (le32 v)) :
    bald_binary_read.FixedRecord.u32_le k r = ok v := by
  have cap : r.bytes.val.length ≤ Std.Usize.max := by have := r.bytes.property; have := N.hBounds; scalar_tac
  have room := h.2; rw [le32_length] at room
  obtain ⟨x0,x1,x2,x3,e⟩ : ∃ a b c d, le32 v = [a,b,c,d] := by
    have l := le32_length v
    rcases w : le32 v with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨_,_⟩⟩⟩⟩⟩ <;> rw [w] at l <;> simp only [List.length_cons,List.length_nil] at l <;> first | omega | exact ⟨a,b,c,d,rfl⟩
  have get := fun j (lt : j < 4) => at_get h (j := j) (by rw [le32_length]; exact lt)
  have g0 := get 0 (by decide); have g1 := get 1 (by decide); have g2 := get 2 (by decide); have g3 := get 3 (by decide)
  rw [e] at g0 g1 g2 g3
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.add_zero] at g0 g1 g2 g3
  obtain ⟨k1,p1,w1,v1⟩ := Straight.plusSize k 1#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨k2,p2,w2,v2⟩ := Straight.plusSize k 2#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  obtain ⟨k3,p3,w3,v3⟩ := Straight.plusSize k 3#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have w1 : lift (Std.Usize.wrapping_add k 1#usize) = ok k1 := congrArg ok w1
  have w2 : lift (Std.Usize.wrapping_add k 2#usize) = ok k2 := congrArg ok w2
  have w3 : lift (Std.Usize.wrapping_add k 3#usize) = ok k3 := congrArg ok w3
  have is : core.num.U32.from_le_bytes (Std.Array.make 4#usize [x0,x1,x2,x3]) = v := UScalar.eq_of_val_eq (by rw [Stub.word32,← le32_value v,e]; rfl)
  unfold bald_binary_read.FixedRecord.u32_le bald_binary_read.FixedRecord.array4
  follow [↓known (index_ok r.bytes k g0),↓known p1,↓known w1,↓known (index_ok r.bytes k1 (by rw [v1]; exact g1)),↓known p2,↓known w2,
    ↓known (index_ok r.bytes k2 (by rw [v2]; exact g2)),↓known p3,↓known w3,↓known (index_ok r.bytes k3 (by rw [v3]; exact g3)),is]

theorem field64 {N : Std.Usize} (k : Std.Usize) (r : bald_binary_read.FixedRecord N) (v : Std.U64) (h : At r.bytes.val k.val (le64 v)) :
    bald_binary_read.FixedRecord.u64_le k r = ok v := by
  have cap : r.bytes.val.length ≤ Std.Usize.max := by have := r.bytes.property; have := N.hBounds; scalar_tac
  have room := h.2; rw [le64_length] at room
  obtain ⟨x0,x1,x2,x3,x4,x5,x6,x7,e⟩ : ∃ a b c d e f g h, le64 v = [a,b,c,d,e,f,g,h] := by
    have l := le64_length v
    rcases w : le64 v with _ | ⟨a,_ | ⟨b,_ | ⟨c,_ | ⟨d,_ | ⟨e,_ | ⟨f,_ | ⟨g,_ | ⟨h,_ | ⟨_,_⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> rw [w] at l <;> simp only [List.length_cons,List.length_nil] at l <;>
      first | omega | exact ⟨a,b,c,d,e,f,g,h,rfl⟩
  have get := fun j (lt : j < 8) => at_get h (j := j) (by rw [le64_length]; exact lt)
  have g0 := get 0 (by decide); have g1 := get 1 (by decide); have g2 := get 2 (by decide); have g3 := get 3 (by decide)
  have g4 := get 4 (by decide); have g5 := get 5 (by decide); have g6 := get 6 (by decide); have g7 := get 7 (by decide)
  rw [e] at g0 g1 g2 g3 g4 g5 g6 g7
  simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,Nat.add_zero] at g0 g1 g2 g3 g4 g5 g6 g7
  have step : ∀ j : Std.Usize, j.val < 8 → ∃ m, k + j = ok m ∧ lift (Std.Usize.wrapping_add k j) = ok m ∧ m.val = k.val + j.val := fun j lt => by
    obtain ⟨m,p,w,mv⟩ := Straight.plusSize k j (by omega)
    exact ⟨m,p,congrArg ok w,mv⟩
  obtain ⟨k1,p1,w1,v1⟩ := step 1#usize (by decide); obtain ⟨k2,p2,w2,v2⟩ := step 2#usize (by decide); obtain ⟨k3,p3,w3,v3⟩ := step 3#usize (by decide)
  obtain ⟨k4,p4,w4,v4⟩ := step 4#usize (by decide); obtain ⟨k5,p5,w5,v5⟩ := step 5#usize (by decide); obtain ⟨k6,p6,w6,v6⟩ := step 6#usize (by decide)
  obtain ⟨k7,p7,w7,v7⟩ := step 7#usize (by decide)
  have is : core.num.U64.from_le_bytes (Std.Array.make 8#usize [x0,x1,x2,x3,x4,x5,x6,x7]) = v := UScalar.eq_of_val_eq (by rw [Stub.word64,← le64_value v,e]; rfl)
  unfold bald_binary_read.FixedRecord.u64_le bald_binary_read.FixedRecord.array8
  follow [↓known (index_ok r.bytes k g0),↓known p1,↓known w1,↓known (index_ok r.bytes k1 (by rw [v1]; exact g1)),↓known p2,↓known w2,
    ↓known (index_ok r.bytes k2 (by rw [v2]; exact g2)),↓known p3,↓known w3,↓known (index_ok r.bytes k3 (by rw [v3]; exact g3)),↓known p4,↓known w4,
    ↓known (index_ok r.bytes k4 (by rw [v4]; exact g4)),↓known p5,↓known w5,↓known (index_ok r.bytes k5 (by rw [v5]; exact g5)),↓known p6,↓known w6,
    ↓known (index_ok r.bytes k6 (by rw [v6]; exact g6)),↓known p7,↓known w7,↓known (index_ok r.bytes k7 (by rw [v7]; exact g7)),is]

abbrev Rows (N : Std.Usize) := bald_binary_read.FixedRecordIter N
abbrev rowsInst (N : Std.Usize) := bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord N

/-- The iterator gives the rows, and then none. -/
theorem row_next {N : Std.Usize} (i : Rows N) {r rest : Bytes} (len : r.length = N.val) (h : i.bytes.val = r ++ rest) :
    ∃ (a : bald_binary_read.FixedRecord N) (j : Rows N),
      bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord.next i = ok (some a,j) ∧ a.bytes.val = r ∧ j.bytes.val = rest := by
  have long : N.val ≤ i.bytes.val.length := by rw [h,List.length_append]; omega
  refine ⟨⟨Std.Array.from (i.bytes.val.take N.val) (by simp; omega)⟩,⟨i.bytes.drop N⟩,?_,?_,?_⟩
  · have cut : core.slice.Slice.split_first_chunk N i.bytes = ok (some (Std.Array.from (i.bytes.val.take N.val) (by simp; omega),i.bytes.drop N)) := by
      simp [core.slice.Slice.split_first_chunk,long]
    unfold bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord.next
    follow [↓known cut,core.option.Try.branch]
  · simp only [Std.Array.from_val,h,← len,List.take_left]
  · simp [Slice.drop,h,← len]
theorem row_none {N : Std.Usize} (wide : N.val ≠ 0) (i : Rows N) (h : i.bytes.val = []) :
    bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord.next i = ok (none,i) := by
  have short : ¬ N.val ≤ i.bytes.val.length := by rw [h]; simp only [List.length_nil]; omega
  have cut : core.slice.Slice.split_first_chunk N i.bytes = ok none := by simp [core.slice.Slice.split_first_chunk,short]
  unfold bald_binary_read.FixedRecordIter.Insts.CoreIterTraitsIteratorIteratorFixedRecord.next
  follow [↓known cut,core.option.Try.branch,core.option.FromResidual.from_residual]

/-- One more round of a loop. -/
theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x y : α} (h : body x = ok (.cont y)) : loop body x = loop body y := by
  rw [loop.eq_1,h]; simp only [bind_ok,bind_tc_ok]

/-! ### Sparse tables -/

open core.iter.traits.iterator in
abbrev Bytewise (i : core.slice.iter.Iter Std.U8) (l : Bytes) : Prop := (IteratorSliceIter Std.U8).Yields i l

/-- How a section is compared: by hash, with the output, not at all, or together with others. -/
def kind (f : Std.U8) : Std.U8 := f &&& 56#u8
def hashed (f : Std.U8) : Bool := kind f = 0#u8
def sized (f : Std.U8) : Bool := kind f = 0#u8 ∨ kind f = 8#u8
def windowed (f : Std.U8) : Bool := f &&& 4#u8 ≠ 0#u8
def Known (f : Std.U8) : Prop := kind f = 0#u8 ∨ kind f = 8#u8 ∨ kind f = 16#u8 ∨ kind f = 32#u8

/-- One value for each section, from a table with a row for some of them. -/
def spread {α : Type} (has : Std.U8 → Bool) (zero : α) : Bytes → List α → List α
  | [], _ => []
  | f :: fs, xs => if has f then xs.headD zero :: spread has zero fs xs.tail else zero :: spread has zero fs xs
theorem spread_length {α : Type} (has : Std.U8 → Bool) (zero : α) : ∀ (fs : Bytes) (xs : List α), (spread has zero fs xs).length = fs.length
  | [], _ => rfl
  | f :: fs, xs => by unfold spread; split <;> simp [spread_length has zero fs]

private theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (room : v.val.length < Std.Usize.max) :
    ∃ w, alloc.vec.Vec.push v x = ok w ∧ w.val = v.val ++ [x] := by
  obtain ⟨w,run,wv⟩ := Straight.result (alloc.vec.Vec.push_spec v x (by scalar_tac))
  exact ⟨w,run,wv⟩

private theorem size_word (f : Std.U8) (known : Known f) : has_size_word f = ok (some (sized f)) := by
  unfold has_size_word sized
  simp only [global_simps,lift,bind_ok,bind_tc_ok]
  have mask : (8#u8 ||| 16#u8 ||| 32#u8 : Std.U8) = 56#u8 := by rfl
  rw [mask]
  rcases known with h | h | h | h <;> (rw [kind] at h; simp only [kind,h]; rfl)

theorem sizes_loop {i : core.slice.iter.Iter Std.U8} {fs : Bytes} (it : Bytewise i fs) : ∀ (c : Cursor) (v : alloc.vec.Vec Std.U32) (xs : List Std.U32),
    (∀ f ∈ fs, Known f) → xs.length = fs.countP sized → At c.bytes.val c.position.val (CacheGc.words4 xs) → v.val.length + fs.length ≤ Std.Usize.max →
      ∃ w e, read_sizes_loop i c v = ok (some w,⟨c.bytes,e⟩) ∧ w.val = v.val ++ spread sized 0#u32 fs xs ∧ e.val = c.position.val + 4 * xs.length := by
  induction it with
  | nil stop =>
    intro c v xs _ len _ _
    have none : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst none
    refine ⟨v,c.position,?_,by simp [spread],by simp⟩
    rw [read_sizes_loop,loop.eq_1]
    unfold read_sizes_loop.body
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    follow [↓known stop]
  | @cons a b f fs step _ ih =>
    intro c v xs fine len stored room
    have step : core.slice.iter.IteratorSliceIter.next a = ok (some f,b) := step
    have kf := fine f List.mem_cons_self
    simp only [List.length_cons] at room
    rw [read_sizes_loop,loop.eq_1]
    unfold read_sizes_loop.body
    by_cases has : sized f = true
    · rw [List.countP_cons_of_pos has] at len
      rcases xs with _ | ⟨x,xs⟩
      · simp at len
      · rw [CacheGc.words4,List.flatMap_cons,at_append,le32_length] at stored
        obtain ⟨p,read,pv⟩ := read32_ok c x stored.1
        obtain ⟨w,push,wv⟩ := push_ok v x (by omega)
        obtain ⟨r,e,run,rv,ev⟩ := ih ⟨c.bytes,p⟩ w xs (fun g m => fine g (List.mem_cons_of_mem _ m)) (by simpa using len) (by rw [pv]; exact stored.2)
          (by rw [wv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        refine ⟨r,e,?_,by rw [rv,wv,spread,ite_eq_left has]; simp,by rw [ev]; simp only [List.length_cons,pv]; omega⟩
        follow [↓known step,↓known (size_word f kf),has,↓reduceIte,Bool.false_eq_true,↓known read,↓known (some_try x),↓known push]
        exact run
    · rw [List.countP_cons_of_neg has] at len
      obtain ⟨w,push,wv⟩ := push_ok v 0#u32 (by omega)
      obtain ⟨r,e,run,rv,ev⟩ := ih c w xs (fun g m => fine g (List.mem_cons_of_mem _ m)) len stored
        (by rw [wv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      refine ⟨r,e,?_,by rw [rv,wv,spread,ite_eq_right has]; simp,ev⟩
      have has : sized f = false := by simpa using has
      follow [↓known step,↓known (size_word f kf),has,↓reduceIte,Bool.false_eq_true,↓known push]
      exact run

abbrev Slots := alloc.vec.Vec (Option (core.num.nonzero.NonZero Std.U32 core.num.niche_types.NonZeroU32Inner))

/-- The place of each section's row, from 1. -/
def places (has : Std.U8 → Bool) : Bytes → Nat → List (Option Nat)
  | [], _ => []
  | f :: fs, n => if has f then some (n + 1) :: places has fs (n + 1) else none :: places has fs n
def Marks (v : Slots) (l : List (Option Nat)) : Prop := v.val.map (Option.map fun n => n.inner.val.val) = l

theorem hashes_loop {T : Type} (fn : core.ops.function.Fn T Std.U8 Bool) (arg : T) (has : Std.U8 → Bool) (call : ∀ f, fn.call arg f = ok (has f))
    {i : core.slice.iter.Iter Std.U8} {fs : Bytes} (it : Bytewise i fs) :
    ∀ (c : Cursor) (n : Std.U32) (m : Slots) (v : alloc.vec.Vec Std.U64) (xs : List Std.U64) (before : List (Option Nat)), xs.length = fs.countP has →
      At c.bytes.val c.position.val (CacheGc.words8 xs) → v.val.length + fs.length ≤ Std.Usize.max → m.val.length + fs.length ≤ Std.Usize.max →
      n.val + fs.length ≤ Std.U32.max → Marks m before →
      ∃ w s e, read_hashes_loop fn i c arg n m v = ok (some (w,s),⟨c.bytes,e⟩) ∧ w.val = v.val ++ spread has 0#u64 fs xs ∧ Marks s (before ++ places has fs n.val) ∧
        e.val = c.position.val + 8 * xs.length := by
  induction it with
  | nil stop =>
    intro c n m v xs before len _ _ _ _ marks
    have none : xs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
    subst none
    refine ⟨v,m,c.position,?_,by simp [spread],by simpa [places] using marks,by simp⟩
    rw [read_hashes_loop,loop.eq_1]
    unfold read_hashes_loop.body
    have stop : core.slice.iter.IteratorSliceIter.next _ = _ := stop
    follow [↓known stop]
  | @cons a b f fs step _ ih =>
    intro c n m v xs before len stored room room' small marks
    have step : core.slice.iter.IteratorSliceIter.next a = ok (some f,b) := step
    simp only [List.length_cons] at room room' small
    by_cases yes : has f = true
    · rw [List.countP_cons_of_pos yes] at len
      rcases xs with _ | ⟨x,xs⟩
      · simp at len
      · rw [CacheGc.words8,List.flatMap_cons,at_append,le64_length] at stored
        obtain ⟨p,read,pv⟩ := read64_ok c x stored.1
        obtain ⟨w,push,wv⟩ := push_ok v x (by omega)
        obtain ⟨n1,sum,wrap,nv⟩ := Straight.plus32 n 1#u32 (by simp only [UScalar.ofNatCore_val_eq]; omega)
        have wrap : lift (Std.U32.wrapping_add n 1#u32) = ok n1 := congrArg ok wrap
        simp only [UScalar.ofNatCore_val_eq] at nv
        obtain ⟨z,made,zv⟩ : ∃ z, core.num.nonzero.NonZero.new core.num.nonzero.ZeroablePrimitiveU32 n1 = ok (some z) ∧ z.inner.val.val = n.val + 1 := by
          have ne : n1.val ≠ 0 := by omega
          exact ⟨⟨⟨n1,ne⟩⟩,by simp [core.num.nonzero.NonZero.new,ne],nv⟩
        obtain ⟨m1,mark,mv⟩ := push_ok m (some z) (by omega)
        obtain ⟨r,s,e,run,rv,sv,ev⟩ := ih ⟨c.bytes,p⟩ n1 m1 w xs (before ++ [some (n.val + 1)]) (by simpa using len) (by rw [pv]; exact stored.2)
          (by rw [wv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by rw [mv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
          (by omega) (by rw [Marks,mv,List.map_append,marks]; simp [zv])
        refine ⟨r,s,e,(round ?_).trans run,by rw [rv,wv,spread,ite_eq_left yes]; simp,by rw [places,ite_eq_left yes]; rw [nv] at sv; simpa using sv,by rw [ev]; simp only [List.length_cons,pv]; omega⟩
        dsimp only; unfold read_hashes_loop.body
        follow [↓known step,↓known (call f),yes,↓reduceIte,Bool.false_eq_true,↓known read,↓known (some_try x),↓known push,↓known sum,↓known wrap,↓known made,↓known mark]
    · rw [List.countP_cons_of_neg yes] at len
      obtain ⟨w,push,wv⟩ := push_ok v 0#u64 (by omega)
      obtain ⟨m1,mark,mv⟩ := push_ok m none (by omega)
      obtain ⟨r,s,e,run,rv,sv,ev⟩ := ih c n m1 w xs (before ++ [none]) len stored
        (by rw [wv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by rw [mv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
        (by omega) (by rw [Marks,mv,List.map_append,marks]; simp)
      refine ⟨r,s,e,(round ?_).trans run,by rw [rv,wv,spread,ite_eq_right yes]; simp,by rw [places,ite_eq_right yes]; simpa using sv,ev⟩
      have yes : has f = false := by simpa using yes
      dsimp only; unfold read_hashes_loop.body
      follow [↓known step,↓known (call f),yes,↓reduceIte,Bool.false_eq_true,↓known push,↓known mark]

/-! ### Tables that become maps -/

/-- Two numbers of 32 bits. -/
def both (a b : Std.U32) : Bytes := le32 a ++ le32 b
theorem both_length (a b : Std.U32) : (both a b).length = 8 := by simp only [both,List.length_append,le32_length]
def pairs (l : List (Std.U32 × Std.U32)) : Bytes := l.flatMap fun x => both x.1 x.2

variable {σ : Type} [Foreign σ] [Calls σ]

theorem search_ok {K Q V : Type} (borrow : core.borrow.Borrow K Q) (eq : core.cmp.Eq Q) (same : ∀ a, ∃ b, borrow.borrow a = ok b)
    (decided : ∀ a b, ∃ r, eq.partialEqInst.eq a b = ok r) (k : Q) : ∀ l : List (K × V), ∃ o, std.collections.hash.map.search borrow eq k l = ok o := by
  intro l
  induction l with
  | nil => exact ⟨_,rfl⟩
  | cons x l ih =>
    obtain ⟨b,rb⟩ := same x.1
    obtain ⟨r,rr⟩ := decided k b
    obtain ⟨o,ro⟩ := ih
    unfold std.collections.hash.map.search
    simp only [rb,rr,bind_ok,bind_tc_ok]
    cases r
    · exact ⟨o,by simpa using ro⟩
    · exact ⟨_,rfl⟩

theorem slots_loop {T F : Type} (fn : core.ops.function.Fn F Std.U32 T) (id : F) (make : Std.U32 → T) (call : ∀ v, fn.call id v = ok (make v)) (c : Cursor) :
    ∀ (l : List (Std.U32 × Std.U32)) (i : Rows 8#usize) (m : std.collections.hash.map.HashMap bald_input_types.SymbolId T), i.bytes.val = pairs l →
      ∃ r, read_symbol_slots_loop (σ := σ) fn c id m i = ok (c.bytes,c.position,r) ∧ r.entries = (l.map fun x => (x.1,make x.2)).reverse ++ m.entries := by
  intro l
  induction l with
  | nil =>
    intro i m stored
    refine ⟨m,?_,by simp⟩
    rw [read_symbol_slots_loop,loop.eq_1]
    unfold read_symbol_slots_loop.body
    follow [↓known (row_none (N := 8#usize) (by decide) i stored)]
  | cons x l ih =>
    intro i m stored
    obtain ⟨r,j,step,rv,jv⟩ := row_next i (r := both x.1 x.2) (rest := pairs l) (by rw [both_length]; rfl) stored
    have whole : At r.bytes.val 0 (both x.1 x.2) := by rw [rv]; exact ⟨part_all _ _ rfl,by simp⟩
    rw [both,at_append,le32_length] at whole
    have a := field32 0#usize r x.1 whole.1
    have b := field32 4#usize r x.2 whole.2
    obtain ⟨old,find⟩ := search_ok (V := T) (core.borrow.Borrow.Blanket bald_input_types.SymbolId) bald_input_types.SymbolId.Insts.CoreCmpEq (fun a => ⟨a,rfl⟩)
      (fun a b => ⟨_,rfl⟩) x.1 m.entries
    obtain ⟨w,run,wv⟩ := ih j ⟨(x.1,make x.2) :: m.entries⟩ jv
    refine ⟨w,?_,by rw [wv]; simp⟩
    refine (round ?_).trans run
    dsimp only
    unfold read_symbol_slots_loop.body
    have named : bald_input_types.SymbolId.from_u32 x.1 = ok x.1 := rfl
    have insert : std.collections.hash.map.HashMap.insert bald_input_types.SymbolId.Insts.CoreCmpEq (bald_input_types.SymbolId.Insts.CoreHashHash (σ := σ))
        (rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) m x.1 (make x.2) = ok (old,⟨(x.1,make x.2) :: m.entries⟩) := by
      unfold std.collections.hash.map.HashMap.insert; rw [known find]
    follow [↓known step,↓known a,↓known b,↓known named,↓known (call x.2),↓known insert]

/-- A row of two numbers of 32 bits and one of 64. -/
abbrev Triple := Std.U32 × Std.U32 × Std.U64
def triple (x : Triple) : Bytes := both x.1 x.2.1 ++ le64 x.2.2
theorem triple_length (x : Triple) : (triple x).length = 16 := by simp only [triple,List.length_append,both_length,le64_length]
def triples (l : List Triple) : Bytes := l.flatMap triple

theorem triple_fields (r : bald_binary_read.FixedRecord 16#usize) (x : Triple) (rv : r.bytes.val = triple x) :
    bald_binary_read.FixedRecord.u32_le 0#usize r = ok x.1 ∧ bald_binary_read.FixedRecord.u32_le 4#usize r = ok x.2.1 ∧ bald_binary_read.FixedRecord.u64_le 8#usize r = ok x.2.2 := by
  have whole : At r.bytes.val 0 (triple x) := by rw [rv]; exact ⟨part_all _ _ rfl,by simp⟩
  rw [triple,at_append,both_length,both,at_append,le32_length] at whole
  exact ⟨field32 0#usize r _ whole.1.1,field32 4#usize r _ whole.1.2,field64 8#usize r _ whole.2⟩

theorem jobs_loop (c : Cursor) (sections : Std.Usize) : ∀ (l : List Triple) (i : Rows 16#usize)
    (m : std.collections.hash.map.HashMap bald_input_types.SectionId (Std.U64 × Std.U64)), i.bytes.val = triples l → (∀ x ∈ l, x.1.val < sections.val) →
      ∃ r, read_jobs_loop (σ := σ) c sections m i = ok (some r,c.bytes,c.position) ∧
        r.entries = (l.map fun x => (x.1,x.2.2,core.convert.num.FromU64U32.from x.2.1)).reverse ++ m.entries := by
  intro l
  induction l with
  | nil =>
    intro i m stored _
    refine ⟨m,?_,by simp⟩
    rw [read_jobs_loop,loop.eq_1]
    unfold read_jobs_loop.body
    follow [↓known (row_none (N := 16#usize) (by decide) i stored)]
  | cons x l ih =>
    intro i m stored inside
    obtain ⟨r,j,step,rv,jv⟩ := row_next i (r := triple x) (rest := triples l) (by rw [triple_length]; rfl) stored
    obtain ⟨a,b,d⟩ := triple_fields r x rv
    have within : ¬ (UScalar.cast .Usize x.1 : Std.Usize) ≥ sections := by
      have := inside x List.mem_cons_self
      have w : (UScalar.cast .Usize x.1 : Std.Usize).val = x.1.val := count_val x.1
      scalar_tac
    obtain ⟨old,find⟩ := search_ok (V := Std.U64 × Std.U64) (core.borrow.Borrow.Blanket bald_input_types.SectionId) bald_input_types.SectionId.Insts.CoreCmpEq
      (fun a => ⟨a,rfl⟩) (fun a b => ⟨_,rfl⟩) x.1 m.entries
    obtain ⟨w,run,wv⟩ := ih j ⟨(x.1,x.2.2,core.convert.num.FromU64U32.from x.2.1) :: m.entries⟩ jv (fun y mem => inside y (List.mem_cons_of_mem _ mem))
    refine ⟨w,?_,by rw [wv]; simp⟩
    refine (round ?_).trans run
    dsimp only
    unfold read_jobs_loop.body
    have named : bald_input_types.SectionId.from_u32 x.1 = ok x.1 := rfl
    have index : bald_input_types.SectionId.index x.1 = ok (UScalar.cast .Usize x.1) := rfl
    have insert : std.collections.hash.map.HashMap.insert bald_input_types.SectionId.Insts.CoreCmpEq (bald_input_types.SectionId.Insts.CoreHashHash (σ := σ))
        (rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (σ := σ)) m x.1 (x.2.2,core.convert.num.FromU64U32.from x.2.1) =
          ok (old,⟨(x.1,x.2.2,core.convert.num.FromU64U32.from x.2.1) :: m.entries⟩) := by
      unfold std.collections.hash.map.HashMap.insert; rw [known find]
    follow [↓known step,↓known a,↓known named,↓known index,within,↓reduceIte,↓known d,↓known b,↓known insert]

open core.iter.traits.iterator in
theorem rows_yield {N : Std.Usize} (wide : N.val ≠ 0) {α : Type} (bytes : α → Bytes) (row : ∀ a, (bytes a).length = N.val) :
    ∀ (l : List α) (i : Rows N), i.bytes.val = l.flatMap bytes → ∃ rs, (rowsInst N).Yields i rs ∧ rs.map (·.bytes.val) = l.map bytes := by
  intro l
  induction l with
  | nil => exact fun i h => ⟨[],.nil (row_none wide i h),rfl⟩
  | cons x l ih =>
    intro i h
    obtain ⟨r,j,step,rv,jv⟩ := row_next i (r := bytes x) (rest := l.flatMap bytes) (row x) h
    obtain ⟨rs,rest,same⟩ := ih j jv
    exact ⟨r :: rs,.cons step rest,by rw [List.map_cons,List.map_cons,same,rv]⟩

/-! ### Snapshots -/

abbrev Word := Std.Array Std.U8 4#usize
abbrev value (a : Word) : Std.U32 := core.num.U32.from_le_bytes a

open core.iter.traits.iterator in
theorem snapshots_loop (blob : Slice Std.U8) {i : core.slice.iter.Iter Word} {l : List Word} (it : (IteratorSliceIter Word).Yields i l) :
    ∀ (j : core.slice.iter.Iter Word) (k : List Word) (v : alloc.vec.Vec (Std.U32 × Std.U32)), (IteratorSliceIter Word).Yields j k → k.length = l.length →
      (∀ x ∈ l.zip k, (value x.1).val + (value x.2).val ≤ blob.val.length) → v.val.length + l.length ≤ Std.Usize.max →
      ∃ w, read_snapshots_loop ⟨i,j⟩ blob v = ok (some w) ∧ w.val = v.val ++ (l.zip k).map fun x => (value x.1,value x.2) := by
  induction it with
  | nil stop =>
    intro j k v _ _ _ _
    refine ⟨v,?_,by simp⟩
    rw [read_snapshots_loop,loop.eq_1]
    unfold read_snapshots_loop.body core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    follow [↓known stop]
  | @cons a b x l step _ ih =>
    intro j k v other len inside room
    cases other with
    | nil _ => simp at len
    | @cons _ b' y k step' rest =>
      simp only [List.length_cons] at room len
      rw [List.zip_cons_cons] at inside
      obtain ⟨m,range,_⟩ := range_ok blob (UScalar.cast .Usize (value x)) (UScalar.cast .Usize (value y)) (by rw [count_val,count_val]; exact inside (x,y) List.mem_cons_self)
      obtain ⟨w,push,wv⟩ := push_ok v (value x,value y) (by omega)
      obtain ⟨r,run,rv⟩ := ih b' k w rest (by omega) (fun y mem => inside y (List.mem_cons_of_mem _ mem))
        (by rw [wv]; simp only [List.length_append,List.length_cons,List.length_nil]; omega)
      refine ⟨r,?_,by rw [rv,wv]; simp⟩
      refine (round ?_).trans run
      dsimp only
      unfold read_snapshots_loop.body core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      follow [↓known step,↓known step',↓known range,↓known (some_try m),↓known push]

#print axioms slots_loop
