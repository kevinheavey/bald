import LebPut
import WasmBytes
import WasmCompress

/-! Bald drops the padding of relocated numbers after it has filled them in. The
proof starts from the numbers in the order of their fields. -/
open Aeneas Aeneas.Std Result ControlFlow bald_wasm_compress LinkBytes
namespace WasmShorten
set_option linter.unusedSimpArgs false

abbrev Edit := Std.Usize × Std.Usize × compress.Encoding

/-- What takes the place of a field. -/
def code : compress.Encoding → ByteArray
  | .Number (.Unsigned v) => CoreLink.putUnsigned v.val
  | .Number (.Signed v) => CoreLink.putSigned v.val
  | .Bytes v => bytes v.val

/-- The fields lie in order in `size` bytes, and do not meet. -/
def Ordered (size : Nat) : Nat → List Edit → Prop
  | _, [] => True
  | p, (s,e,_) :: rest => (p ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ size) ∧ Ordered size e.val rest

/-- `out`, then `b` from `p` with each field replaced. -/
def replaced (b : ByteArray) : Nat → List Edit → ByteArray → ByteArray
  | p, [], out => out ++ b.extract p b.size
  | p, (s,e,x) :: rest, out => replaced b e.val rest (out ++ b.extract p s.val ++ code x)

theorem extract (l : List Std.U8) (i j : Nat) : bytes (l.slice i j) = (bytes l).extract i j := by
  apply ByteArray.ext
  simp [bytes,List.slice,ByteArray.data_extract]

private theorem next {T} (it : alloc.vec.into_iter.IntoIter T) (x : T) (l : List T) (h : it.val = x :: l) :
    ∃ it', alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x,it') ∧ it'.val = l := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · next e => rw [h] at e; cases e
  · next e =>
      rw [h] at e
      cases e
      exact ⟨_,rfl,by simp⟩

private theorem over {T} (it : alloc.vec.into_iter.IntoIter T) (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · next e => rw [h] at e; cases e

private theorem top : UScalar.max .U32 = 4294967295 := by simp [UScalar.max,U32.max,U32.numBits]

private theorem small (v : Std.U64) (h : v.val < 2^32) :
    ∃ w : Std.U32, core.convert.num.TryFromU32U64.try_from v = ok (.Ok w) ∧ w.val = v.val := by
  refine ⟨UScalar.cast .U32 v,?_,?_⟩
  · have fits : v.val ≤ UScalar.max .U32 := by rw [top]; omega
    simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,fits,ite_true]
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt h

private theorem large (v : Std.U64) (h : ¬ v.val < 2^32) :
    core.convert.num.TryFromU32U64.try_from v = ok (.Err ()) := by
  have past : ¬ v.val ≤ UScalar.max .U32 := by rw [top]; omega
  simp only [core.convert.num.TryFromU32U64.try_from,core.num.tryFromUScalar,past,ite_false]

private theorem unsigned_put (out : Buffer) (w : Std.U32) :
    Puts out (CoreLink.putUnsigned w.val) (do
      let (bytes1, len) ← bald_wasm_binary.binary.uint_bytes w
      let s1 ← core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes1 { «end» := len }
      alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1) := by
  obtain ⟨a,n,run,few,same⟩ := WasmBytes.uint_bytes_put w
  have same : bytes (a.val.take n.val) = CoreLink.putUnsigned w.val := same
  have size : a.val.length = 5 := a.property
  have run' : bald_wasm_binary.binary.uint_bytes w = ok (a,n) := run
  obtain ⟨t,cut,whole⟩ : ∃ t : Slice Std.U8, core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) a { «end» := n } = ok t ∧ t.val = a.val.take n.val := by
    have := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := n } a.to_slice
      (by simp [Array.to_slice]; omega))
    obtain ⟨t,cut,part⟩ := this
    refine ⟨t,cut,?_⟩
    rw [part.1]
    simp [List.slice,Array.to_slice]
  rw [← same,← whole]
  refine (Puts.extend out t).as ?_
  simp only [run',bind_ok]
  refine (Straight.pass cut _).trans ?_
  rfl

/-- The bytes that the loop appends for one field. -/
private def write (out : Buffer) (x : compress.Encoding) : Result Buffer :=
  match x with
  | .Number n => match n with
    | .Unsigned value => do
      let r ← core.convert.num.TryFromU32U64.try_from value
      match r with
      | .Ok value1 =>
        let (bytes1, len) ← bald_wasm_compress.bald_wasm_binary.binary.uint_bytes value1
        let s1 ← core.array.Array.index (core.ops.index.IndexSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) bytes1 { «end» := len }
        alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s1
      | .Err _ => bald_wasm_compress.bald_binary_write.write_uleb128 out value
    | .Signed value => bald_wasm_compress.bald_binary_write.write_sleb128 out value
  | .Bytes v => alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out (alloc.vec.Vec.deref v)

private theorem write_put (out : Buffer) (x : compress.Encoding) : Puts out (code x) (write out x) := by
  rcases x with (v | v) | v
  · by_cases h : v.val < 2^32
    · obtain ⟨w,conv,same⟩ := small v h
      have put := unsigned_put out w
      rw [same] at put
      exact put.as (Straight.pass conv _)
    · exact (LebPut.write_uleb128_put out v).as (Straight.pass (large v h) _)
  · exact LebPut.write_sleb128_put out v
  · have same : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
    have put := Puts.extend out v.deref
    rw [same] at put
    exact put

private theorem wide (n : Std.Usize) (h : n.val < 2^63) : (UScalar.hcast .I64 n).val = n.val := by
  have e : (UScalar.hcast .I64 n).val = (n.bv.setWidth 64).toInt := rfl
  rw [e,BitVec.toInt_eq_toNat_of_lt]
  · rw [BitVec.toNat_setWidth]
    exact congrArg _ (Nat.mod_eq_of_lt (show n.val < 2^64 by omega))
  · rw [BitVec.toNat_setWidth]
    have : n.bv.toNat = n.val := rfl
    omega

private theorem step (b : Slice Std.U8) (it : alloc.vec.into_iter.IntoIter Edit) (out : Buffer)
    (removed : alloc.vec.Vec (Std.Usize × Std.I64)) (p s e : Std.Usize) (x : compress.Encoding) (l : List Edit)
    (here : it.val = (s,e,x) :: l) (good : p.val ≤ s.val ∧ s.val ≤ e.val ∧ e.val ≤ b.val.length)
    (room : out.val.length + (s.val - p.val) + (code x).size ≤ Std.Usize.max)
    (room64 : out.val.length + (s.val - p.val) + (code x).size < 2^63) (fits : b.val.length < 2^63)
    (rows : removed.val.length < Std.Usize.max) :
    ∃ it' out' removed' d, compress.rewrite_loop0_loop0.body b it out removed p = ok (cont (it',out',removed',e)) ∧
      it'.val = l ∧ bytes out'.val = bytes out.val ++ (bytes b.val).extract p.val s.val ++ code x ∧
      removed'.val = removed.val ++ [(e,d)] ∧ d.val = (e.val : Int) - out'.val.length := by
  obtain ⟨it',run,rest⟩ := next it _ _ here
  obtain ⟨t,cut,part,size⟩ : ∃ t : Slice Std.U8, core.slice.index.Slice.index
      (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) b { start := p, «end» := s } = ok t ∧
      t.val = b.val.slice p.val s.val ∧ t.val.length = s.val - p.val := by
    have := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      { start := p, «end» := s } b good.1 (by simp; omega))
    obtain ⟨t,cut,part,size⟩ := this
    exact ⟨t,cut,part,size⟩
  obtain ⟨o1,copy,data⟩ := Puts.extend out t (by simp; omega)
  have long := grown data
  rw [bytes_size,size] at long
  obtain ⟨o2,wrote,more⟩ := write_put o1 x (by omega)
  have final := grown more
  obtain ⟨d,minus,wraps,diff⟩ := Straight.minusI64 (UScalar.hcast .I64 e) (UScalar.hcast .I64 (alloc.vec.Vec.len o2))
    (by rw [wide _ (by omega),wide _ (by simp; omega)]; simp; omega) (by rw [wide _ (by omega),wide _ (by simp; omega)]; simp; omega)
  obtain ⟨r2,push,rows'⟩ := Straight.result (alloc.vec.Vec.push_spec removed (e,d) (by omega))
  refine ⟨it',o2,r2,d,?_,rest,by rw [more,data,part,extract],rows',?_⟩
  · have a : s ≥ p := good.1
    have b1 : e ≥ s := good.2.1
    have c : e ≤ Slice.len b := by change e.val ≤ b.val.length; omega
    simp only [compress.rewrite_loop0_loop0.body,run,bind_ok,uncurry,a,b1,c,ite_true,decide_true,anyhow.__private.not,
      Bool.Insts.Anyhow__privateNotBool,Bool.Insts.Anyhow__privateNotBool.not,Bool.not_true,Bool.false_eq_true,ite_false,cut,copy]
    refine (Straight.pass wrote _).trans ?_
    simp only [lift,bind_ok,minus,wraps,push]
  · rw [diff,wide _ (by omega),wide _ (by simp; omega)]
    simp

/-- What the loop records: where each field ended, and how many bytes were gone by then. -/
def shifts : Nat → Nat → List Edit → List (Nat × Int)
  | _, _, [] => []
  | p, len, (s,e,x) :: rest =>
    let len := len + (s.val - p) + (code x).size
    (e.val,e.val - len) :: shifts e.val len rest

def growth (l : List Edit) : Nat := (l.map fun x => (code x.2.2).size).sum

/-- The loop with the copy of the last bytes that follows it. -/
theorem shorten_ok (b : Slice Std.U8) (l : List Edit) (it : alloc.vec.into_iter.IntoIter Edit) (out : Buffer)
    (removed : alloc.vec.Vec (Std.Usize × Std.I64)) (p : Std.Usize) (here : it.val = l)
    (inside : p.val ≤ b.val.length) (good : Ordered b.val.length p.val l)
    (room : out.val.length + (b.val.length - p.val) + growth l ≤ Std.Usize.max)
    (room64 : out.val.length + (b.val.length - p.val) + growth l < 2^63) (fits : b.val.length < 2^63)
    (rows : removed.val.length + l.length ≤ Std.Usize.max) :
    ∃ (out' : Buffer) (removed' : alloc.vec.Vec (Std.Usize × Std.I64)) (q : Std.Usize),
      compress.rewrite_loop0_loop0 it b out removed p = ok (out',removed',q,none) ∧
      q.val ≤ b.val.length ∧
      bytes out'.val ++ (bytes b.val).extract q.val b.val.length = replaced (bytes b.val) p.val l (bytes out.val) ∧
      removed'.val.map (fun r => (r.1.val,r.2.val)) =
        removed.val.map (fun r => (r.1.val,r.2.val)) ++ shifts p.val out.val.length l := by
  induction l generalizing it out removed p with
  | nil =>
    refine ⟨out,removed,p,?_,inside,by simp [replaced],by simp [shifts]⟩
    rw [compress.rewrite_loop0_loop0,loop.eq_def]
    simp only [compress.rewrite_loop0_loop0.body,over it here,bind_ok,uncurry]
  | cons edit rest ih =>
    obtain ⟨s,e,x⟩ := edit
    obtain ⟨good,later⟩ := good
    simp only [growth,List.map_cons,List.sum_cons] at room room64 ih
    simp only [List.length_cons] at rows
    obtain ⟨it',o,r,d,run,left,wrote,row,shift⟩ := step b it out removed p s e x rest here good (by omega) (by omega) fits (by omega)
    have long := congrArg ByteArray.size wrote
    simp only [bytes_size,ByteArray.size_append,ByteArray.size_extract] at long
    obtain ⟨o',r',q,more,last,all,marks⟩ := ih it' o r e left good.2.2 later (by omega) (by omega) (by rw [row]; simp; omega)
    refine ⟨o',r',q,?_,last,?_,?_⟩
    · rw [compress.rewrite_loop0_loop0,loop.eq_def]
      simp only [run,bind_ok]
      exact more
    · rw [all,wrote]; rfl
    · rw [marks,row]
      simp only [shifts,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.singleton_append]
      rw [show out.val.length + (s.val - p.val) + (code x).size = o.val.length by omega,shift]

#print axioms shorten_ok

end WasmShorten
