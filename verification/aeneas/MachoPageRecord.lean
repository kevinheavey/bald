import MachoChainRecord
import MachoPageChains

/-! The record of a segment that gets more pages: the bytes that Bald writes for it. -/
open Aeneas Aeneas.Std Result
open MachoOctets (step)
open MachoChainRecord (Buffer append)
open bald_macho_incr_chain_pages
namespace MachoPageRecord
open MachoPageChains
set_option linter.unusedSimpArgs false

/-- A number in `n` little-endian bytes. -/
def wire : Nat → Nat → List Std.U8
  | 0, _ => []
  | n+1, v => ⟨BitVec.ofNat 8 v⟩ :: wire n (v/256)

@[simp] theorem wire_length : ∀ n v, (wire n v).length = n
  | 0, _ => rfl
  | n+1, v => by simp [wire,wire_length n]

theorem wire_octets : ∀ n v, MachoOctets.octets (wire n v) = MachoLink.Tables.le n v
  | 0, _ => rfl
  | n+1, v => by
    simp only [wire,MachoOctets.octets,List.map_cons,MachoLink.Tables.le]
    refine congrArg₂ _ ?_ (wire_octets n _)
    apply UInt8.toNat_inj.mp
    change (BitVec.ofNat 8 v).toNat = _
    rw [MachoLink.Tables.byte_toNat (Nat.mod_lt _ (by decide)),BitVec.toNat_ofNat]

theorem octets_same {a b : List Std.U8} (h : MachoOctets.octets a = MachoOctets.octets b) : a = b := by
  refine List.map_injective_iff.mpr ?_ h
  intro x y e
  have : x.bv = y.bv := congrArg UInt8.toBitVec e
  exact (UScalar.eq_equiv_bv_eq x y).mpr this

theorem unsigned_wire : ∀ n v, Stub.unsigned (wire n v) = v % 256^n
  | 0, v => by simp [wire,Stub.unsigned,Nat.mod_one]
  | n+1, v => by
    rw [wire,Stub.unsigned,unsigned_wire n]
    change (BitVec.ofNat 8 v).toNat + _ = _
    rw [BitVec.toNat_ofNat,show 256^(n+1) = 256*256^n from Nat.pow_succ']
    exact Nat.mod_mul.symm

theorem append16 {v r : Buffer} {x : Std.U16}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U16.to_le_bytes x)) = ok r) :
    r.val = v.val ++ wire 2 x.val := by
  apply octets_same
  rw [MachoChainRecord.append16 run,← wire_octets]
  simp

theorem append32 {v r : Buffer} {x : Std.U32}
    (run : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v (Array.to_slice (core.num.U32.to_le_bytes x)) = ok r) :
    r.val = v.val ++ wire 4 x.val := by
  apply octets_same
  rw [MachoChainRecord.append32 run,← wire_octets]
  simp

/-- Zeros up to the next multiple of eight. -/
def pad (n : Nat) : List Std.U8 := List.replicate ((8-n%8)%8) 0#u8

theorem padded {v r : Buffer} {n : Std.Usize} (h1 : core.num.Usize.next_multiple_of (alloc.vec.Vec.len v) 8#usize = ok n)
    (h2 : alloc.vec.Vec.resize core.clone.CloneU8 v n 0#u8 = ok r) : r.val = v.val ++ pad v.val.length := by
  apply octets_same
  rw [MachoChainRecord.padded h1 h2]
  simp only [MachoOctets.octets,List.map_append,pad,List.map_replicate]
  rfl

theorem resized {v r : Buffer} {n : Std.Usize} {x : Std.U8} (more : v.val.length ≤ n.val)
    (run : alloc.vec.Vec.resize core.clone.CloneU8 v n x = ok r) : r.val = v.val ++ List.replicate (n.val - v.val.length) x := by
  obtain ⟨r',run',is⟩ := Straight.result (alloc.vec.Vec.resize_spec core.clone.CloneU8 v n x rfl)
  rw [run] at run'
  obtain rfl : r = r' := by simpa using run'
  rw [is,List.resize,List.take_of_length_le more]
  simp

theorem got {s r : Slice Std.U8} {b e : Std.Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) s { start := b, «end» := e } = ok (some r)) :
    r.val = (s.val.take e.val).drop b.val ∧ b.val ≤ e.val ∧ e.val ≤ s.val.length := by
  change core.slice.index.SliceIndexRangeUsizeSlice.get _ s = _ at run
  unfold core.slice.index.SliceIndexRangeUsizeSlice.get at run
  split at run
  · rename_i h
    obtain rfl : _ = r := by simpa using run
    exact ⟨by simp [List.slice,Slice.drop,List.drop_take],by simpa using h⟩
  · simp at run

theorem got_from {s r : Slice Std.U8} {b : Std.Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) s { start := b } = ok (some r)) :
    r.val = s.val.drop b.val ∧ b.val ≤ s.val.length := by
  change core.slice.index.SliceIndexRangeFromUsizeSlice.get _ s = _ at run
  unfold core.slice.index.SliceIndexRangeFromUsizeSlice.get at run
  split at run
  · rename_i h
    obtain rfl : _ = r := by simpa using run
    exact ⟨by simp [List.slice,Slice.drop],by simpa using h⟩
  · simp at run

theorem got_to {s r : Slice Std.U8} {e : Std.Usize}
    (run : core.slice.Slice.get (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := e } = ok (some r)) :
    r.val = s.val.take e.val ∧ e.val ≤ s.val.length := by
  change core.slice.index.SliceIndexRangeToUsizeSlice.get _ s = _ at run
  unfold core.slice.index.SliceIndexRangeToUsizeSlice.get at run
  split at run
  · rename_i h
    obtain rfl : _ = r := by simpa using run
    exact ⟨by simp [List.slice,Slice.drop],by simpa using h⟩
  · simp at run

theorem narrowed {x : Std.Usize} {y : Std.U32} (run : core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from x = ok (.Ok y)) :
    y.val = x.val := by
  obtain ⟨r,run',fits,over⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec x)
  rw [run] at run'
  obtain rfl : _ = r := by simpa using run'
  by_cases h : x.val ≤ Std.U32.max
  · obtain ⟨n,e,nv⟩ := fits h
    obtain rfl : y = n := by simpa using e
    exact nv
  · simp at over; omega

/-- An error that is given a message is still one. -/
theorem failed {T E F C} {i : core.ops.function.FnOnce C E F} {e : E} {c : C} {r : core.result.Result T F}
    (run : core.result.Result.map_err i (.Err e) c = ok r) : ∃ m, r = .Err m := by
  unfold core.result.Result.map_err at run
  obtain ⟨m,_,run⟩ := step run
  exact ⟨m,by simpa using run.symm⟩

theorem sum {x y z : Std.Usize} (run : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (room : x.val + y.val ≤ Std.Usize.max) :
    z.val = x.val + y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.plusSize x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

theorem product {x y z : Std.Usize} (run : x * y = ok z ∨ lift (Std.Usize.wrapping_mul x y) = ok z) (room : x.val * y.val ≤ Std.Usize.max) :
    z.val = x.val * y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.timesSize x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

theorem less {x y z : Std.Usize} (run : x - y = ok z ∨ lift (Std.Usize.wrapping_sub x y) = ok z) (room : y.val ≤ x.val) :
    z.val = x.val - y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.minusSize x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

theorem less16 {x y z : Std.U16} (run : x - y = ok z ∨ lift (Std.U16.wrapping_sub x y) = ok z) (room : y.val ≤ x.val) :
    z.val = x.val - y.val := by
  obtain ⟨w,a,b,is⟩ := Straight.minus16 x y room
  rcases run with run | run
  · rw [a] at run; obtain rfl : w = z := by simpa using run
    exact is
  · rw [b] at run; obtain rfl : w = z := by simpa [lift] using run
    exact is

/-- The checked and the wrapping translation of an operation. -/
macro "either " h:ident : tactic => `(tactic| first | exact .inl $h | exact .inr $h)

/-- The next step of a run that succeeds. -/
macro "go " run:ident v:rcasesPat h:ident : tactic => `(tactic| (
  have next := step $run
  clear $run
  obtain ⟨$v,$h:ident,$run:ident⟩ := next))

/-- Go on behind a `?` on an option. -/
macro "ask " run:ident v:ident h:ident : tactic => `(tactic| (
  go $run o $h
  rcases o with _ | $v
  · simp [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident
  simp only [core.option.Option.ok_or,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at $run:ident))

/-- Go on behind a `?` on a number that has to fit 32 bits. -/
macro "fit " run:ident v:ident h:ident : tactic => `(tactic| (
  go $run o $h
  go $run q also
  rcases o with $v | e
  swap
  · obtain ⟨m,no⟩ := failed also
    subst no
    simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at $run:ident
  have same := also
  clear also
  simp only [core.result.Result.map_err,ok.injEq] at same
  subst same
  replace $h := narrowed $h
  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at $run:ident))

/-- The start of a page after `added` pages came before the lists, if it can be written. -/
def shift (start added : Nat) : Option Nat :=
  if start = 65535 ∨ start < 32768 then some start else if start + added < 65535 then some (start + added) else none

theorem read_half_some {d : Slice Std.U8} {p : Std.Usize} {w : Std.U16} (run : bald_binary_read.read_u16_le d p = ok (some w)) :
    p.val + 2 ≤ d.val.length ∧ w.val = half d.val p.val := by
  by_cases fits : p.val + 2 ≤ d.val.length
  · obtain ⟨w',run',is⟩ := read_half d p fits
    rw [run] at run'
    obtain rfl : w = w' := by simpa using run'
    exact ⟨fits,is⟩
  · exfalso
    have sum := Std.Usize.checked_add_bv_spec p 2#usize
    cases e : Std.Usize.checked_add p 2#usize with
    | none =>
      simp [bald_binary_read.read_u16_le,bald_binary_read.slice,bald_binary_read.range_end,lift,e,core.option.Option.filter,core.option.Try.branch,
        core.option.FromResidual.from_residual] at run
    | some m =>
      rw [e] at sum
      have is : m.val = p.val + 2 := sum.2.1
      have : ¬ m.val ≤ d.val.length := by omega
      simp [bald_binary_read.read_u16_le,bald_binary_read.slice,bald_binary_read.range_end,
        bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,lift,e,core.option.Option.filter,core.option.Try.branch,
        core.option.FromResidual.from_residual,this] at run

private theorem starts_run (old : Slice Std.U8) (stop : Std.Usize) (added : Std.U16) : ∀ (n : Nat) (rec out : Buffer) (p : Std.Usize),
    stop.val = p.val + 2*n → grow.put_starts_loop rec old stop added p = ok (.Ok (),out) →
    ∃ ws : List Nat, ws.length = n ∧ (∀ i < n, shift (half old.val (p.val + 2*i)) added.val = ws[i]?) ∧ out.val = rec.val ++ ws.flatMap (wire 2) := by
  intro n
  induction n with
  | zero =>
    intro rec out p at_ run
    unfold grow.put_starts_loop at run
    rw [loop.eq_def] at run
    have : ¬ p < stop := by change ¬ p.val < stop.val; omega
    simp only [grow.put_starts_loop.body,this,ite_false,bind_ok] at run
    obtain rfl : rec = out := by simpa using run
    exact ⟨[],rfl,by simp,by simp⟩
  | succ n ih =>
    intro rec out p at_ run
    unfold grow.put_starts_loop at run
    rw [loop.eq_def] at run
    have := stop.hBounds
    go run c body
    simp only [grow.put_starts_loop.body,show p < stop from by change p.val < stop.val; omega,ite_true] at body
    rcases c with ⟨rec1,q⟩ | ⟨r,last⟩
    swap
    · obtain ⟨rfl,rfl⟩ : r = .Ok () ∧ last = out := by simpa using run
      ask body w here_
      ask body v moved
      go body _ gone
      go body _ gone
      go body _ gone
      go body _ gone
      simp at body
    ask body w here_
    ask body v moved
    go body _ a1
    obtain rfl := by simpa [lift] using a1
    go body _ a2
    obtain rfl := by simpa [lift] using a2
    go body rec1 put
    go body q next
    obtain ⟨rfl,rfl⟩ : rec1 = _ ∧ q = _ := by simpa using body
    simp only at run
    have two : (2#usize : Std.Usize).val = 2 := rfl
    have qv := sum (by either next) (by rw [two]; scalar_tac)
    obtain ⟨ws,len,are,is⟩ := ih rec1 out q (by omega) run
    obtain ⟨_,wv⟩ := read_half_some here_
    obtain ⟨r,shifted,rv⟩ := shifted_exact w added
    rw [moved] at shifted
    obtain rfl : some v = r := by simpa using shifted
    refine ⟨v.val :: ws,by simp [len],?_,by rw [is,append16 put]; simp⟩
    intro i less
    cases i with
    | zero => rw [Nat.mul_zero,Nat.add_zero,← wv]; exact rv.symm
    | succ i => rw [List.getElem?_cons_succ,← are i (by omega),qv,two]; congr 2; omega

/-- The record of a segment with `n` pages after it gets `m`: its size and page count are new, each start is shifted, the
new pages have none, and the lists follow. -/
theorem grown_exact {old : Slice Std.U8} {n m : Std.U16} {rec : Buffer} (host : 2^33 ≤ Std.Usize.max) (short : old.val.length < 2^32)
    (more : n.val < m.val)
    (run : grow.grown old n m = ok (.Ok rec)) : ∃ ws : List Nat, ws.length = n.val ∧ 22 + 2*n.val ≤ old.val.length ∧
      (∀ i < n.val, shift (half old.val (22+2*i)) (m.val-n.val) = ws[i]?) ∧
      old.val.length + 2*(m.val-n.val) < 2^32 ∧
      rec.val = (wire 4 (old.val.length + 2*(m.val-n.val)) ++ (old.val.take 20).drop 4 ++ wire 2 m.val ++ ws.flatMap (wire 2) ++
        List.replicate (2*(m.val-n.val)) 255#u8 ++ old.val.drop (22+2*n.val)) ++ pad (old.val.length + 2*(m.val-n.val)) := by
  unfold grow.grown at run
  go run added a1
  have added_ := less16 (by either a1) (by omega)
  go run _ a2
  obtain rfl := by simpa [lift] using a2
  go run t a3
  go run stop a4
  have n_ := n.hBounds
  have m_ := m.hBounds
  have wide : 2^32 ≤ Std.Usize.max + 1 := by scalar_tac
  have two : (2#usize : Std.Usize).val = 2 := rfl
  have head_ : (22#usize : Std.Usize).val = 22 := rfl
  have grew (x : Std.U16) : (core.convert.num.FromUsizeU16.from x).val = x.val := by simp
  have small (x : Std.U16) : x.val < 65536 := x.hBounds
  have t_ := product (by either a3) (by rw [grew,two]; have := small n; omega)
  rw [grew,two] at t_
  have stop_ := sum (by either a4) (by rw [t_,head_]; have := small n; omega)
  rw [t_,head_] at stop_
  ask run head h1
  ask run lists h2
  obtain ⟨head1,_,head2⟩ := got h1
  obtain ⟨lists1,lists2⟩ := got_from h2
  go run _ a5
  obtain rfl := by simpa [lift] using a5
  go run u a6
  go run total a7
  have u_ := product (by either a6) (by rw [grew,two]; have := small added; omega)
  rw [grew,two,added_] at u_
  have len : (Slice.len old).val = old.val.length := by simp
  have top : old.val.length ≤ Std.Usize.max := old.property
  fit run size h3
  go run _ gone
  go run _ gone
  go run _ a8
  obtain rfl := by simpa [lift] using a8
  go run _ a9
  obtain rfl := by simpa [lift] using a9
  go run r1 p1
  go run r2 p2
  go run _ b1
  obtain rfl := by simpa [lift] using b1
  go run _ b2
  obtain rfl := by simpa [lift] using b2
  go run r3 p3
  go run ⟨o,r4⟩ p4
  rcases o with ⟨⟩ | e
  swap
  · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run
  go run cf gone
  obtain rfl : core.ops.control_flow.ControlFlow.Continue () = cf := by simpa using gone
  go run _ b3
  obtain rfl := by simpa [lift] using b3
  obtain ⟨u',b4,run⟩ := step run
  have u'_ := product (by either b4) (by rw [grew,two]; have := small added; omega)
  rw [grew,two,added_] at u'_
  go run n5 b5
  go run r5 p5
  go run r6 p6
  go run n7 b7
  go run r7 p7
  obtain rfl : r7 = rec := by simpa using run
  have four : (4#usize : Std.Usize).val = 4 := rfl
  have twenty : (20#usize : Std.Usize).val = 20 := rfl
  have size_ := sum (by either a7) (by rw [len,u_]; have := small m; omega)
  rw [len,u_] at size_
  obtain ⟨ws,count,are,e4⟩ := starts_run old stop added n.val r3 r4 22#usize (by omega) p4
  rw [append16 p3,append p2,append32 p1,head1,four,twenty] at e4
  have e4 : r4.val = wire 4 size.val ++ (old.val.take 20).drop 4 ++ wire 2 m.val ++ ws.flatMap (wire 2) := by rw [e4]; rfl
  have l4 : r4.val.length = 22 + 2*n.val := by
    have (l : List Nat) : (l.flatMap (wire 2)).length = 2*l.length := by induction l <;> simp_all; omega
    rw [e4]; simp only [List.length_append,wire_length,List.length_drop,List.length_take,this,count]; omega
  have l4' : (alloc.vec.Vec.len r4).val = 22 + 2*n.val := by rw [← l4]; simp
  have n5_ := sum (by either b5) (by rw [l4',u'_]; have := small m; have := r5.property; omega)
  rw [l4',u'_] at n5_
  have e5 : r5.val = r4.val ++ List.replicate (2*(m.val-n.val)) 255#u8 := by
    rw [resized (by omega) p5,n5_,l4]; congr 2; omega
  have e6 := append p6
  have e7 := padded b7 p7
  have l6 : r6.val.length = old.val.length + 2*(m.val-n.val) := by
    rw [e6,e5,lists1]; simp only [List.length_append,l4,List.length_replicate,List.length_drop]; omega
  refine ⟨ws,count,by omega,by rw [← added_]; exact are,?_,?_⟩
  · have : size.val < 2^32 := size.hBounds
    omega
  · rw [e7,l6,e6,e5,e4,lists1,stop_,h3,size_,Nat.mul_comm (m.val-n.val) 2,Nat.mul_comm n.val 2]

#print axioms grown_exact

end MachoPageRecord
