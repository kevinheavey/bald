import EhFrameWords

/-! Framing of an unwind section. The next item depends only on the bytes
from the current offset on, so one step describes any sequence of records. -/
open Aeneas Aeneas.Std Result bald_eh_frame_read
namespace EhFrame
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- What starts at an offset. A record's length counts from after the length
field, which with any escape takes `lead` bytes, and `size` bytes hold the id. -/
inductive Frame
  | padding | truncated | extended | terminator
  | reserved (n : Nat)
  | short (n size : Nat)
  | overrun (n : Nat)
  | record (wide : Bool) (lead size n : Nat)

def body (left : Nat) (wide : Bool) (lead size n : Nat) : Frame :=
  if n < size then .short n size else if left < lead + n then .overrun n else .record wide lead size n

def frame (big : Bool) (bs : List Std.U8) : Frame :=
  if bs.length < 4 then if bs.all (· = 0#u8) then .padding else .truncated
  else
    let n := number big (bs.take 4)
    if n = 0 then .terminator
    else if n = 2 ^ 32 - 1 then
      if bs.length < 12 then .extended else body bs.length true 12 8 (number big ((bs.drop 4).take 8))
    else if 2 ^ 32 - 16 ≤ n then .reserved n
    else body bs.length false 4 4 n

abbrev Item := Option (core.result.Result Entry bald_eh_frame_read.Error)

/-- An error names the record's offset and is the last item. -/
def Fails (r : Records) (item : Item) (s : Records) (kind : ErrorKind → Prop) : Prop :=
  s = {r with failed := true} ∧ ∃ k, item = some (.Err ⟨r.offset,k⟩) ∧ kind k

def Answers (r : Records) (item : Item) (s : Records) : Frame → Prop
  | .padding => item = none ∧ s = {r with failed := true}
  | .truncated => Fails r item s (· = .TruncatedLength)
  | .extended => Fails r item s (· = .TruncatedExtendedLength)
  | .reserved n => Fails r item s fun k => ∃ v, k = .ReservedInitialLength v ∧ v.val = n
  | .short n size => Fails r item s fun k => ∃ v z, k = .RecordTooShort v z ∧ v.val = n ∧ z.val = size
  | .overrun n => Fails r item s fun k => ∃ v, k = .RecordOverrun v ∧ v.val = n
  | .terminator => item = some (.Ok (.Terminator r.offset)) ∧
      ∃ e, s = {r with offset := e} ∧ e.val = r.offset.val + 4
  | .record wide lead size n => ∃ (e at_ : Std.Usize) (bytes : Slice Std.U8) (id : Std.U64),
      item = some (.Ok (.Record ⟨r.offset,bytes,id,if wide then .Dwarf64 else .Dwarf32,at_⟩)) ∧
      s = {r with offset := e} ∧ e.val = r.offset.val + (lead + n) ∧ at_.val = r.offset.val + lead ∧
      bytes.val = (r.bytes.val.drop r.offset.val).take (lead + n) ∧
      id.val = number r.big (((r.bytes.val.drop r.offset.val).drop lead).take size)

abbrev next := Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next

/-- At the end of the section or after an error there are no more items. -/
theorem ended (r : Records) (h : r.failed = true ∨ r.bytes.val.length ≤ r.offset.val) : next r = ok (none,r) := by
  unfold next Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next
  rcases h with h | h
  · simp [h]
  · cases f : r.failed <;> simp [f,h]

/-- The common end of both formats, once the length is known to cover the id. -/
def rest (r : Records) (format : Format) (lead at_ : Std.Usize) (n : Std.U64) (read : Result (Option Std.U64)) :
    Result (Item × Records) := do
  let q ← core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from n
  let o ← core.result.Result.ok q
  let o ← core.option.Option.and_then
    Records.general.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize o lead
  match o with
  | none =>
    let (x,s) ← Records.fail r r.offset (.RecordOverrun n)
    ok (some x,s)
  | some total =>
    let o ← lift (Usize.checked_add r.offset total)
    match o with
    | none =>
      let (x,s) ← Records.fail r r.offset (.RecordOverrun n)
      ok (some x,s)
    | some «end» =>
      let o ← core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) r.bytes
        { start := r.offset, «end» }
      match o with
      | none =>
        let (x,s) ← Records.fail r r.offset (.RecordOverrun n)
        ok (some x,s)
      | some bytes =>
        let id ← read
        match id with
        | none =>
          let (x,s) ← Records.fail r r.offset (.RecordOverrun n)
          ok (some x,s)
        | some id => ok (some (.Ok (.Record ⟨r.offset,bytes,id,format,at_⟩)),{ r with offset := «end» })

theorem sum (x y : Std.Usize) : match Usize.checked_add x y with
    | none => Std.Usize.max < x.val + y.val
    | some z => z.val = x.val + y.val := by
  have add := Std.Usize.checked_add_bv_spec x y
  cases h : Usize.checked_add x y with
  | none => rw [h] at add; simp at add; simpa using add
  | some z => rw [h] at add; exact add.2.1

theorem finish (r : Records) (wide : Bool) (lead at_ size : Std.Usize) (n : Std.U64) (read : Result (Option Std.U64))
    (inside : r.offset.val ≤ r.bytes.val.length) (long : size.val ≤ n.val)
    (is : at_.val = r.offset.val + lead.val)
    (field : ∃ o, read = ok o ∧ if at_.val + size.val ≤ r.bytes.val.length then
        ∃ v, o = some v ∧ v.val = number r.big ((r.bytes.val.drop at_.val).take size.val) else o = none) :
    ∃ item s, rest r (if wide then .Dwarf64 else .Dwarf32) lead at_ n read = ok (item,s) ∧
      Answers r item s (body (r.bytes.val.drop r.offset.val).length wide lead.val size.val n.val) := by
  obtain ⟨o,got,there⟩ := field
  have mx := r.bytes.property
  have left : (r.bytes.val.drop r.offset.val).length = r.bytes.val.length - r.offset.val := by simp
  have over (h : r.bytes.val.length - r.offset.val < lead.val + n.val) :
      Answers r (some (.Err ⟨r.offset,.RecordOverrun n⟩)) {r with failed := true}
        (body (r.bytes.val.drop r.offset.val).length wide lead.val size.val n.val) := by
    rw [body,ite_eq_right (by omega),ite_eq_left (by omega)]
    exact ⟨rfl,_,rfl,n,rfl,rfl⟩
  obtain ⟨q,run,fits,big⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromUsizeU64.try_from.step_spec n)
  unfold rest
  rw [run,bind_ok]
  by_cases h : n.val ≤ Std.Usize.max
  case neg =>
    rw [big (by omega)]
    simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then,Records.fail]
    exact ⟨_,_,rfl,over (by omega)⟩
  obtain ⟨m,rfl,val⟩ := fits h
  clear fits big
  simp only [core.result.Result.ok,bind_ok,core.option.Option.and_then,lift,
    Records.general.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once]
  have one := sum lead m
  cases first : Usize.checked_add lead m with
  | none =>
    rw [first] at one
    have one : Std.Usize.max < lead.val + m.val := one
    simp only [Records.fail,bind_ok]
    exact ⟨_,_,rfl,over (by omega)⟩
  | some total =>
    rw [first] at one
    have one : total.val = lead.val + m.val := one
    simp only []
    have two := sum r.offset total
    cases second : Usize.checked_add r.offset total with
    | none =>
      rw [second] at two
      have two : Std.Usize.max < r.offset.val + total.val := two
      simp only [Records.fail,bind_ok]
      exact ⟨_,_,rfl,over (by omega)⟩
    | some e =>
      rw [second] at two
      have two : e.val = r.offset.val + total.val := two
      simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get]
      by_cases room : e.val ≤ r.bytes.val.length
      case neg =>
        rw [ite_eq_right (by intro c; exact room c.2)]
        simp only [Records.fail,bind_ok]
        exact ⟨_,_,rfl,over (by omega)⟩
      rw [ite_eq_left ⟨by scalar_tac,room⟩]
      rw [ite_eq_left (by omega)] at there
      obtain ⟨v,rfl,vis⟩ := there
      simp only [got,bind_ok]
      refine ⟨_,_,rfl,?_⟩
      have shape : body (r.bytes.val.drop r.offset.val).length wide lead.val size.val n.val =
          .record wide lead.val size.val n.val := by
        rw [body,ite_eq_right (by omega),ite_eq_right (by omega)]
      rw [shape]
      refine ⟨e,at_,_,v,rfl,rfl,by omega,is,?_,?_⟩
      · simp only [Slice.from_val,List.slice]
        rw [two,one,val,Nat.add_sub_cancel_left]
      · rw [vis,is,List.drop_drop]

private theorem general (r : Records) (more : r.offset.val < r.bytes.val.length) :
    ∃ item s, r.general = ok (item,s) ∧ Answers r item s (frame r.big (r.bytes.val.drop r.offset.val)) := by
  have mx := r.bytes.property
  have left : (r.bytes.val.drop r.offset.val).length = r.bytes.val.length - r.offset.val := by simp
  unfold Records.general
  simp only [Records.fail,bind_ok,lift]
  obtain ⟨o,first,is⟩ := read32 r r.offset
  rw [first,bind_ok]
  by_cases four : r.offset.val + 4 ≤ r.bytes.val.length
  case neg =>
    rw [ite_eq_right four] at is
    subst is
    have cut : ∃ v, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) r.bytes
        { start := r.offset } = ok v ∧ v.val = r.bytes.val.drop r.offset.val := by
      simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,more.le]
    obtain ⟨v,cut,vis⟩ := cut
    simp only [cut,bind_ok,core.slice.Slice.iter]
    rw [core.slice.iter.IteratorSliceIter.all_eq _ _ (fun b => decide (b = 0#u8)) (fun _ => rfl)]
    simp only [bind_ok,uncurry,List.drop_zero,vis,frame,ite_eq_left (show (r.bytes.val.drop r.offset.val).length < 4 by omega)]
    split
    · exact ⟨_,_,rfl,rfl,rfl⟩
    · exact ⟨_,_,rfl,rfl,_,rfl,rfl⟩
  rw [ite_eq_left four] at is
  obtain ⟨n,rfl,nis⟩ := is
  obtain ⟨p4,plus4,wrap4,val4⟩ := Straight.plusSize r.offset 4#usize (by change _ + 4 ≤ _; omega)
  change p4.val = r.offset.val + 4 at val4
  unfold frame
  rw [ite_eq_right (by omega)]
  simp only [← nis]
  have zero : n = 0#u32 ↔ n.val = 0 := ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  have escape : n = core.num.U32.MAX ↔ n.val = 2 ^ 32 - 1 :=
    ⟨fun h => by rw [h]; rfl,fun h => UScalar.eq_of_val_eq h⟩
  by_cases z : n.val = 0
  · rw [ite_eq_left (zero.mpr z),ite_eq_left z]
    simp only [plus4,wrap4,lift,bind_ok]
    exact ⟨_,_,rfl,rfl,p4,rfl,val4⟩
  rw [ite_eq_right (fun h => z (zero.mp h)),ite_eq_right z]
  by_cases w : n.val = 2 ^ 32 - 1
  · rw [ite_eq_left (escape.mpr w),ite_eq_left w]
    simp only [plus4,wrap4,lift,bind_ok]
    obtain ⟨o,second,is⟩ := read64 r p4
    rw [second,bind_ok]
    by_cases twelve : r.offset.val + 12 ≤ r.bytes.val.length
    case neg =>
      rw [ite_eq_right (by omega)] at is
      subst is
      rw [ite_eq_left (by omega)]
      simp only []
      exact ⟨_,_,rfl,rfl,_,rfl,rfl⟩
    rw [ite_eq_left (by omega)] at is
    obtain ⟨m,rfl,mis⟩ := is
    obtain ⟨p12,plus12,wrap12,val12⟩ := Straight.plusSize p4 8#usize (by change _ + 8 ≤ _; omega)
    change p12.val = p4.val + 8 at val12
    obtain ⟨lead,sub,wrap,lval⟩ := Straight.minusSize p12 r.offset (by omega)
    have twelve' : lead.val = 12 := by omega
    rw [ite_eq_right (by omega)]
    rw [List.drop_drop,← val4,← mis]
    simp only [plus12,wrap12,bind_ok,Format.id_size,sub,wrap]
    have size : (UScalar.cast .U64 8#usize : Std.U64).val = 8 := by
      rw [UScalar.cast_val_eq]; rfl
    by_cases small : m.val < 8
    · rw [ite_eq_left (show m < UScalar.cast .U64 8#usize by change m.val < _; omega),body,ite_eq_left small]
      exact ⟨_,_,rfl,rfl,_,rfl,m,8#usize,rfl,rfl,rfl⟩
    rw [ite_eq_right (show ¬ m < UScalar.cast .U64 8#usize by change ¬ m.val < _; omega)]
    obtain ⟨item,s,run,ans⟩ := finish r true lead p12 8#usize m (Records.u64 r p12) more.le (by change 8 ≤ _; omega)
      (by omega) (read64 r p12)
    rw [twelve'] at ans
    refine ⟨item,s,?_,ans⟩
    rw [← run]
    simp only [rest,Records.fail,bind_ok,lift]
    rfl
  rw [ite_eq_right (fun h => w (escape.mp h)),ite_eq_right w]
  by_cases top : 2 ^ 32 - 16 ≤ n.val
  · rw [ite_eq_left (show n ≥ 4294967280#u32 from top),ite_eq_left top]
    exact ⟨_,_,rfl,rfl,_,rfl,n,rfl,rfl⟩
  rw [ite_eq_right (show ¬ n ≥ 4294967280#u32 from top),ite_eq_right top]
  obtain ⟨lead,sub,wrap,lval⟩ := Straight.minusSize p4 r.offset (by omega)
  have four' : lead.val = 4 := by omega
  simp only [plus4,wrap4,lift,bind_ok,Format.id_size,sub,wrap]
  have wide : (UScalar.cast .U64 n : Std.U64).val = n.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by scalar_tac)
  have size : (UScalar.cast .U64 4#usize : Std.U64).val = 4 := by
    rw [UScalar.cast_val_eq]; rfl
  by_cases small : n.val < 4
  · rw [ite_eq_left (show (UScalar.cast .U64 n : Std.U64) < UScalar.cast .U64 4#usize by
      change (UScalar.cast .U64 n : Std.U64).val < _; omega),
      body,ite_eq_left small]
    exact ⟨_,_,rfl,rfl,_,rfl,_,4#usize,rfl,wide,rfl⟩
  rw [ite_eq_right (show ¬ (UScalar.cast .U64 n : Std.U64) < UScalar.cast .U64 4#usize by
    change ¬ (UScalar.cast .U64 n : Std.U64).val < _; omega)]
  obtain ⟨o,third,is⟩ := read32 r p4
  obtain ⟨item,s,run,ans⟩ := finish r false lead p4 4#usize (UScalar.cast .U64 n)
    (ok (o.map core.convert.num.FromU64U32.from)) more.le (by change 4 ≤ _; omega) (by omega) (by
      refine ⟨_,rfl,?_⟩
      change if p4.val + 4 ≤ _ then _ else _
      split at is <;> rename_i fit
      · obtain ⟨v,rfl,val⟩ := is
        rw [ite_eq_left fit]
        exact ⟨_,rfl,by rw [core.convert.num.FromU64U32.from_val_eq]; exact val⟩
      · rw [ite_eq_right fit,is]; rfl)
  rw [four',wide] at ans
  refine ⟨item,s,?_,ans⟩
  rw [← run]
  simp only [rest,Records.fail,bind_ok,lift]
  cases o <;> simp only [third,bind_ok,bind_tc_ok,core.option.Option.map,Option.map,
    P.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once] <;> rfl

private theorem in_range (a b v : Std.U32) :
    core.ops.range.Range.contains core.cmp.PartialOrdU32 core.cmp.PartialOrdU32 core.cmp.PartialOrdU32
      { start := a, «end» := b } v = ok (decide (a.val ≤ v.val ∧ v.val < b.val)) := by
  have le : core.cmp.impls.PartialOrdU32.le a v = decide (a.val ≤ v.val) := rfl
  have lt : core.cmp.impls.PartialOrdU32.lt v b = decide (v.val < b.val) := rfl
  by_cases h : a.val ≤ v.val <;> simp [core.ops.range.Range.contains,le,lt,h]

/-- One call consumes exactly the frame at the current offset. -/
theorem step (r : Records) (live : r.failed = false) (more : r.offset.val < r.bytes.val.length) :
    ∃ item s, next r = ok (item,s) ∧ Answers r item s (frame r.big (r.bytes.val.drop r.offset.val)) := by
  have go : ¬ r.offset ≥ Slice.len r.bytes := by
    change ¬ (Slice.len r.bytes).val ≤ r.offset.val
    simp; exact more
  have fallback (skip : r.ordinary = ok none) :
      ∃ item s, next r = ok (item,s) ∧ Answers r item s (frame r.big (r.bytes.val.drop r.offset.val)) := by
    simpa only [next,Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,live,
      Bool.false_eq_true,ite_false,ite_eq_right go,skip,bind_ok] using general r more
  by_cases big : r.big
  · exact fallback (by simp [Records.ordinary,big])
  have little : r.big = false := Bool.eq_false_iff.mpr big
  obtain ⟨o,read,facts⟩ := read64 r r.offset
  by_cases fits : r.offset.val + 8 ≤ r.bytes.val.length
  case neg =>
    rw [ite_eq_right fits] at facts
    subst o
    exact fallback (by simp [Records.ordinary,big,read,core.option.Try.branch,core.option.FromResidual.from_residual])
  rw [ite_eq_left fits,little] at facts
  obtain ⟨h,rfl,value⟩ := facts
  have room : 8 ≤ (r.bytes.val.drop r.offset.val).length := by simp; omega
  obtain ⟨low,high⟩ := header _ room h value
  generalize number_eq : (UScalar.cast .U32 h : Std.U32) = n at low
  by_cases valid : (4#u32 : Std.U32).val ≤ n.val ∧ n.val < (4294967280#u32 : Std.U32).val
  case neg =>
    exact fallback (by simp only [Records.ordinary,little,Bool.false_eq_true,ite_false,read,number_eq,core.option.Try.branch,lift,bind_ok,in_range,valid,decide_false,Bool.false_eq_true])
  have valid_ : 4 ≤ n.val ∧ n.val < 4294967280 := valid
  have n_ : (UScalar.cast .Usize n : Std.Usize).val = n.val := by simp
  obtain ⟨total,plus,wrap,size⟩ := Straight.plusSize (UScalar.cast .Usize n) 4#usize (by rw [n_]; scalar_tac)
  have size : total.val = n.val + 4 := by simpa [n_] using size
  obtain ⟨o,slice,which⟩ := cut r.bytes r.offset total
  have guard : (4#u32 : Std.U32).val ≤ n.val ∧ n.val < (4294967280#u32 : Std.U32).val := valid
  split at which
  case isFalse =>
    subst o
    exact fallback (by simp only [Records.ordinary,little,Bool.false_eq_true,ite_false,read,number_eq,bind_ok,core.option.Try.branch,lift,
      in_range,guard,decide_true,ite_true,plus,wrap,slice,core.option.FromResidual.from_residual,ite_self])
  rename_i inside
  obtain ⟨bytes,rfl,part⟩ := which
  have mx := r.bytes.property
  obtain ⟨at_,p4,w4,v4⟩ := Straight.plusSize r.offset 4#usize (by change _ + 4 ≤ _; omega)
  obtain ⟨stop,add,wadd,last⟩ := Straight.plusSize r.offset (Slice.len bytes) (by
    simp only [Slice.len_val,Slice.length,part,List.length_take,List.length_drop]; omega)
  let id : Std.U64 := ⟨h.bv >>> (32#i32 : Std.I32).toNat⟩
  let record : Record := ⟨r.offset,bytes,id,.Dwarf32,at_⟩
  have ordinary : r.ordinary = ok (some record) := by
    simp only [Records.ordinary,little,Bool.false_eq_true,ite_false,read,number_eq,bind_ok,core.option.Try.branch,lift,in_range,guard,decide_true,ite_true,
      plus,wrap,slice,Straight.shr h 32#i32 (by decide),Straight.shrU64 h 32#i32 (by decide),p4,w4]
    rfl
  have ends : record.end = ok stop := by simp only [record,Record.end,add,wadd,lift]
  refine ⟨some (.Ok (.Record record)),{r with offset := stop},?_,?_⟩
  · simp only [next,Records.Insts.CoreIterTraitsIteratorIteratorResultEntryError.next,live,Bool.false_eq_true,ite_false,
      ite_eq_right go,ordinary,bind_ok,ends]
  · change n.val = _ at low
    have length : (Slice.len bytes).val = total.val := by
      simp only [Slice.len_val,Slice.length,part,List.length_take,List.length_drop]; omega
    rw [little,frame,ite_eq_right (by omega),← low,ite_eq_right (by omega),ite_eq_right (by omega),
        ite_eq_right (by omega),body,ite_eq_right (by omega),ite_eq_right (by simp; omega)]
    refine ⟨stop,at_,bytes,id,rfl,by rw [little],by omega,v4,?_,?_⟩
    · rw [part,size,Nat.add_comm]
    · change (h.bv >>> (32#i32 : Std.I32).toNat).toNat = _
      rw [BitVec.toNat_ushiftRight,little,Nat.shiftRight_eq_div_pow]
      exact high


/-- A framed record ends where the reader continues, and its body is what follows the id. -/
theorem contents (r : Records) (item : Item) (s : Records) (wide : Bool) (lead size n : Nat)
    (width : size = if wide then 8 else 4) (long : size ≤ n)
    (fit : r.offset.val + (lead + n) ≤ r.bytes.val.length)
    (h : Answers r item s (.record wide lead size n)) :
    ∃ (e : Entry) (x : Record) (b : Slice Std.U8), item = some (.Ok e) ∧ e = .Record x ∧
      x.end = ok s.offset ∧ x.body = ok b ∧
      b.val = ((r.bytes.val.drop r.offset.val).drop (lead + size)).take (n - size) := by
  have mx := r.bytes.property
  obtain ⟨e,at_,bytes,id,rfl,rfl,eis,ais,bis,-⟩ := h
  have len : bytes.val.length = lead + n := by rw [bis]; simp; omega
  have whole : (Slice.len bytes).val = lead + n := by simp [len]
  obtain ⟨z,add,wrap,zis⟩ := Straight.plusSize r.offset (Slice.len bytes) (by omega)
  obtain ⟨p,sub,wrap',pis⟩ := Straight.minusSize at_ r.offset (by omega)
  have format : Format.id_size (if wide then .Dwarf64 else .Dwarf32) = ok (if wide then 8#usize else 4#usize) := by
    cases wide <;> rfl
  have sizes : (if wide then 8#usize else 4#usize : Std.Usize).val = size := by
    rw [width]; cases wide <;> rfl
  obtain ⟨q,add',wrap'',qis⟩ := Straight.plusSize p (if wide then 8#usize else 4#usize) (by omega)
  have cut : ∃ v, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) bytes
      { start := q } = ok v ∧ v.val = bytes.val.drop q.val := by
    simp [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      show q.val ≤ bytes.val.length by omega]
  obtain ⟨v,cut,vis⟩ := cut
  refine ⟨_,_,v,rfl,rfl,?_,?_,?_⟩
  · simp only [Record.end,add,wrap,lift]
    exact congrArg ok (UScalar.eq_of_val_eq (show z.val = e.val by omega))
  · simp only [Record.body,sub,wrap',lift,bind_ok,format,add',wrap'',cut]
  · rw [vis,bis,List.drop_take,show q.val = lead + size by omega,show lead + n - (lead + size) = n - size by omega]

/-- An error or the end is final. -/
theorem final (r s : Records) (item : Item) (run : next r = ok (item,s)) (stop : ∀ e, item ≠ some (.Ok e)) :
    next s = ok (none,s) := by
  by_cases h : r.failed = true ∨ r.bytes.val.length ≤ r.offset.val
  · rw [ended r h] at run
    simp at run
    obtain ⟨-,rfl⟩ := run
    exact ended r h
  · have live : r.failed = false := by simpa using fun f => h (.inl f)
    obtain ⟨i,t,same,ans⟩ := step r live (by omega)
    rw [run] at same
    simp at same
    obtain ⟨rfl,rfl⟩ := same
    apply ended
    left
    cases f : frame r.big (r.bytes.val.drop r.offset.val) <;> rw [f] at ans
    case padding => rw [ans.2]
    case terminator => exact absurd ans.1 (stop _)
    case record => obtain ⟨_,_,_,_,h,-⟩ := ans; exact absurd h (stop _)
    all_goals rw [ans.1]

/-- The reader starts at the beginning in the caller's byte order. -/
theorem start (bytes : Slice Std.U8) (endian : bald_binary_read.endian.Endian) :
    records bytes endian = ok ⟨bytes,0#usize,false,match endian with | .Little => false | .Big => true⟩ := by
  cases endian <;> rfl

#print axioms step
#print axioms contents
#print axioms final
#print axioms start

end EhFrame
