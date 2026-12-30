import WasmParseMeets
import WasmValues

/-! The value types that Bald's parser reads. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink (ValType)
open WasmValues (value Packed)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- `run` returns. What it accepts, `g` accepts too, up to the same place, and `good` holds for both values. -/
def Within {α β : Type} (r : Reader) (g : Get α) (good : β → α → Prop) (run : Result (Answer β × Reader)) : Prop :=
  ∃ x, run = ok x ∧ ∀ v r', x = (.Ok v,r') → r'.bytes = r.bytes ∧ ∃ w, g (input r) r.pos.val = .ok (w,r'.pos.val) ∧ good v w

theorem Within.meets {α β : Type} {r : Reader} {g : Get α} {good : β → α → Prop} {run : Result (Answer β × Reader)}
    (h : Within r g good run) : Meets r g (Gives good) Fails run := by
  intro w q read
  obtain ⟨⟨x,r'⟩,run,is⟩ := h
  refine ⟨_,run,?_⟩
  cases x with
  | Err e => exact .inr ⟨e,r',rfl⟩
  | Ok v =>
    obtain ⟨same,w',read',is⟩ := is v r' rfl
    cases read'.symm.trans read
    exact .inl ⟨r',same,rfl,v,rfl,is⟩

/-- Refused. -/
theorem Within.no {α β : Type} {r r' : Reader} {g : Get α} {good : β → α → Prop} {e : anyhow.Error} :
    Within r g good (ok (.Err e,r')) := ⟨_,rfl,fun v r' h => by cases h⟩

theorem Within.yes {α β : Type} {r : Reader} {g : Get α} {good : β → α → Prop} {v : β} {w : α} {q : Std.Usize}
    (read : g (input r) r.pos.val = .ok (w,q.val)) (is : good v w) : Within r g good (ok (.Ok v,{ r with pos := q })) :=
  ⟨_,rfl,fun v' r' h => by cases h; exact ⟨rfl,w,read,is⟩⟩

theorem Within.as {α β : Type} {r : Reader} {g : Get α} {good : β → α → Prop} {run run' : Result (Answer β × Reader)}
    (h : Within r g good run) (e : run' = run) : Within r g good run' := e ▸ h

open bald_binary_read (leadingSigned leadingSigned_value fitsSigned) in
/-- A small number in at most five bytes reads as one of 33 bits. -/
theorem prefix_narrow {l : List Std.U8} {n : Int} {k : Nat} (h : leadingSigned 64 (l.take 5) = some (n,k)) (pos : 0 ≤ n) (small : n < 2^32) :
    leadingSigned 33 l = some (n,k) ∧ k ≤ l.length := by
  rw [leadingSigned_value 64 (by decide)] at h
  rw [leadingSigned_value 33 (by decide)]
  generalize j_ : (l.take 5).findIdx (fun b => decide (b.val < 128)) = j at h
  split at h
  case isFalse => cases h
  rename_i c
  cases h
  have len : (l.take 5).length = min 5 l.length := by simp
  have j5 : j < 5 := by omega
  have same : l.findIdx (fun b => decide (b.val < 128)) = j := by
    have : l = l.take 5 ++ l.drop 5 := (List.take_append_drop 5 l).symm
    rw [this,List.findIdx_append,ite_eq_left (by rw [j_]; exact c.1),j_]
  rw [same]
  have cut : (l.take 5).take (j+1) = l.take (j+1) := by rw [List.take_take]; congr 1; omega
  rw [cut] at pos small ⊢
  exact ⟨ite_eq_left ⟨by omega,by omega,by unfold fitsSigned; omega⟩,by omega⟩

/-- A packed type that says nothing about a global. -/
def Packed0 (v : Std.U32) : Prop := Packed v ∧ v.val / 256 % 2 = 0

/-- The heap type that Bald has read. -/
def Heap (op : Std.U8) (v : Std.U32) (h : Int) : Prop := value v = .ref (op.val == 0x63) h ∧ Packed0 v

theorem heap_of (r : Reader) {n : Int} {k : Nat} (found : bald_binary_read.leadingSigned 33 (r.bytes.val.drop r.pos.val) = some (n,k))
    (known : 0 ≤ n ∨ -23 ≤ n ∧ n ≤ -12) : WasmLink.Tables.heap.get (input r) r.pos.val = .ok (n,r.pos.val + k) := by
  have := signed_option 33 r
  rw [found] at this
  cases read : CoreLink.getSigned 33 (input r) r.pos.val with
  | error e => rw [read] at this; cases this
  | ok x =>
    rw [read] at this
    cases (Option.some.inj this : x = _)
    refine WasmLink.Parse.get_bind.2 ⟨n,_,read,WasmLink.Parse.get_check.2 ⟨by simpa using known,rfl⟩⟩

/-- A reference with a heap type of its own. -/
theorem packed_ref {op : Std.U8} (is : op.val = 0x63 ∨ op.val = 0x64) {v : Std.U32} {n : Int} (known : 0 ≤ n ∨ op.val = 0x64 ∧ -23 ≤ n ∧ n ≤ -12)
    (h : (v.val : Int) = op.val + (n + 64) * 512) : Heap op v n := by
  have low : v.val % 256 = op.val := by rcases is with e | e <;> rw [e] at h ⊢ <;> omega
  have high : WasmValues.heap v = n := by unfold WasmValues.heap; rcases is with e | e <;> rw [e] at h <;> omega
  have bit : v.val / 256 % 2 = 0 := by rcases is with e | e <;> rw [e] at h <;> omega
  unfold Heap Packed0
  rw [and_iff_left bit]
  unfold value Packed
  rcases is with e | e <;> rw [low,e,high] <;> simp <;> omega

/-- An opcode and a heap type above bit 9. -/
theorem packs (op : Std.U8) (x : Std.U32) (small : x.val < 2^23) : ∃ y, x <<< 9#i32 = ok y ∧
    Std.U32.wrapping_shl x (IScalar.hcast .U32 9#i32) = y ∧ (core.convert.num.FromU32U8.from op ||| y).val = op.val + x.val * 512 := by
  have h : 0 ≤ (9#i32).val ∧ (9#i32).toNat < 32 := by decide
  refine ⟨_,Straight.shl x 9#i32 h,Straight.shlU32 x 9#i32 h,?_⟩
  have top : op.val < 2^9 := by have := op.hBounds; scalar_tac
  have shifted : (⟨x.bv <<< (9#i32).toNat⟩ : Std.U32).val = x.val * 512 := by
    change (x.bv <<< 9).toNat = _
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by change x.val * 2^9 < 2^32; omega)
  rw [UScalar.val_or,core.convert.num.FromU32U8.from_val_eq,shifted,Nat.or_comm]
  have := Nat.shiftLeft_add_eq_or_of_lt top x.val
  rw [Nat.shiftLeft_eq] at this
  rw [← this]; omega

theorem long_reads (r : Reader) {op : Std.U8} (is : op.val = 0x63 ∨ op.val = 0x64) (first : Std.U8) (inside : r.pos.val < r.bytes.val.length) :
    Within r WasmLink.Tables.heap.get (Heap op) (bald_wasm_value_types.read_long_heap r op first) := by
  unfold bald_wasm_value_types.read_long_heap
  have some_ : ∃ b, (match first with
      | 98#uscalar => ok true
      | 101#uscalar => ok true
      | 104#uscalar => ok true
      | 117#uscalar => ok true
      | _ => ok false : Result Bool) = ok b := by split <;> exact ⟨_,rfl⟩
  obtain ⟨b,test⟩ := some_
  refine Within.as ?_ (Straight.pass test _)
  cases b with
  | true =>
    refine Within.as ?_ (ite_eq_left rfl)
    refine Within.as (run := ok (.Err (),r)) Within.no ?_
    exact (Straight.pass (r := bald_wasm_parse.bald_wasm_value_types.unsupported Std.U32) (x := .Err ()) ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)) _).trans rfl
  | false =>
    refine Within.as ?_ (ite_eq_right (by simp))
    have cap := r.bytes.property
    obtain ⟨e,ev⟩ : ∃ e : Std.Usize, e = core.cmp.impls.OrdUsize.min (Slice.len r.bytes) (core.num.Usize.saturating_add r.pos 5#usize) := ⟨_,rfl⟩
    refine Within.as ?_ ((Straight.pass rfl _).trans (Straight.pass (congrArg ok ev.symm) _))
    have ev : e.val = min r.bytes.val.length (r.pos.val + 5) := by
      rw [ev]
      have sat : (core.num.Usize.saturating_add r.pos 5#usize).val = min Std.Usize.max (r.pos.val + 5) := by
        change (BitVec.ofNat _ _).toNat = _
        rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
        · have : UScalar.max .Usize = Std.Usize.max := by simp [UScalar.max,Std.Usize.max,Std.Usize.numBits]
          rw [this]; rfl
        · have : min (UScalar.max .Usize) (r.pos.val + (5#usize).val) ≤ UScalar.max .Usize := Nat.min_le_left _ _
          have : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by rw [UScalar.max]; have : 0 < 2 ^ UScalarTy.Usize.numBits := by positivity
                                                                        omega
          omega
      simp only [core.cmp.impls.OrdUsize.min]
      split <;> rename_i c <;> simp at c ⊢ <;> scalar_tac
    obtain ⟨F,cut,Fv⟩ : ∃ F, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) r.bytes { start := r.pos, «end» := e } = ok F ∧
        F.val = (r.bytes.val.drop r.pos.val).take 5 := by
      have ok_ : r.pos ≤ e ∧ e.val ≤ r.bytes.length := ⟨by change r.pos.val ≤ e.val; omega,by simp; omega⟩
      refine ⟨_,ite_eq_left ok_,?_⟩
      simp only [Slice.from_val,List.slice,ev]
      rw [List.take_eq_take_iff]
      simp; omega
    refine Within.as ?_ ((Straight.pass cut _).trans (Straight.pass rfl _))
    obtain ⟨x,run,h⟩ := i64_reads ⟨F,0#usize⟩
    refine Within.as ?_ (Straight.pass run _)
    rcases h with ⟨h1,n,same,read,v,rfl,vn⟩ | ⟨-,e,s,rfl⟩
    case inr => exact Within.no.as ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))
    have found := signed_option 64 ⟨F,0#usize⟩
    rw [show CoreLink.getSigned 64 (input ⟨F,0#usize⟩) (0#usize).val = _ from read] at found
    simp only [Except.toOption,List.drop_zero,Fv,show (0#usize).val = 0 from rfl,Nat.zero_add] at found
    have found : bald_binary_read.leadingSigned 64 ((r.bytes.val.drop r.pos.val).take 5) = some (n,h1.pos.val) := by
      cases l : bald_binary_read.leadingSigned 64 ((r.bytes.val.drop r.pos.val).take 5) with
      | none => rw [l] at found; cases found
      | some x => rw [l] at found; simpa [eq_comm] using found
    have types : (bald_wasm_parse.bald_wasm_value_types.MAX_TYPES).val = 1000000 := by rw [bald_wasm_parse.bald_wasm_value_types.MAX_TYPES]; rfl
    have vn : v.val = n := vn
    refine Within.as ?_ ((Straight.pass rfl _).trans (Straight.pass rfl _))
    have test : core.ops.range.Range.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
        { start := 0#i64, «end» := core.convert.num.FromI64U32.from bald_wasm_parse.bald_wasm_value_types.MAX_TYPES } v = ok (decide (0 ≤ n ∧ n < 1000000)) := by
      have e : (core.convert.num.FromI64U32.from bald_wasm_parse.bald_wasm_value_types.MAX_TYPES).val = 1000000 := by
        simp [core.convert.num.FromI64U32.from,types]
      unfold core.ops.range.Range.contains
      by_cases low : 0 ≤ n
      · have a : core.cmp.PartialOrdI64.le 0#i64 v = ok true := by
          change ok (decide ((0 : Int) ≤ v.val)) = _
          rw [vn,decide_eq_true low]
        refine (Straight.pass a _).trans ?_
        simp only [Bool.not_true,Bool.false_eq_true,ite_false,low,true_and]
        change ok (decide (v.val < _)) = _
        rw [e,vn]
      · have a : core.cmp.PartialOrdI64.le 0#i64 v = ok false := by
          change ok (decide ((0 : Int) ≤ v.val)) = _
          rw [vn,decide_eq_false low]
        refine (Straight.pass a _).trans ?_
        simp [low]
    refine Within.as ?_ ((Straight.pass test _).trans (Straight.pass (not_ok _) _))
    by_cases good : 0 ≤ n ∧ n < 1000000
    · rw [decide_eq_true good]
      refine Within.as ?_ (ite_eq_right (by simp))
      obtain ⟨narrow,whole⟩ := prefix_narrow found good.1 (by omega)
      rw [List.length_drop] at whole
      obtain ⟨q,add,wadd,qv⟩ := Straight.plusSize r.pos h1.pos (by omega)
      have cast : (IScalar.hcast .U32 v).val = n.toNat := by
        rw [IScalar.hcast_val_eq,vn,Int.emod_eq_of_lt good.1 (by change n < 2^32; omega)]
      obtain ⟨m,add2,wadd2,mv⟩ := Straight.plus32 (IScalar.hcast .U32 v) 64#u32 (by
        have a : (64#u32).val = 64 := rfl
        have b : Std.U32.max = 4294967295 := by simp [Std.U32.max,Std.U32.numBits]
        rw [cast,a,b]; omega)
      have mv : m.val = n.toNat + 64 := by rw [mv,cast]; rfl
      obtain ⟨y,shl,wshl,yv⟩ := packs op m (by omega)
      have read := heap_of r narrow (.inl good.1)
      rw [← qv] at read
      refine (Within.yes (v := core.convert.num.FromU32U8.from op ||| y) read (packed_ref is (.inl good.1) (by rw [yv,mv]; push_cast; omega))).as ?_
      first
        | refine (Straight.pass add _).trans ?_
        | refine (Straight.pass (congrArg ok wadd) _).trans ?_
      refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
      first
        | refine (Straight.pass add2 _).trans ?_
        | refine (Straight.pass (congrArg ok wadd2) _).trans ?_
      first
        | refine (Straight.pass shl _).trans ?_
        | refine (Straight.pass (congrArg ok wshl) _).trans ?_
      exact (Straight.pass rfl _).trans rfl
    · rw [decide_eq_false good]
      refine Within.as ?_ (ite_eq_left rfl)
      refine Within.as (run := ok (.Err (),r)) Within.no ?_
      exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)

/-- The number of a type, or an abstract type. -/
theorem reference_reads (r : Reader) {op : Std.U8} (is : op.val = 0x63 ∨ op.val = 0x64) :
    Within r WasmLink.Tables.heap.get (Heap op) (bald_wasm_value_types.read_reference r op) := by
  have cap := r.bytes.property
  unfold bald_wasm_value_types.read_reference
  by_cases inside : r.pos.val < r.bytes.val.length
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok (some r.bytes.val[r.pos.val]) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,inside]
    refine Within.as ?_ ((Straight.pass get _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _)))
    dsimp only
    have cut := List.drop_eq_getElem_cons inside
    obtain ⟨q,add,wadd,qv⟩ := Straight.plusSize r.pos 1#usize (by change _ + 1 ≤ _; omega)
    have qv : q.val = r.pos.val + 1 := qv
    have long := long_reads r is r.bytes.val[r.pos.val] inside
    have wide := (r.bytes.val[r.pos.val]).hBounds
    generalize r.bytes.val[r.pos.val] = b at *
    have test : (if 105#u8 ≤ b then if b ≤ 116#u8 then ok true else ok false else ok false : Result Bool) = ok (decide (105 ≤ b.val ∧ b.val ≤ 116)) := by
      by_cases x : 105 ≤ b.val
      · rw [ite_eq_left (show 105#u8 ≤ b from x)]
        by_cases y : b.val ≤ 116
        · rw [ite_eq_left (show b ≤ 116#u8 from y),decide_eq_true ⟨x,y⟩]
        · rw [ite_eq_right (show ¬ b ≤ 116#u8 from y),decide_eq_false (fun h => y h.2)]
      · rw [ite_eq_right (show ¬ 105#u8 ≤ b from x),decide_eq_false (fun h => x h.1)]
    refine Within.as ?_ (Straight.pass test _)
    have byte (small : b.val < 128) : bald_binary_read.leadingSigned 33 (r.bytes.val.drop r.pos.val) =
        some (if b.val < 64 then (b.val : Int) else b.val - 128,1) := by
      rw [cut]
      simp only [bald_binary_read.leadingSigned,small,ite_true]
      exact ite_eq_left (by split <;> omega)
    by_cases abstract_ : 105 ≤ b.val ∧ b.val ≤ 116
    · rw [decide_eq_true abstract_]
      refine Within.as ?_ (ite_eq_left rfl)
      first
        | refine Within.as ?_ (Straight.pass add _)
        | refine Within.as ?_ (Straight.pass (congrArg ok wadd) _)
      have read := heap_of r (byte (by omega)) (by rw [ite_eq_right (by omega)]; omega)
      rw [ite_eq_right (by omega),← qv] at read
      by_cases null : op = 99#u8
      · refine (Within.yes (v := core.convert.num.FromU32U8.from b) read ?_).as ((ite_eq_left null).trans ((Straight.pass rfl _).trans rfl))
        have bv : (core.convert.num.FromU32U8.from b).val = b.val := core.convert.num.FromU32U8.from_val_eq b
        subst null
        unfold Heap Packed0
        have clear_ : (core.convert.num.FromU32U8.from b).val / 256 % 2 = 0 := by rw [bv]; omega
        rw [and_iff_left clear_]
        unfold value Packed
        rw [bv,Nat.mod_eq_of_lt (by omega)]
        obtain ⟨lo,hi⟩ := abstract_
        constructor
        · clear bv byte long read cut test
          generalize b.val = k at lo hi ⊢
          interval_cases k <;> rfl
        · omega
      · have op4 : op.val = 0x64 := is.resolve_left fun h => null (UScalar.eq_of_val_eq h)
        obtain ⟨z,less,wless,zv⟩ : ∃ z, b - 64#u8 = ok z ∧ Std.U8.wrapping_sub b 64#u8 = z ∧ z.val = b.val - 64 := by
          refine ⟨_,Straight.sub b 64#u8 (by change 64 ≤ b.val; omega),rfl,?_⟩
          change (b.bv - 64#8).toNat = _
          rw [BitVec.toNat_sub_of_le (by change 64 ≤ b.val; omega)]
          rfl
        have zv' : (core.convert.num.FromU32U8.from z).val = b.val - 64 := (core.convert.num.FromU32U8.from_val_eq z).trans zv
        obtain ⟨y,shl,wshl,yv⟩ := packs op (core.convert.num.FromU32U8.from z) (by omega)
        refine (Within.yes (v := core.convert.num.FromU32U8.from op ||| y) read
          (packed_ref is (.inr ⟨op4,by omega,by omega⟩) (by rw [yv,zv']; omega))).as ?_
        refine (ite_eq_right null).trans ((Straight.pass rfl _).trans ?_)
        first
          | refine (Straight.pass less _).trans ?_
          | refine (Straight.pass (congrArg ok wless) _).trans ?_
        refine (Straight.pass rfl _).trans ?_
        first
          | refine (Straight.pass shl _).trans ?_
          | refine (Straight.pass (congrArg ok wshl) _).trans ?_
        exact (Straight.pass rfl _).trans rfl
    · rw [decide_eq_false abstract_]
      refine Within.as ?_ (ite_eq_right (by simp))
      by_cases small : b.val < 64
      · refine Within.as ?_ (ite_eq_left (show b < 64#u8 from small))
        have read := heap_of r (byte (by omega)) (by rw [ite_eq_left small]; omega)
        rw [ite_eq_left small,← qv] at read
        have bv : (core.convert.num.FromU32U8.from b).val = b.val := core.convert.num.FromU32U8.from_val_eq b
        obtain ⟨m,add2,wadd2,mv⟩ := Straight.plus32 (core.convert.num.FromU32U8.from b) 64#u32 (by
          have a : (64#u32).val = 64 := rfl
          have b : Std.U32.max = 4294967295 := by simp [Std.U32.max,Std.U32.numBits]
          rw [bv,a,b]; omega)
        have mv : m.val = b.val + 64 := by rw [mv,bv]; rfl
        obtain ⟨y,shl,wshl,yv⟩ := packs op m (by omega)
        refine (Within.yes (v := core.convert.num.FromU32U8.from op ||| y) read (packed_ref is (.inl (by omega)) (by rw [yv,mv]; push_cast; ring))).as ?_
        first
          | refine (Straight.pass add _).trans ?_
          | refine (Straight.pass (congrArg ok wadd) _).trans ?_
        refine (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ?_)
        first
          | refine (Straight.pass add2 _).trans ?_
          | refine (Straight.pass (congrArg ok wadd2) _).trans ?_
        first
          | refine (Straight.pass shl _).trans ?_
          | refine (Straight.pass (congrArg ok wshl) _).trans ?_
        exact (Straight.pass rfl _).trans rfl
      · exact long.as (ite_eq_right (show ¬ b < 64#u8 from small))
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,inside]
    refine Within.as ?_ ((Straight.pass get _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _)))
    exact Within.no.as ((Straight.pass (passed ()) _).trans rfl)

theorem one_arm {k : Std.U8} (one : (123 ≤ k.val ∧ k.val ≤ 127) ∨ (105 ≤ k.val ∧ k.val ≤ 116)) {b : ByteArray} {p q : Nat}
    (h : Get.byte b p = .ok (raw k,q)) : WasmLink.Tables.valType.get b p = .ok (value (core.convert.num.FromU32U8.from k),q) := by
  refine WasmLink.Parse.get_bind.2 ⟨raw k,q,h,?_⟩
  clear h
  generalize same : k.val = n at one
  have number := literal same
  subst number
  clear same
  rcases one with ⟨lo,hi⟩ | ⟨lo,hi⟩ <;> interval_cases n <;> rfl

theorem ref_arm {k : Std.U8} (is : k.val = 0x63 ∨ k.val = 0x64) {b : ByteArray} {p q q' : Nat} {n : Int}
    (h : Get.byte b p = .ok (raw k,q)) (h' : WasmLink.Tables.heap.get b q = .ok (n,q')) :
    WasmLink.Tables.valType.get b p = .ok (.ref (k.val == 0x63) n,q') := by
  refine WasmLink.Parse.get_bind.2 ⟨raw k,q,h,?_⟩
  clear h
  rcases is with e | e <;> have number := literal e <;> subst number <;> exact WasmLink.Parse.get_bind.2 ⟨n,q',h',rfl⟩

/-- **A value type.** -/
theorem value_reads (r : Reader) : Within r WasmLink.Tables.valType.get (fun v w => value v = w ∧ Packed0 v) (bald_wasm_value_types.read_value r) := by
  unfold bald_wasm_value_types.read_value
  obtain ⟨x,run,⟨r1,b,same,read,k,rfl,is⟩ | ⟨-,e,s,rfl⟩⟩ := byte_reads r
  case inr => exact Within.no.as ((Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl)))
  refine Within.as ?_ ((Straight.pass run _).trans (Straight.pass rfl _))
  dsimp only
  subst is
  have err : bald_wasm_parse.bald_wasm_value_types.unsupported Std.U32 = ok (.Err ()) := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl)
  have kv : (core.convert.num.FromU32U8.from k).val = k.val := core.convert.num.FromU32U8.from_val_eq k
  have top : k.val < 256 := k.bv.isLt
  by_cases one : (123 ≤ k.val ∧ k.val ≤ 127) ∨ (105 ≤ k.val ∧ k.val ≤ 116)
  · refine Within.as (run := ok (.Ok (core.convert.num.FromU32U8.from k),r1)) ?_ ?_
    · exact ⟨_,rfl,fun v r' e => by cases e; exact ⟨same,_,one_arm one read,rfl,by unfold Packed0 Packed; rw [kv]; omega⟩⟩
    · repeat' split
      all_goals first
        | exact (Straight.pass rfl _).trans rfl
        | exfalso; scalar_tac
  · by_cases ref : k.val = 0x63 ∨ k.val = 0x64
    · refine Within.as (run := bald_wasm_value_types.read_reference r1 k) ?_ ?_
      · obtain ⟨x,run,h⟩ := reference_reads r1 ref
        refine ⟨x,run,fun v r' e => ?_⟩
        obtain ⟨same',n,read',is⟩ := h v r' e
        rw [input,same] at read'
        exact ⟨same'.trans same,_,ref_arm ref read read',is⟩
      · repeat' split
        all_goals first
          | rfl
          | exact absurd ref (by decide)
          | exact ref.elim (fun e => absurd (literal e) (by assumption)) (fun e => absurd (literal e) (by assumption))
          | exfalso; scalar_tac
    · refine Within.as (run := ok (.Err (),r1)) Within.no ?_
      repeat' split
      all_goals first
        | exact (Straight.pass err _).trans rfl
        | exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
        | exact absurd ref (by decide)
        | exfalso; scalar_tac

theorem value_meets (r : Reader) : Meets r WasmLink.Tables.valType.get (Gives fun v w => value v = w ∧ Packed0 v) Fails (bald_wasm_value_types.read_value r) :=
  (value_reads r).meets

#print axioms value_reads
end WasmParse
