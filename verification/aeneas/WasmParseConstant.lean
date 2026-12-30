import WasmParseSections
import WasmLinkParseExpr

/-! The first values of globals. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
open WasmLink.Parse (located located_ok)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-! ## Numbers of 33 bits -/

open bald_binary_read in
/-- A number of 33 bits takes five bytes too. -/
theorem narrow33 (l : List Std.U8) : leadingSigned 33 l = (leadingSigned 64 (l.take 5)).filter (fun x => decide (fitsSigned 33 x.1)) := by
  rw [leadingSigned_value 33 (by decide),leadingSigned_value 64 (by decide),List.findIdx_take,List.length_take]
  generalize l.findIdx (fun b => b.val < 128) = j
  by_cases c : j < l.length ∧ j < 5
  · rw [Nat.min_eq_right (by omega : j ≤ 5),List.take_take,Nat.min_eq_left (by omega : j+1 ≤ 5)]
    by_cases f : fitsSigned 33 (number true (l.take (j + 1)))
    · have wide : fitsSigned 64 (number true (l.take (j + 1))) := by unfold fitsSigned at f ⊢; omega
      rw [ite_eq_left ⟨c.1,by omega,f⟩,ite_eq_left ⟨by omega,by omega,wide⟩]; simp [Option.filter,f]
    · rw [ite_eq_right (fun h => f h.2.2)]
      split_ifs <;> simp [Option.filter,f]
  · rw [ite_eq_right (by omega),ite_eq_right (by omega)]; rfl

theorem signed_moves {bits : Nat} (pos : 0 < bits) {r : Reader} {h : Int} {q : Nat}
    (g : (Codec.signed bits).get (input r) r.pos.val = .ok (h,q)) : r.pos.val < q := by
  have : (CoreLink.getSigned bits (input r) r.pos.val).toOption = some (h,q) := by
    change CoreLink.getSigned bits (input r) r.pos.val = _ at g
    rw [g]; rfl
  rw [signed_option,bald_binary_read.leadingSigned_value bits pos] at this
  split at this
  · simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at this
    omega
  · cases this

/-- A signed number, after which the reader has moved. -/
theorem signed_meets {β : Type} {bits : Nat} (pos : 0 < bits) {r : Reader} {same : β → Int → Prop} {run : Result (Answer β × Reader)}
    (h : Meets r (Codec.signed bits).get (Gives same) Fails run) :
    Meets r (Codec.signed bits).get (fun x r' w => Gives same x r' w ∧ r.pos.val < r'.pos.val) Fails run :=
  h.weaken' fun w q read => ⟨w,read,fun _ _ at_ is => ⟨is,by rw [at_]; exact signed_moves pos read⟩⟩

private theorem miss_i33 {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.i33_multibyte.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.i33_multibyte.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

theorem i33_long_reads (r : Reader) : Reads r (Codec.signed 33).get SameI64 (bald_wasm_binary.binary.Reader.i33_multibyte r) := by
  obtain ⟨stop,s,is,cut,short⟩ := five_bytes r
  obtain ⟨x,q,run,found⟩ := signed_reference s r.pos
  have narrow : (CoreLink.getSigned 33 (input r) r.pos.val).toOption =
      ((CoreLink.getSigned 64 (bytes s.val) r.pos.val).toOption).filter (fun x => decide (bald_binary_read.fitsSigned 33 x.1)) := by
    rw [signed_option,bald_binary_read.reference_leadingSigned,narrow33,short]
    cases bald_binary_read.leadingSigned 64 ((r.bytes.val.drop r.pos.val).take 5) with
    | none => rfl
    | some y => by_cases f : bald_binary_read.fitsSigned 33 y.1 <;> simp only [Option.filter,Option.map_some,f,decide_true,decide_false,ite_true] <;> rfl
  unfold bald_wasm_binary.binary.Reader.i33_multibyte
  rw [found] at narrow
  simp only [lift,bind_ok,← is,cut,run]
  cases x with
  | Err e =>
    refine of_option (x := .Err ()) (q := q) ?_ narrow
    simp only [miss_i33,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok v =>
    have power : (1#i64 : Std.I64) <<< 32#i32 = ok 4294967296#i64 := (Straight.sal 1#i64 32#i32 (t := .I64) (by decide)).trans
      (congrArg ok (show (⟨(1#i64 : Std.I64).bv <<< (32#i32 : Std.I32).toNat⟩ : Std.I64) = 4294967296#i64 by decide +kernel))
    have least : -. (4294967296#i64 : Std.I64) = ok (-4294967296)#i64 := rfl
    have wpower : Std.I64.wrapping_shl 1#i64 (IScalar.hcast .U32 32#i32) = 4294967296#i64 := by decide +kernel
    have wleast : Std.I64.wrapping_neg 4294967296#i64 = (-4294967296)#i64 := by decide +kernel
    have least_ : ((-4294967296)#i64 : Std.I64).val = -4294967296 := by decide +kernel
    have most : (core.convert.num.FromI64U32.from core.num.U32.MAX : Std.I64).val = 4294967295 := by decide +kernel
    have test : ((decide ((-4294967296)#i64 ≤ v)) && decide (v ≤ core.convert.num.FromI64U32.from core.num.U32.MAX)) =
        decide (bald_binary_read.fitsSigned 33 v.val) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true,decide_eq_true_eq]
      change ((-4294967296)#i64 : Std.I64).val ≤ v.val ∧ v.val ≤ (core.convert.num.FromI64U32.from core.num.U32.MAX : Std.I64).val ↔ _
      rw [least_,most]
      unfold bald_binary_read.fitsSigned
      omega
    have inside : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdI64 core.cmp.PartialOrdI64 core.cmp.PartialOrdI64
        ⟨(-4294967296)#i64,core.convert.num.FromI64U32.from core.num.U32.MAX,false⟩ v = ok (decide (bald_binary_read.fitsSigned 33 v.val)) := by
      rw [← test]
      unfold core.ops.range.RangeInclusive.contains
      refine (Straight.pass (x := decide ((-4294967296)#i64 ≤ v)) rfl _).trans ?_
      cases decide ((-4294967296)#i64 ≤ v) <;> rfl
    by_cases fits : bald_binary_read.fitsSigned 33 v.val
    · refine of_option (x := .Ok v) (q := q) ?_ ⟨v.val,narrow.trans (by simp only [Option.filter,fits,decide_true,ite_true]),rfl⟩
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,power,least,wpower,wleast,core.ops.range.RangeInclusive.new,inside,fits,not_ok]
    · refine of_option (x := .Err ()) (q := q) ?_ (narrow.trans (by simp only [Option.filter,fits,decide_false,Bool.false_eq_true,ite_false]))
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,power,least,wpower,wleast,core.ops.range.RangeInclusive.new,inside,fits,not_ok]
      exact (Straight.pass rfl _).trans (Straight.pass rfl _)

theorem sign_byte (b : Std.U8) (small : b.val < 128) :
    (⟨(BitVec.ofNat 64 b.val <<< 57).sshiftRight 57⟩ : Std.I64).val = if b.val < 64 then (b.val : Int) else b.val - 128 := by
  have all : ∀ n : Fin 128, ((BitVec.ofNat 64 n.val <<< 57).sshiftRight 57).toInt = if n.val < 64 then (n.val : Int) else n.val - 128 := by decide +kernel
  exact all ⟨b.val,small⟩

theorem i33_reads (r : Reader) : Reads r (Codec.signed 33).get SameI64 (bald_wasm_binary.binary.Reader.i33 r) := by
  have cap := r.bytes.property
  unfold bald_wasm_binary.binary.Reader.i33
  by_cases h : r.pos.val < r.bytes.val.length
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok (some r.bytes.val[r.pos.val]) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    refine Does.as ?_ (Straight.pass get _)
    by_cases small : r.bytes.val[r.pos.val].val < 128
    · refine Does.as ?_ (ite_eq_left (show r.bytes.val[r.pos.val] < 128#u8 from small))
      obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos 1#usize (by change _ + 1 ≤ _; omega)
      have wide : I64.Insts.CoreConvertFromU8.from r.bytes.val[r.pos.val] = ok ⟨BitVec.ofNat 64 r.bytes.val[r.pos.val].val⟩ := by
        unfold I64.Insts.CoreConvertFromU8.from
        congr 2
        exact BitVec.eq_of_toNat_eq (by simp)
      have k (n : Nat) (e : n = 57) (x : BitVec 64) : x <<< n = x <<< 57 ∧ x.sshiftRight n = x.sshiftRight 57 := by subst e; exact ⟨rfl,rfl⟩
      have shl (x : Std.I64) : x <<< 57#i32 = ok ⟨x.bv <<< 57⟩ := (Straight.sal x 57#i32 (t := .I64) (by decide)).trans (congrArg (fun b => ok (⟨b⟩ : Std.I64)) (k _ (by decide) x.bv).1)
      have shr (x : Std.I64) : x >>> 57#i32 = ok ⟨x.bv.sshiftRight 57⟩ := (Straight.sar x 57#i32 (t := .I64) (by decide)).trans (congrArg (fun b => ok (⟨b⟩ : Std.I64)) (k _ (by decide) x.bv).2)
      have wshl (x : Std.I64) : Std.I64.wrapping_shl x (IScalar.hcast .U32 57#i32) = ⟨x.bv <<< 57⟩ := rfl
      have wshr (x : Std.I64) : Std.I64.wrapping_shr x (IScalar.hcast .U32 57#i32) = ⟨x.bv.sshiftRight 57⟩ := rfl
      refine of_option (x := .Ok ⟨(BitVec.ofNat 64 r.bytes.val[r.pos.val].val <<< 57).sshiftRight 57⟩) (q := q) ?_
        ⟨if r.bytes.val[r.pos.val].val < 64 then (r.bytes.val[r.pos.val].val : Int) else r.bytes.val[r.pos.val].val - 128,?_,sign_byte _ small⟩
      · simp only [wide,add,wadd,lift,bind_ok,bind_tc_ok,shl,shr,wshl,wshr]
      · change (CoreLink.getSigned 33 (input r) r.pos.val).toOption = _
        have found : bald_binary_read.leadingSigned 33 (r.bytes.val.drop r.pos.val) =
            some (if r.bytes.val[r.pos.val].val < 64 then (r.bytes.val[r.pos.val].val : Int) else r.bytes.val[r.pos.val].val - 128,1) := by
          rw [List.drop_eq_getElem_cons h]
          simp only [bald_binary_read.leadingSigned,small,ite_true]
          exact ite_eq_left (by split <;> omega)
        rw [signed_option,found,is]; rfl
    · refine Does.as ?_ (ite_eq_right (show ¬ r.bytes.val[r.pos.val] < 128#u8 from small))
      exact i33_long_reads r
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    exact Does.as (i33_long_reads r) (Straight.pass get _)

theorem signed33 {r : Reader} {h : Int} {q : Nat} (g : (Codec.signed 33).get (input r) r.pos.val = .ok (h,q)) :
    -2^32 ≤ h ∧ h < 2^32 ∧ r.pos.val < q := by
  have : (CoreLink.getSigned 33 (input r) r.pos.val).toOption = some (h,q) := by
    change CoreLink.getSigned 33 (input r) r.pos.val = _ at g
    rw [g]; rfl
  rw [signed_option,bald_binary_read.leadingSigned_value 33 (by decide)] at this
  split at this
  · rename_i c
    have fits := c.2.2
    unfold bald_binary_read.fitsSigned at fits
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    refine ⟨by simpa using fits.1,by simpa using fits.2,by omega⟩
  · cases this

theorem fixed_bytes {b : ByteArray} {n : Nat} (some_ : 0 < n) {p v q : Nat} (h : CoreLink.getFixed n b p = .ok (v,q)) :
    ∃ w, Get.bytes n b p = .ok (w,q) := by
  have : q = p+n ∧ (0 < n → q ≤ b.size) := by
    clear some_
    induction n generalizing p v with
    | zero => cases h; exact ⟨rfl,by omega⟩
    | succ n ih =>
      obtain ⟨c,r,one,h⟩ := WasmLink.Parse.get_bind.1 h
      obtain ⟨m,t,two,h⟩ := WasmLink.Parse.get_bind.1 h
      cases h
      obtain ⟨there,rfl⟩ := byte_there one
      have lt : p < b.size := by
        by_contra c
        rw [getElem?_neg b p c] at there; cases there
      have := ih two
      exact ⟨by omega,fun _ => by by_cases z : n = 0 <;> omega⟩
  obtain ⟨rfl,fits⟩ := this
  exact ⟨_,by unfold Get.bytes; exact ite_eq_left (fits some_)⟩

/-! ## Expressions -/

abbrev GlobalRef := bald_wasm_const_expr.global.GlobalRef
abbrev Globals := bald_wasm_const_expr.global.Globals

/-- The index of a type that no file has. Bald reads a negative number in five bytes as one, and refuses it later. -/
def Strange (l : List GlobalRef) : Prop := ∃ a ∈ l, a.kind = 6#u8 ∧ 2^31 ≤ a.index.val

/-- What an instruction between `p` and `q` adds to the indices. -/
def Adds (g : Globals) (p q : Nat) (c : WasmLink.Tables.Constant) (g' : Globals) : Prop :=
  p < q ∧ g'.start = g.start ∧ (g'.references.val = g.references.val ∧ c.names = none ∨
    ∃ a, g'.references.val = g.references.val ++ [a] ∧ (Strange [a] ∨
      c.names = some (a.kind.val,a.index.val) ∧ a.start.val = p+1-g.start.val ∧ a.end.val = q-g.start.val))

abbrev inst := bald_wasm_const_expr.global.Globals.Insts.Bald_wasm_const_exprInstructionSink

theorem adds_ok (g : Globals) (start stop : Std.Usize) (kind : bald_wasm_const_expr.Operand) (index : Std.U32) (a : g.start.val ≤ start.val) (b : g.start.val ≤ stop.val)
    (room : g.references.val.length < Std.Usize.max) : ∃ g' x, inst.reference g ⟨start,stop,kind,index⟩ = ok g' ∧ g'.start = g.start ∧
      g'.references.val = g.references.val ++ [x] ∧ bald_wasm_const_expr.Operand.code kind = ok x.kind ∧ x.index = index ∧
      x.start.val = start.val - g.start.val ∧ x.end.val = stop.val - g.start.val := by
  obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize start g.start a
  obtain ⟨j,sub',wsub',jv⟩ := Straight.minusSize stop g.start b
  obtain ⟨k,code⟩ : ∃ k, bald_wasm_const_expr.Operand.code kind = ok k := by cases kind <;> exact ⟨_,rfl⟩
  obtain ⟨v,push,is⟩ := pushes g.references ⟨i,j,k,index⟩ room
  refine ⟨{ g with references := v },_,?_,rfl,is,code,rfl,iv,jv⟩
  change bald_wasm_const_expr.global.Globals.Insts.Bald_wasm_const_exprInstructionSink.reference g _ = _
  unfold bald_wasm_const_expr.global.Globals.Insts.Bald_wasm_const_exprInstructionSink.reference
  simp only [lift,bind_ok,bind_tc_ok,sub,sub',wsub,wsub',code,push]

theorem reference_meets (r : Reader) (kind : bald_wasm_const_expr.Operand) : Meets r Codec.u32.get
    (fun x r' n => ∃ v, x = (.Ok ⟨r.pos,r'.pos,kind,v⟩,r') ∧ v.val = n ∧ r.pos.val ≤ r'.pos.val) Fails (bald_wasm_const_expr.instruction.reference r kind) := by
  unfold bald_wasm_const_expr.instruction.reference
  refine Meets.whole ?_
  intro w q read
  obtain ⟨n,q',first,rest⟩ := WasmLink.Parse.get_bind.1 read
  cases rest
  have moves := WasmLink.Parse.unsigned_moves 32 first
  obtain ⟨x,run,⟨r',same,at_,v,rfl,is⟩ | ⟨e,s,rfl⟩⟩ := (u32_reads r).meets w q first
  · exact ⟨_,(Straight.pass run _).trans (Straight.pass rfl _),.inl ⟨r',same,at_,v,rfl,is,by omega⟩⟩
  · exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (Straight.pass (passed e) _)),.inr ⟨_,_,rfl⟩⟩

abbrev turn_ (r : Reader) (g : Globals) := bald_wasm_const_expr.instruction.read_loop.body true inst true r g

/-- `Meets` for one instruction, which begins at `p`. -/
abbrev Turns (p : Nat) (g : Globals) (r : Reader) (get_ : Get WasmLink.Tables.Constant)
    (run : Result (ControlFlow (Reader × Globals) (Answer Unit × Reader × Globals))) : Prop :=
  Meets r get_ (fun x r' c => ∃ g', x = ControlFlow.cont (r',g') ∧ Adds g p r'.pos.val c g') (fun x => ∃ y, x = ControlFlow.done y ∧ Fails y) run

theorem Turns.plain {p : Nat} {g : Globals} {r : Reader} {c : WasmLink.Tables.Constant} (h : c.names = none) (moved : p < r.pos.val) :
    Turns p g r (Pure.pure c) (ok (.cont (r,g))) := Meets.pure ⟨g,rfl,moved,rfl,.inl ⟨rfl,h⟩⟩

theorem opcode_meets (r : Reader) : Meets r Get.byte
    (fun x r' w => ∃ op, x = (.Ok op,r') ∧ raw op = w ∧ r'.pos.val = r.pos.val+1 ∧ (input r)[r.pos.val]? = some w) Fails
    (bald_wasm_binary.binary.Reader.byte r) := by
  intro w q read
  obtain ⟨there,rfl⟩ := byte_there read
  obtain ⟨x,run,⟨r',same,at_,op,rfl,is⟩ | no⟩ := (byte_reads r).meets w _ read
  · exact ⟨_,run,.inl ⟨r',same,at_,op,rfl,is,at_,there⟩⟩
  · exact ⟨_,run,.inr no⟩

theorem low_half (h : Std.I64) (pos : 0 ≤ h.val) (small : h.val < 2^32) : (IScalar.hcast .U32 h : Std.U32).val = h.val.toNat := by
  rw [IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt pos (by simpa using small)]

theorem wrapped (v : Std.I64) (neg : v.val < 0) (big : -2^32 ≤ v.val) :
    (core.convert.num.FromI64U32.from (IScalar.hcast .U32 v) : Std.I64).val = v.val + 2^32 := by
  rw [core.convert.num.FromI64U32.from_val_eq,IScalar.hcast_val_eq]
  simp only [UScalarTy.numBits]
  omega

theorem long_meets (r : Reader) : Meets r (Codec.signed 33).get
    (fun x r' h => ∃ v, x = (.Ok v,r') ∧ v.val = h ∧ -2^32 ≤ h ∧ h < 2^32 ∧ r.pos.val < r'.pos.val) Fails (bald_wasm_binary.binary.Reader.i33 r) := by
  intro w q read
  obtain ⟨lo,hi,moved⟩ := signed33 read
  obtain ⟨x,run,⟨r',same,at_,v,rfl,is⟩ | no⟩ := (i33_reads r).meets w q read
  · exact ⟨_,run,.inl ⟨r',same,at_,v,rfl,is,lo,hi,by omega⟩⟩
  · exact ⟨_,run,.inr no⟩

theorem turn_meets (r : Reader) (g : Globals) (base : g.start.val ≤ r.pos.val) (room : g.references.val.length < Std.Usize.max)
    (going : (input r)[r.pos.val]? ≠ some 0x0b) : Turns r.pos.val g r WasmLink.Tables.constant.get (turn_ r g) := by
  unfold turn_ bald_wasm_const_expr.instruction.read_loop.body
  change Turns _ _ _ (Get.byte >>= fun t => (WasmLink.Tables.constantArm t).get) _
  refine Meets.then (opcode_meets r) ?_ (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
  rintro _ r1 _ same ⟨op,rfl,rfl,at1,there⟩
  have ne : op ≠ 11#u8 := by rintro rfl; exact going there
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  refine Meets.as ?_ (Straight.pass (x := (r1,true)) rfl _)
  refine Meets.as ?_ (Straight.pass (not_ok _) _)
  refine Meets.as ?_ (Straight.pass (x := g) rfl _)
  by_cases c1 : op = 65#u8
  · subst c1
    change Turns _ _ _ ((Codec.signed 32).get >>= fun n => Pure.pure (WasmLink.Tables.Constant.i32 n)) _
    refine Meets.then (signed_meets (by decide) (i32_reads r1).meets) ?_
      (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨⟨v,rfl,is2⟩,moved⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    exact (Turns.plain rfl (by omega)).as (Straight.pass (x := g) rfl _)
  by_cases c2 : op = 66#u8
  · subst c2
    change Turns _ _ _ ((Codec.signed 64).get >>= fun n => Pure.pure (WasmLink.Tables.Constant.i64 n)) _
    refine Meets.then (signed_meets (by decide) (i64_reads r1).meets) ?_
      (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨⟨v,rfl,is2⟩,moved⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    exact (Turns.plain rfl (by omega)).as (Straight.pass (x := g) rfl _)
  have take (n : Std.Usize) (pos : 0 < n.val) : Meets r1 (Codec.fixed n.val).get (fun x r' _ => (∃ v, x = (.Ok v,r') ∧ True) ∧ r1.pos.val < r'.pos.val) Fails
      (bald_wasm_binary.binary.Reader.take r1 n) :=
    (take_reads r1 n).meets.weaken' fun w q read => by
      obtain ⟨v,h⟩ := fixed_bytes pos read
      exact ⟨v,h,fun _ _ at_ ⟨x,e,_⟩ => ⟨⟨x,e,trivial⟩,by rw [at_,bytes_moves h]; omega⟩⟩
  by_cases c3 : op = 67#u8
  · subst c3
    change Turns _ _ _ ((Codec.fixed 4).get >>= fun n => Pure.pure (WasmLink.Tables.Constant.f32 n)) _
    refine Meets.then (take 4#usize (by decide)) ?_
      (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨⟨v,rfl,is2⟩,moved⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    exact (Turns.plain rfl (by omega)).as (Straight.pass (x := g) rfl _)
  by_cases c4 : op = 68#u8
  · subst c4
    change Turns _ _ _ ((Codec.fixed 8).get >>= fun n => Pure.pure (WasmLink.Tables.Constant.f64 n)) _
    refine Meets.then (take 8#usize (by decide)) ?_
      (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨⟨v,rfl,is2⟩,moved⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    exact (Turns.plain rfl (by omega)).as (Straight.pass (x := g) rfl _)
  by_cases c5 : op = 253#u8
  · subst c5
    exact Meets.stop ⟨_,(ite_eq_left rfl).trans ((ite_eq_left rfl).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _)))),_,rfl,_,_,rfl⟩
  have named (kind : bald_wasm_const_expr.Operand) (k : Nat) (code : ∀ x, bald_wasm_const_expr.Operand.code kind = ok x → x.val = k)
      (make : Nat → WasmLink.Tables.Constant) (names : ∀ n, (make n).names = some (k,n)) :
      Turns r.pos.val g r1 (Codec.u32.get >>= fun n => Pure.pure (make n)) (do
        let (r1,reader3) ← bald_wasm_const_expr.instruction.reference r1 kind
        let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 =>
          let sink2 ← inst.reference g val1
          ok (ControlFlow.cont (reader3,sink2))
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r2 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame anyhow.Error) residual
          ok (ControlFlow.done (r2,reader3,g))) := by
    refine Meets.then (reference_meets r1 kind) ?_ (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨v,rfl,rfl,le⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    obtain ⟨g',x,add,start,is,c,i,a,b⟩ := adds_ok g r1.pos r2.pos kind v (by omega) (by omega) room
    refine (Meets.pure ?_).as (Straight.pass add _)
    exact ⟨g',rfl,by omega,start,.inr ⟨x,is,.inr ⟨by rw [names,code _ c,i],by omega,b⟩⟩⟩
  by_cases c6 : op = 35#u8
  · subst c6
    exact (named .Global 2 (by intro x h; simp only [bald_wasm_const_expr.Operand.code,ok.injEq] at h; rw [← h]; rfl) .global (fun _ => rfl)).as (Straight.pass rfl _)
  by_cases c7 : op = 210#u8
  · subst c7
    exact (named .Function 0 (by intro x h; simp only [bald_wasm_const_expr.Operand.code,ok.injEq] at h; rw [← h]; rfl) .refFunc (fun _ => rfl)).as (Straight.pass rfl _)
  by_cases c8 : op = 208#u8
  · subst c8
    change Turns _ _ _ (((Codec.signed 33).get >>= fun h => Get.check (0 ≤ h || (-23 ≤ h && h ≤ -12)) "unknown heap type" >>= fun _ => Pure.pure h) >>=
      fun h => Pure.pure (WasmLink.Tables.Constant.refNull h)) _
    rw [get_assoc]
    refine Meets.as ?_ (ite_eq_left rfl)
    refine Meets.then (g := (Codec.signed 33).get) (long_meets r1) ?_
      (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r2 _ same2 ⟨v,rfl,rfl,lo,hi,moved⟩
    rw [get_assoc]
    refine Meets.check fun known => ?_
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    obtain ⟨i,sub,wsub,iv⟩ := Straight.minusSize r2.pos r1.pos (by omega)
    first
      | refine Meets.as ?_ (Straight.pass sub _)
      | refine Meets.as ?_ (Straight.pass (congrArg ok wsub) _)
    have type_ (h : Std.I64) (pos : 0 ≤ h.val) (small : h.val < 2^32) (fits : h.val = v.val ∨ 2^31 ≤ h.val) :
        Turns r.pos.val g r2 (Pure.pure (WasmLink.Tables.Constant.refNull v.val)) (do
          let i1 ← lift (IScalar.hcast .U32 h)
          let sink2 ← inst.reference g ⟨r1.pos,r2.pos,.SignedHeapType,i1⟩
          ok (ControlFlow.cont (r2,sink2))) := by
      refine Meets.as ?_ (Straight.pass rfl _)
      have index : (IScalar.hcast .U32 h : Std.U32).val = h.val.toNat := low_half h pos small
      obtain ⟨g',x,add,start,is,c,i,a,b⟩ := adds_ok g r1.pos r2.pos .SignedHeapType (IScalar.hcast .U32 h) (by omega) (by omega) room
      have six : x.kind = 6#u8 := by simp only [bald_wasm_const_expr.Operand.code,ok.injEq] at c; exact c.symm
      refine (Meets.pure ?_).as (Straight.pass add _)
      refine ⟨g',rfl,by omega,start,.inr ⟨x,is,?_⟩⟩
      rcases fits with e | big
      · exact .inr ⟨by rw [six,i,index,← e]; exact ite_eq_left pos,by omega,b⟩
      · exact .inl ⟨x,by simp,six,by rw [i,index]; omega⟩
    by_cases odd : i = 5#usize ∧ v < 0#i64
    · have heap : (if i = 5#usize then if v < 0#i64 then do
          let i1 ← lift (IScalar.hcast .U32 v)
          ok (core.convert.num.FromI64U32.from i1)
        else ok v else ok v) = ok (core.convert.num.FromI64U32.from (IScalar.hcast .U32 v)) := by
        rw [ite_eq_left odd.1,ite_eq_left odd.2]; exact Straight.pass rfl _
      refine Meets.as ?_ (Straight.pass heap _)
      have neg : v.val < 0 := odd.2
      have least : -23 ≤ v.val := by simp at known; omega
      have wide : (core.convert.num.FromI64U32.from (IScalar.hcast .U32 v) : Std.I64).val = v.val + 2^32 := wrapped v neg (by omega)
      refine Meets.as ?_ (ite_eq_right (show ¬ (core.convert.num.FromI64U32.from (IScalar.hcast .U32 v) : Std.I64) < 0#i64 from
        fun h => by have h : (core.convert.num.FromI64U32.from (IScalar.hcast .U32 v) : Std.I64).val < 0 := h; omega))
      exact type_ _ (by omega) (by omega) (.inr (by omega))
    · have heap : (if i = 5#usize then if v < 0#i64 then do
          let i1 ← lift (IScalar.hcast .U32 v)
          ok (core.convert.num.FromI64U32.from i1)
        else ok v else ok v) = ok v := by
        by_cases a : i = 5#usize
        · rw [ite_eq_left a,ite_eq_right (fun b => odd ⟨a,b⟩)]
        · rw [ite_eq_right a]
      refine Meets.as ?_ (Straight.pass heap _)
      by_cases neg : v < 0#i64
      · refine Meets.as ?_ (ite_eq_left neg)
        have neg : v.val < 0 := neg
        have none_ : (WasmLink.Tables.Constant.refNull v.val).names = none := ite_eq_right (by omega)
        exact (Turns.plain none_ (by omega)).as (Straight.pass (x := g) rfl _)
      · refine Meets.as ?_ (ite_eq_right neg)
        have neg : ¬ v.val < 0 := neg
        exact type_ v (by omega) hi (.inl rfl)
  by_cases c9 : op = 251#u8
  · subst c9
    exact Meets.fail
  have arm : WasmLink.Tables.constantArm (raw op) = if (0x6a ≤ raw op ∧ raw op ≤ 0x6c) ∨ (0x7c ≤ raw op ∧ raw op ≤ 0x7e) then .const (.arithmetic (raw op))
      else .none "unsupported constant instruction" := by
    have other (k : Std.U8) (h : op ≠ k) : raw op ≠ raw k := fun e => h (raw_inj e)
    unfold WasmLink.Tables.constantArm
    split
    · rename_i e; exact absurd e (other _ c1)
    · rename_i e; exact absurd e (other _ c2)
    · rename_i e; exact absurd e (other _ c3)
    · rename_i e; exact absurd e (other _ c4)
    · rename_i e; exact absurd e (other _ c5)
    · rename_i e; exact absurd e (other _ c6)
    · rename_i e; exact absurd e (other _ c8)
    · rename_i e; exact absurd e (other _ c7)
    · rfl
  rw [arm]
  split
  · rename_i inside
    simp only [UInt8.le_iff_toNat_le,byte_val] at inside
    have inside : 106 ≤ op.val ∧ op.val ≤ 108 ∨ 124 ≤ op.val ∧ op.val ≤ 126 := inside
    have more : Turns r.pos.val g r1 (Pure.pure (WasmLink.Tables.Constant.arithmetic (raw op))) (ok (.cont (r1,g))) := .plain rfl (by omega)
    change Turns _ _ _ (Pure.pure (WasmLink.Tables.Constant.arithmetic (raw op))) _
    have run : ∀ {A B : Result (ControlFlow (Reader × Globals) (Answer Unit × Reader × Globals))},
        (if 106#u8 ≤ op then if op ≤ 108#u8 then ok (.cont (r1,g)) else if 124#u8 ≤ op then if op ≤ 126#u8 then ok (.cont (r1,g)) else A else B
          else if 124#u8 ≤ op then if op ≤ 126#u8 then ok (.cont (r1,g)) else A else B) = ok (.cont (r1,g)) := by
      intro A B
      rcases inside with h | h
      · rw [ite_eq_left (show 106#u8 ≤ op from h.1),ite_eq_left (show op ≤ 108#u8 from h.2)]
      · rw [ite_eq_left (show 106#u8 ≤ op by change 106 ≤ op.val; omega),ite_eq_right (show ¬ op ≤ 108#u8 by change ¬ op.val ≤ 108; omega),
          ite_eq_left (show 124#u8 ≤ op from h.1),ite_eq_left (show op ≤ 126#u8 from h.2)]
    refine more.as ?_
    split
    · exact absurd rfl ne
    · exact absurd rfl c1
    · exact absurd rfl c2
    · exact absurd rfl c3
    · exact absurd rfl c4
    · exact absurd rfl c5
    · exact absurd rfl c6
    · exact absurd rfl c7
    · exact absurd rfl c8
    · exact absurd rfl c9
    · exact run
  · exact Meets.fail

def Refers (a : GlobalRef) (m : WasmLink.Parse.Mention) : Prop :=
  a.start.val = m.start ∧ a.end.val = m.stop ∧ a.kind.val = m.kind ∧ a.index.val = m.index

/-- Bald has the indices of an expression, or one that no file has. -/
def Noted (l : List GlobalRef) (ms : List WasmLink.Parse.Mention) : Prop := Strange l ∨ List.Forall₂ Refers l ms

theorem Strange.more {l m : List GlobalRef} (h : Strange l ∨ Strange m) : Strange (l ++ m) := by
  rcases h with ⟨a,mem,is⟩ | ⟨a,mem,is⟩
  · exact ⟨a,List.mem_append_left _ mem,is⟩
  · exact ⟨a,List.mem_append_right _ mem,is⟩

theorem loop_noted (n : Nat) : ∀ (r : Reader) (g : Globals) (found : List WasmLink.Parse.Mention), g.start.val ≤ r.pos.val →
    g.references.val.length ≤ r.pos.val → Noted g.references.val found.reverse →
    Meets r (WasmLink.Parse.getMentions g.start.val n found)
      (fun x r' ms => ∃ g', x = (.Ok (),r',g') ∧ r.pos.val < r'.pos.val ∧ r'.pos.val ≤ r.bytes.val.length ∧ Noted g'.references.val ms) Fails (bald_wasm_const_expr.instruction.read_loop true inst r true g) := by
  induction n with
  | zero => intro r g found _ _ _; exact Meets.fail
  | succ n ih =>
    intro r g found base few noted w q read
    have room := r.bytes.property
    unfold bald_wasm_const_expr.instruction.read_loop
    rw [loop.eq_def]
    by_cases last : (input r)[r.pos.val]? = some 0x0b
    · unfold WasmLink.Parse.getMentions at read
      rw [ite_eq_left last] at read
      cases read
      have lt : r.pos.val < (input r).size := Decidable.byContradiction fun c => by rw [getElem?_neg (input r) r.pos.val c] at last; cases last
      have one : Get.byte (input r) r.pos.val = .ok (0x0b,r.pos.val+1) := by
        rw [getElem?_pos (input r) r.pos.val lt] at last
        simp only [Get.byte,lt,↓reduceDIte,Option.some.inj last]
      obtain ⟨x,run,⟨r1,same,_,op,rfl,is,at1,-⟩ | ⟨e,s,rfl⟩⟩ := opcode_meets r _ _ one
      · obtain rfl : op = 11#u8 := raw_inj is
        have step : bald_wasm_const_expr.instruction.read_loop.body true inst true r g = ok (.done (.Ok (),r1,g)) := by
          unfold bald_wasm_const_expr.instruction.read_loop.body
          refine (Straight.pass run _).trans ((Straight.pass rfl _).trans ?_)
          exact (Straight.pass (x := (r1,true)) rfl _).trans ((Straight.pass (not_ok _) _).trans (Straight.pass (x := g) rfl _))
        exact ⟨_,Straight.pass step _,.inl ⟨r1,same,at1,g,rfl,by omega,by rw [size_input] at lt; omega,noted⟩⟩
      · have step : bald_wasm_const_expr.instruction.read_loop.body true inst true r g = ok (.done (.Err e,s,g)) := by
          unfold bald_wasm_const_expr.instruction.read_loop.body
          exact (Straight.pass run _).trans ((Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl))
        exact ⟨_,Straight.pass step _,.inr ⟨_,_,rfl⟩⟩
    · obtain ⟨c,p,one,rest⟩ := WasmLink.Parse.getMentions_step last read
      have lt : r.pos.val < (input r).size := Decidable.byContradiction fun e => by
        simp [WasmLink.Tables.constant,Codec.choice,Codec.byte,Get.byte,Bind.bind,e] at one
      rw [size_input] at lt
      obtain ⟨x,run,⟨r',same,at_,g',rfl,moved,start,adds⟩ | ⟨y,rfl,no⟩⟩ := turn_meets r g base (by omega) last c p one
      · have more : g'.references.val.length ≤ r'.pos.val ∧ Noted g'.references.val
            (match c.names with | some (k,i) => (⟨r.pos.val+1-g.start.val,p-g.start.val,k,i⟩ : WasmLink.Parse.Mention) :: found | none => found).reverse := by
          rcases adds with ⟨e,none_⟩ | ⟨a,e,is⟩
          · rw [e,none_]; exact ⟨by omega,noted⟩
          · rw [e]
            refine ⟨by simp; omega,?_⟩
            rcases is with odd | ⟨names,s,t⟩
            · exact .inl (.more (.inr odd))
            · rw [names]
              simp only [List.reverse_cons]
              rcases noted with odd | all
              · exact .inl (.more (.inl odd))
              · exact .inr (List.rel_append all (.cons ⟨s,by rw [t,at_],rfl,rfl⟩ .nil))
        have := ih r' g' _ (by rw [start]; omega) more.1 more.2 w q (by rw [input,same,at_,start]; exact rest)
        obtain ⟨y,run',good | no⟩ := this
        · obtain ⟨r2,same2,at2,g2,rfl,on,inside,is⟩ := good
          exact ⟨_,(Straight.pass run _).trans run',.inl ⟨r2,same2.trans same,at2,g2,rfl,by omega,by rw [← same]; exact inside,is⟩⟩
        · exact ⟨y,(Straight.pass run _).trans run',.inr no⟩
      · exact ⟨_,Straight.pass run _,.inr no⟩

/-- An expression as Bald keeps it: the indices in `bytes`, which are the whole expression. -/
def Indexed (l : List GlobalRef) (e : ByteArray) : Prop := ∀ n ms q, WasmLink.Parse.getMentions 0 n [] e 0 = .ok (ms,q) → Noted l ms

/-- Bald reads the expression that the Lean linker reads, with the indices in it. -/
theorem expression_meets (r : Reader) : Meets r WasmLink.Tables.expr.get
    (fun x r' e => ∃ v, x = (.Ok v,r') ∧ Indexed v.val e ∧ r.pos.val < r'.pos.val ∧ r'.pos.val ≤ r.bytes.val.length ∧
      e = (input r).extract r.pos.val r'.pos.val) Fails (bald_wasm_const_expr.global.read r) := by
  intro w q read
  change (match WasmLink.Tables.constants.get (input r) r.pos.val with
    | Except.ok (_,q) => Except.ok ((input r).extract r.pos.val q,q) | Except.error e => Except.error e) = _ at read
  cases got : WasmLink.Tables.constants.get (input r) r.pos.val with
  | error => rw [got] at read; cases read
  | ok x =>
    obtain ⟨is,q'⟩ := x
    rw [got] at read
    cases read
    obtain ⟨ms,found⟩ := WasmLink.Parse.mentions_of (base := r.pos.val) (ms := []) _ got
    unfold bald_wasm_const_expr.global.read
    obtain ⟨x,run,⟨r',same,at_,g,rfl,on,inside,noted⟩ | ⟨e,s,rfl⟩⟩ :=
      loop_noted _ r ⟨r.pos,alloc.vec.Vec.new _⟩ [] (Nat.le_refl _) (by simp) (.inr .nil) ms q found
    · refine ⟨_,(Straight.pass run _).trans (Straight.pass rfl _),.inl ⟨r',same,at_,g.references,rfl,?_,on,inside,by rw [at_]⟩⟩
      intro n ms' q' again
      have stands := WasmLink.Parse.stands_extract (b := input r) (Nat.le_of_lt (at_ ▸ on)) (by rw [size_input,← at_]; exact inside)
      have := WasmLink.Parse.mentions_local stands n _ again (by simpa using found)
      exact this ▸ noted
    · exact ⟨_,(Straight.pass run _).trans ((Straight.pass rfl _).trans (Straight.pass (passed e) _)),.inr ⟨_,_,rfl⟩⟩

/-! ## Globals -/

/-- The type, first value and indices of each global. -/
structure GlobalsHeld (o : bald_wasm_object_sections.Globals) (ws : List (Nat × WasmLink.Global)) : Prop where
  types : List.Forall₂ (fun t w => WasmValues.global t = w.2.type) o.types.val ws
  indices : List.Forall₂ (fun l w => Indexed l.val w.2.init) o.references.val ws
  chunks : List.Forall₂ (fun c w => Fresh c w.1 w.2.init) o.chunks.val ws

theorem global_split {b : ByteArray} {p q : Nat} {w : Nat × WasmLink.Global} (h : located WasmLink.Tables.globalEntry.get (·.init) b p = .ok (w,q)) :
    (WasmLink.Tables.globalType.get >>= fun t => WasmLink.Tables.expr.get >>= fun e => (Pure.pure (t,e) : Get _)) b p = .ok ((w.2.type,w.2.init),q) ∧
      w.1 = q-w.2.init.size := by
  obtain ⟨start,g⟩ := w
  obtain ⟨read,rfl⟩ := located_ok h
  refine ⟨?_,rfl⟩
  obtain ⟨v,q1,h1,h2⟩ := WasmLink.Parse.get_bind.1 read
  cases h2
  exact h1

theorem globals_read (r : Reader) (short : r.bytes.val.length < 2^32) :
    Meets r (WasmLink.vec (located WasmLink.Tables.globalEntry.get (·.init))) (Gives fun o ws => GlobalsHeld o ws.toList) Fails
      (bald_wasm_object_sections.globals r) := by
  unfold bald_wasm_object_sections.globals
  refine Meets.bind (g := Codec.u32.get) (f := fun n => (located WasmLink.Tables.globalEntry.get (·.init)).many n #[]) (u32_reads r).meets ?_ (by quits)
  intro n r1 _ same rfl
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  have empty : bald_wasm_object_sections.Globals.Insts.CoreDefaultDefault.default = ok ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans (Straight.pass rfl _))
  refine Meets.as ?_ (Straight.pass empty _)
  have run := loop_meets (g := located WasmLink.Tables.globalEntry.get (·.init))
    (step := fun (iter1,s1,v3,v4,v5) => bald_wasm_object_sections.globals_loop.body iter1 s1 v3 v4 v5)
    (st := fun (lo : Std.U32) (r : Reader) (o : bald_wasm_object_sections.Globals) =>
      ((⟨lo,n⟩ : core.ops.range.Range Std.U32),r,o.types,o.references,o.chunks))
    (fun x => x.val) n.val (fun o r => ((.Ok o,r) : Answer bald_wasm_object_sections.Globals × Reader))
    (fun found o r' => GlobalsHeld o found ∧ r'.bytes = r1.bytes) (bad := Fails) ?_ ?_ n.val 0#u32 #[]
    ⟨alloc.vec.Vec.new _,alloc.vec.Vec.new _,alloc.vec.Vec.new _⟩ r1 (by simp) (by simp) ⟨⟨by simp,by simp,by simp⟩,rfl⟩
  · intro w q read
    obtain ⟨x,run,⟨r',e1,e2,o,rfl,-,held,-⟩ | no⟩ := run w q read
    · exact ⟨_,run,.inl ⟨r',e1,e2,o,rfl,held⟩⟩
    · exact ⟨_,run,.inr no⟩
  · intro lo found o r2 lt len ⟨held,same'⟩
    obtain ⟨j,next,jv⟩ := next32_some lo n lt
    have few := small32 n
    beta_reduce
    unfold bald_wasm_object_sections.globals_loop.body
    refine Meets.as ?_ (Straight.pass next _)
    refine Meets.weaken' (g := do
      let t ← WasmLink.Tables.globalType.get
      let e ← WasmLink.Tables.expr.get
      return (t,e)) (good := fun x r' w => ∃ j s', x = ControlFlow.cont ((⟨j,n⟩ : core.ops.range.Range Std.U32),r',s'.types,s'.references,s'.chunks) ∧ j.val = lo.val+1 ∧
        GlobalsHeld s' (found ++ [(r'.pos.val-w.2.size,⟨w.1,w.2⟩)]) ∧ r'.bytes = r1.bytes) ?_ (fun w q h => by
          obtain ⟨h1,h2⟩ := global_split h
          refine ⟨_,h1,fun x r' at_ ⟨j,s',e,jv,held,same⟩ => ⟨j,s',e,jv,?_,same⟩⟩
          rw [at_,← h2] at held; exact held)
    gets (global_meets r2) with t r3 wt same3 ist
    have l1 := held.types.length_eq
    have l2 := held.indices.length_eq
    have l3 := held.chunks.length_eq
    obtain ⟨v1,p1,h1⟩ := pushes o.types t (by omega)
    refine Meets.as ?_ (Straight.pass p1 _)
    refine Meets.then (expression_meets r3) ?_ (by rintro _ ⟨e,s,rfl⟩; exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (passed e) _).trans rfl),_,rfl,_,_,rfl⟩)
    rintro _ r4 e same4 ⟨l,rfl,indexed,on,inside,rfl⟩
    refine Meets.as ?_ (Straight.pass rfl _)
    dsimp only
    obtain ⟨v2,p2,h2⟩ := pushes o.references l (by omega)
    refine Meets.as ?_ (Straight.pass p2 _)
    obtain ⟨s,cut,is⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) r4.bytes ⟨r3.pos,r4.pos⟩ = ok s ∧
        s.val = (r3.bytes.val.take r4.pos.val).drop r3.pos.val := by
      obtain ⟨s,run,is,-⟩ := Straight.result (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨r3.pos,r4.pos⟩ r4.bytes
        (Nat.le_of_lt on) (by rw [same4]; exact inside))
      exact ⟨s,run,by rw [is,same4]; simp [List.slice,List.drop_take]⟩
    refine Meets.as ?_ (Straight.pass cut _)
    refine Meets.as ?_ (Straight.pass rfl _)
    have made : bald_wasm_object.object.Chunk.new s (UScalar.cast .U32 r3.pos) =
        ok ⟨s,UScalar.cast .U32 r3.pos,0#u8,false,{ start := 0#usize, «end» := 0#usize },false,false,false⟩ := Straight.pass rfl _
    refine Meets.as ?_ (Straight.pass made _)
    obtain ⟨v3,p3,h3⟩ := pushes o.chunks ⟨s,UScalar.cast .U32 r3.pos,0#u8,false,{ start := 0#usize, «end» := 0#usize },false,false,false⟩ (by omega)
    refine (Meets.pure ?_).as (Straight.pass p3 _)
    have size : ((input r3).extract r3.pos.val r4.pos.val).size = r4.pos.val-r3.pos.val := by rw [ByteArray.size_extract,size_input]; omega
    have at_ : (UScalar.cast .U32 r3.pos).val = r3.pos.val := u32_cast _ (by rw [same3,same',same] at inside; omega)
    refine ⟨j,⟨v1,v2,v3⟩,rfl,jv,⟨?_,?_,?_⟩,by rw [same4,same3,same']⟩
    · simp only [h1]; exact List.rel_append held.types (.cons ist .nil)
    · simp only [h2]; exact List.rel_append held.indices (.cons indexed .nil)
    · simp only [h3]
      refine List.rel_append held.chunks (.cons ⟨rfl,?_,?_⟩ .nil)
      · simp only [size,at_]; omega
      · rw [is,input,extract_bytes]
  · intro lo o r h
    beta_reduce
    unfold bald_wasm_object_sections.globals_loop.body
    exact Straight.pass (next32_none lo n h) _

#print axioms globals_read
end WasmParse
