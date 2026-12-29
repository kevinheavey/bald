import WasmParseNumber
import WasmLinkParse

/-! Bald's reader of bytes reads what the plain readers of the Lean linker read, or refuses as they do. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

abbrev Reader := bald_wasm_binary.binary.Reader
abbrev Answer (α : Type) := core.result.Result α anyhow.Error

/-- What a reader has to read. -/
def input (r : Reader) : ByteArray := bytes r.bytes.val

/-- `run` returns, and does from `r` on what the plain reader `g` does: it accepts the same, and then `good` holds for what it
returned, the reader after it and the value of `g`. Otherwise `bad` holds for what it returned. -/
def Does {α ρ : Type} (r : Reader) (g : Get α) (good : ρ → Reader → α → Prop) (bad : ρ → Prop) (run : Result ρ) : Prop :=
  ∃ x, run = ok x ∧ ((∃ r' w, r'.bytes = r.bytes ∧ g (input r) r.pos.val = .ok (w,r'.pos.val) ∧ good x r' w) ∨
    ((∃ e, g (input r) r.pos.val = .error e) ∧ bad x))

/-- An accepted value and the reader after it. -/
def Gives {α β : Type} (same : β → α → Prop) (x : Answer β × Reader) (r : Reader) (w : α) : Prop := ∃ v, x = (.Ok v,r) ∧ same v w

def Fails {β σ : Type} (x : Answer β × σ) : Prop := ∃ e s, x = (.Err e,s)

/-- A method of the reader. -/
abbrev Reads {α β : Type} (r : Reader) (g : Get α) (same : β → α → Prop) (run : Result (Answer β × Reader)) : Prop :=
  Does r g (Gives same) Fails run

/-- One step after another. -/
theorem Does.then {α γ σ ρ : Type} {r : Reader} {g : Get α} {f : α → Get γ} {run : Result σ} {good : σ → Reader → α → Prop} {bad : σ → Prop}
    {good' : ρ → Reader → γ → Prop} {bad' : ρ → Prop} {K : σ → Result ρ} (h : Does r g good bad run)
    (more : ∀ x r' w, r'.bytes = r.bytes → good x r' w → Does r' (f w) good' bad' (K x))
    (stop : ∀ x, bad x → ∃ y, K x = ok y ∧ bad' y) : Does r (g >>= f) good' bad' (Bind.bind run K) := by
  obtain ⟨x,run,h⟩ := h
  rw [run]
  rw [Straight.pass rfl K]
  rcases h with ⟨r',w,same_,read,s⟩ | ⟨⟨e,no⟩,b⟩
  · obtain ⟨y,run',h⟩ := more x r' w same_ s
    have there : input r' = input r := by simp only [input,same_]
    refine ⟨y,run',?_⟩
    have step : (g >>= f) (input r) r.pos.val = f w (input r) r'.pos.val := by simp only [Bind.bind,read]
    rw [step,← there]
    rcases h with ⟨r'',z,same',rest⟩ | h
    · exact .inl ⟨r'',z,same'.trans same_,rest⟩
    · exact .inr h
  · obtain ⟨y,run',b⟩ := stop x b
    exact ⟨y,run',.inr ⟨⟨e,by simp only [Bind.bind,no]⟩,b⟩⟩

/-- `?` after a method of the reader. -/
theorem Does.bind {α β γ ρ : Type} {r : Reader} {g : Get α} {same : β → α → Prop} {run : Result (Answer β × Reader)} {f : α → Get γ}
    {good : ρ → Reader → γ → Prop} {bad : ρ → Prop} {K : Answer β × Reader → Result ρ} (h : Reads r g same run)
    (more : ∀ v r' w, r'.bytes = r.bytes → same v w → Does r' (f w) good bad (K (.Ok v,r')))
    (stop : ∀ e s, ∃ x, K (.Err e,s) = ok x ∧ bad x) : Does r (g >>= f) good bad (Bind.bind run K) :=
  h.then (by rintro _ r' w same ⟨v,rfl,vw⟩; exact more v r' w same vw) (by rintro _ ⟨e,s,rfl⟩; exact stop e s)

/-- What is known of a step includes what it read. -/
theorem Does.read {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : Does r g good bad run) :
    Does r g (fun x r' w => good x r' w ∧ g (input r) r.pos.val = .ok (w,r'.pos.val)) bad run := by
  obtain ⟨x,run,h⟩ := h
  exact ⟨x,run,h.imp (fun ⟨r',w,same,read,s⟩ => ⟨r',w,same,read,s,read⟩) id⟩

/-- What is done with the result of a step, without reading more. -/
theorem Does.map {α σ ρ : Type} {r : Reader} {g : Get α} {run : Result σ} {good : σ → Reader → α → Prop} {bad : σ → Prop}
    {good' : ρ → Reader → α → Prop} {bad' : ρ → Prop} {K : σ → Result ρ} (h : Does r g good bad run)
    (more : ∀ x r' w, r'.bytes = r.bytes → good x r' w → ∃ y, K x = ok y ∧ good' y r' w)
    (stop : ∀ x, bad x → ∃ y, K x = ok y ∧ bad' y) : Does r g good' bad' (Bind.bind run K) := by
  obtain ⟨x,run,h⟩ := h
  rw [run,Straight.pass rfl K]
  rcases h with ⟨r',w,same,read,s⟩ | ⟨no,b⟩
  · obtain ⟨y,run',s⟩ := more x r' w same s
    exact ⟨y,run',.inl ⟨r',w,same,read,s⟩⟩
  · obtain ⟨y,run',b⟩ := stop x b
    exact ⟨y,run',.inr ⟨no,b⟩⟩

theorem Does.pure {α ρ : Type} {r : Reader} {w : α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {x : ρ} (h : good x r w) :
    Does r (Pure.pure w) good bad (ok x) := ⟨x,rfl,.inl ⟨r,w,rfl,rfl,h⟩⟩

theorem Does.fail {α ρ : Type} {r : Reader} {reason : String} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run : Result ρ}
    (h : ∃ x, run = ok x ∧ bad x) : Does r (Get.fail reason) good bad run := by
  obtain ⟨x,run,h⟩ := h
  exact ⟨x,run,.inr ⟨⟨_,rfl⟩,h⟩⟩

/-- `ensure!` -/
theorem Does.check {α ρ : Type} {r : Reader} {test : Bool} {reason : String} {f : Unit → Get α} {good : ρ → Reader → α → Prop}
    {bad : ρ → Prop} {run : Result ρ} (yes : test = true → Does r (f ()) good bad run) (no : test = false → ∃ x, run = ok x ∧ bad x) :
    Does r (Get.check test reason >>= f) good bad run := by
  cases test with
  | true =>
    have : (Get.check true reason >>= f) = f () := by
      funext b p
      simp only [Bind.bind,Get.check,ite_true]; rfl
    rw [this]
    exact yes rfl
  | false =>
    obtain ⟨x,run,h⟩ := no rfl
    exact ⟨x,run,.inr ⟨⟨_,rfl⟩,h⟩⟩

theorem Does.as {α ρ : Type} {r : Reader} {g : Get α} {good : ρ → Reader → α → Prop} {bad : ρ → Prop} {run run' : Result ρ}
    (h : Does r g good bad run) (e : run' = run) : Does r g good bad run' := e ▸ h

/-- What `Except.toOption` says of a reader decides everything. -/
theorem of_option {α β : Type} {r : Reader} {g : Get α} {same : β → α → Prop} {run : Result (Answer β × Reader)}
    {x : Answer β} {q : Std.Usize} (returns : run = ok (x,{ r with pos := q }))
    (h : match x with
      | .Ok v => ∃ w, (g (input r) r.pos.val).toOption = some (w,q.val) ∧ same v w
      | .Err _ => (g (input r) r.pos.val).toOption = none) : Reads r g same run := by
  refine ⟨_,returns,?_⟩
  cases x with
  | Ok v =>
    obtain ⟨w,read,s⟩ := h
    refine .inl ⟨{ r with pos := q },w,rfl,?_,v,rfl,s⟩
    cases e : g (input r) r.pos.val with
    | error => rw [e] at read; cases read
    | ok y => rw [e] at read; cases read; rfl
  | Err e' =>
    refine .inr ⟨?_,e',_,rfl⟩
    cases e : g (input r) r.pos.val with
    | error reason => exact ⟨reason,rfl⟩
    | ok y => simp only [e] at h; cases h

/-! ## Bytes -/

theorem size_input (r : Reader) : (input r).size = r.bytes.val.length := bytes_size _

theorem raw_inj {a b : Std.U8} (h : raw a = raw b) : a = b := by
  have := congrArg UInt8.toBitVec h
  exact (UScalar.eq_equiv_bv_eq _ _).mpr this

private theorem extract_bytes (l : List Std.U8) (a b : Nat) : (bytes l).extract a b = bytes ((l.take b).drop a) := by
  apply ByteArray.ext
  simp [bytes,List.extract_toArray,List.extract_eq_take_drop,List.map_take,List.map_drop,List.drop_take]

theorem slice_ok (d : Slice Std.U8) (p n : Std.Usize) : ∃ o, bald_wasm_parse.bald_binary_read.slice d p n = ok o ∧
    match o with
    | some s => p.val + n.val ≤ d.val.length ∧ s.val = (d.val.take (p.val + n.val)).drop p.val
    | none => ¬ p.val + n.val ≤ d.val.length := by
  have sum := Std.Usize.checked_add_bv_spec p n
  have cap := d.property
  unfold bald_wasm_parse.bald_binary_read.slice bald_wasm_parse.bald_binary_read.range_end
  cases e : Std.Usize.checked_add p n with
  | none =>
    rw [e] at sum
    refine ⟨none,?_,by simp only at sum ⊢; scalar_tac⟩
    simp [lift,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual]
  | some q =>
    rw [e] at sum
    obtain ⟨_,is,_⟩ := sum
    have len : (Slice.len d).val = d.val.length := by simp
    by_cases fits : q.val ≤ d.val.length
    · obtain ⟨s,run,same⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U8) d { start := p, «end» := q } = ok s ∧
          s.val = (d.val.take q.val).drop p.val := by
        have := core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := p, «end» := q } d (by change p.val ≤ q.val; omega) (by change q.val ≤ d.val.length; omega)
        obtain ⟨s,run,same,_⟩ := Straight.result this
        exact ⟨s,run,by rw [List.drop_take]; simpa [List.slice] using same⟩
      refine ⟨some s,?_,by simp only; exact ⟨by omega,by rw [same,is]⟩⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,
        bald_wasm_parse.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_wasm_parse.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,fits]
      exact Straight.pass run _
    · refine ⟨none,?_,by simp only; omega⟩
      simp [lift,core.option.Option.filter,core.option.Try.branch,core.option.FromResidual.from_residual,
        bald_wasm_parse.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool,
        bald_wasm_parse.bald_binary_read.range_end.closure.Insts.CoreOpsFunctionFnOnceTupleShared2UsizeBool.call_once,fits]

theorem take_reads (r : Reader) (n : Std.Usize) :
    Reads r (Get.bytes n.val) (fun (v : Slice Std.U8) w => bytes v.val = w ∧ v.val.length = n.val) (bald_wasm_binary.binary.Reader.take r n) := by
  obtain ⟨o,run,h⟩ := slice_ok r.bytes r.pos n
  have cap := r.bytes.property
  unfold bald_wasm_binary.binary.Reader.take
  rw [run]
  cases o with
  | none =>
    refine ⟨(.Err (),r),?_,.inr ⟨?_,_,_,rfl⟩⟩
    · simp [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · simp only at h
      simp only [Get.bytes,size_input,h,ite_false]
      exact ⟨_,rfl⟩
  | some s =>
    obtain ⟨fits,same⟩ := h
    obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos n (by scalar_tac)
    refine ⟨(.Ok s,{ r with pos := q }),?_,.inl ⟨{ r with pos := q },_,rfl,?_,s,rfl,rfl,?_⟩⟩
    · simp [core.option.Option.Insts.AnyhowContextTNever.context,core.result.Result.Insts.CoreOpsTry.branch,add,wadd,lift]
    · simp only [Get.bytes,size_input,fits,ite_true,is]
      rw [input,extract_bytes,same]
    · rw [same]; simp; omega

theorem byte_reads (r : Reader) : Reads r Get.byte (fun v w => raw v = w) (bald_wasm_binary.binary.Reader.byte r) := by
  have cap := r.bytes.property
  obtain ⟨x,run,h⟩ := take_reads r 1#usize
  unfold bald_wasm_binary.binary.Reader.byte
  rw [run]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  rcases h with ⟨r',w,same,read,v,rfl,vw,len⟩ | ⟨⟨e,no⟩,e',s,rfl⟩
  · have fits : r.pos.val + 1 ≤ r.bytes.val.length := by
      by_contra c
      simp only [Get.bytes,size_input,one,c,ite_false] at read
      cases read
    simp only [Get.bytes,size_input,one,fits,ite_true,Except.ok.injEq,Prod.mk.injEq] at read
    obtain ⟨rfl,at_⟩ := read
    have there : v.val[0]? = some r.bytes.val[r.pos.val] := by
      have : bytes v.val = bytes ((r.bytes.val.take (r.pos.val + 1)).drop r.pos.val) := by rw [vw,input,extract_bytes]
      have := congrArg (·.data[0]?) this
      simp [bytes,List.getElem?_drop,List.getElem?_take,show r.pos.val < r.bytes.val.length by omega] at this
      cases c : v.val[0]? with
      | none => simp [c] at this
      | some b => simp only [c,Option.map_some,Option.some.injEq] at this; obtain ⟨_,rfl,this⟩ := this; rw [raw_inj this]
    refine ⟨(.Ok r.bytes.val[r.pos.val],r'),?_,.inl ⟨r',_,same,?_,_,rfl,rfl⟩⟩
    · have : Slice.index_usize v 0#usize = ok r.bytes.val[r.pos.val] := by
        simp only [Slice.index_usize]
        rw [show v[0#usize]? = some r.bytes.val[r.pos.val] from there]
      simp [core.result.Result.Insts.CoreOpsTry.branch,this]
    · simp only [Get.byte,size_input,show r.pos.val < r.bytes.val.length by omega,↓reduceDIte,at_]
      simp [input,bytes]
  · refine ⟨(.Err e',s),?_,.inr ⟨?_,_,_,rfl⟩⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
    · by_cases c : r.pos.val < r.bytes.val.length
      · simp only [Get.bytes,size_input,one,show r.pos.val + 1 ≤ r.bytes.val.length by omega,ite_true] at no
        cases no
      · simp only [Get.byte,size_input,c,↓reduceDIte]
        exact ⟨_,rfl⟩

/-! ## Numbers -/

/-- A value that is the number that was read. -/
def Same (v : Std.U32) (n : Nat) : Prop := v.val = n
def Same64 (v : Std.U64) (n : Nat) : Prop := v.val = n

theorem unsigned_option (bits : Nat) (r : Reader) : (CoreLink.getUnsigned bits (input r) r.pos.val).toOption =
    (bald_binary_read.leading bits (r.bytes.val.drop r.pos.val)).map fun (v,n) => (v,r.pos.val + n) :=
  bald_binary_read.reference_leading bits _ _

private theorem short_same : bald_wasm_parse.bald_binary_read.leb128.uleb128_2_or_3 = bald_binary_read.leb128.uleb128_2_or_3 := rfl

private theorem try_u32 (v : Std.U64) : ∃ x, core.convert.num.TryFromU32U64.try_from v = ok x ∧
    match x with
    | .Ok w => w.val = v.val
    | .Err _ => ¬ v.val < 2^32 := by
  obtain ⟨x,run,h⟩ := Straight.result (core.convert.num.TryFromU32U64.try_from.step_spec v)
  refine ⟨x,run,?_⟩
  cases x <;> simp_all
  scalar_tac

private theorem miss_u32_general {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

private theorem miss_u64 {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

/-- The part of the input that a number of 32 bits can take. -/
theorem five_bytes (r : Reader) : ∃ (stop : Std.Usize) (s : Slice Std.U8),
    stop = core.cmp.impls.OrdUsize.min (Slice.len r.bytes) (core.num.Usize.saturating_add r.pos 5#usize) ∧
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) r.bytes { «end» := stop } = ok s ∧
    s.val.drop r.pos.val = (r.bytes.val.drop r.pos.val).take 5 := by
  have cap := r.bytes.property
  have len : (Slice.len r.bytes).val = r.bytes.val.length := by simp
  obtain ⟨stop,is⟩ : ∃ stop, stop = core.cmp.impls.OrdUsize.min (Slice.len r.bytes) (core.num.Usize.saturating_add r.pos 5#usize) := ⟨_,rfl⟩
  have within : stop.val ≤ r.bytes.val.length ∧ (stop.val = r.bytes.val.length ∧ r.bytes.val.length ≤ r.pos.val + 5 ∨ stop.val = r.pos.val + 5) := by
    have five : (5#usize : Std.Usize).val = 5 := rfl
    have sum : (core.num.Usize.saturating_add r.pos 5#usize).val = min (r.pos.val + 5) Std.Usize.max := by
      have : (core.num.Usize.saturating_add r.pos 5#usize).val =
          (BitVec.ofNat UScalarTy.Usize.numBits (min (UScalar.max .Usize) (r.pos.val + 5))).toNat := rfl
      have most : UScalar.max .Usize = Std.Usize.max := by scalar_tac
      have top : Std.Usize.max < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
      rw [this,BitVec.toNat_ofNat,most,Nat.mod_eq_of_lt (by omega),Nat.min_comm]
    rw [is]
    unfold core.cmp.impls.OrdUsize.min
    split <;> rename_i c
    · have c : (core.num.Usize.saturating_add r.pos 5#usize).val < (Slice.len r.bytes).val := c
      rw [len,sum] at c; rw [sum]; omega
    · have c : ¬ (core.num.Usize.saturating_add r.pos 5#usize).val < (Slice.len r.bytes).val := c
      rw [len,sum] at c; rw [len]; omega
  obtain ⟨s,cut,same⟩ : ∃ s, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) r.bytes { «end» := stop } = ok s ∧
      s.val = r.bytes.val.take stop.val := by
    obtain ⟨s,run,same,_⟩ := Straight.result (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := stop } r.bytes within.1)
    exact ⟨s,run,by simpa [List.slice] using same⟩
  refine ⟨stop,s,is,cut,?_⟩
  rw [same,List.drop_take]
  rcases within.2 with ⟨e,_⟩ | e
  · rw [e,List.take_of_length_le (by simp),List.take_of_length_le (by simp; omega)]
  · rw [e,Nat.add_sub_cancel_left]

theorem u32_general_reads (r : Reader) : Reads r Codec.u32.get Same (bald_wasm_binary.binary.Reader.u32_general r) := by
  obtain ⟨stop,s,is,cut,short⟩ := five_bytes r
  obtain ⟨x,q,run,found⟩ := unsigned_reference s r.pos
  have narrow : (CoreLink.getUnsigned 32 (input r) r.pos.val).toOption =
      ((CoreLink.getUnsigned 64 (bytes s.val) r.pos.val).toOption).filter (·.1 < 2^32) := by
    rw [unsigned_option,bald_binary_read.reference_leading,bald_binary_read.leading_narrow]
    rw [short]
    cases bald_binary_read.leading 64 ((r.bytes.val.drop r.pos.val).take 5) with
    | none => rfl
    | some y => by_cases f : y.1 < 2^32 <;> simp only [Option.filter,Option.map_some,f,decide_true,decide_false,ite_true] <;> rfl
  unfold bald_wasm_binary.binary.Reader.u32_general
  rw [found] at narrow
  simp only [lift,bind_ok,← is,cut,run]
  cases x with
  | Err e =>
    refine of_option (x := .Err ()) (q := q) ?_ narrow
    simp only [miss_u32_general,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok v =>
    obtain ⟨y,cast,value⟩ := try_u32 v
    cases y with
    | Ok w =>
      have fits : v.val < 2^32 := value ▸ w.hBounds
      refine of_option (x := .Ok w) (q := q) ?_ ⟨v.val,narrow.trans (by simp only [Option.filter,fits,decide_true,ite_true]),value⟩
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,cast,core.result.Result.Insts.AnyhowContext.context]
    | Err e =>
      refine of_option (x := .Err ()) (q := q) ?_ (narrow.trans (by simp only [Option.filter,value,decide_false,Bool.false_eq_true,ite_false]))
      simp [core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch,cast,core.result.Result.Insts.AnyhowContext.context]

theorem u32_reads (r : Reader) : Reads r Codec.u32.get Same (bald_wasm_binary.binary.Reader.u32 r) := by
  have cap := r.bytes.property
  unfold bald_wasm_binary.binary.Reader.u32
  by_cases h : r.pos.val < r.bytes.val.length
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok (some r.bytes.val[r.pos.val]) := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    refine Does.as ?_ (Straight.pass get _)
    by_cases small : r.bytes.val[r.pos.val].val < 128
    · obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos 1#usize (by change _ + 1 ≤ _; omega)
      refine of_option (x := .Ok (core.convert.num.FromU32U8.from r.bytes.val[r.pos.val])) (q := q) ?_ ⟨r.bytes.val[r.pos.val].val,?_,by simp [Same]⟩
      · simp only [show r.bytes.val[r.pos.val] < 128#u8 from small,ite_true]
        simp [add,wadd,lift]
      · change (CoreLink.getUnsigned 32 (input r) r.pos.val).toOption = _
        have fits : r.bytes.val[r.pos.val].val < 2^32 := by omega
        rw [unsigned_option,List.drop_eq_getElem_cons h]
        simp only [bald_binary_read.leading,small,fits,ite_true,Option.map_some,is]
        rfl
    · refine Does.as ?_ (ite_eq_right (show ¬ r.bytes.val[r.pos.val] < 128#u8 from small))
      unfold bald_wasm_binary.binary.Reader.u32_multibyte
      rw [short_same]
      obtain ⟨o,run,found⟩ := bald_binary_read.uleb128_2_or_3_agrees r.bytes r.pos h (by omega)
      refine Does.as ?_ (Straight.pass run _)
      cases o with
      | none => exact u32_general_reads r
      | some x =>
        obtain ⟨v,n⟩ := x
        obtain ⟨found,short⟩ := found
        have wide := bald_binary_read.decoded_unsigned _ _ _ found
        have bound := v.hBounds
        have narrow : bald_binary_read.leading 32 (r.bytes.val.drop r.pos.val) = some (v.val,n.val) := by
          rw [bald_binary_read.leading_value 64 (by decide)] at wide
          rw [bald_binary_read.leading_value 32 (by decide)]
          generalize (r.bytes.val.drop r.pos.val).findIdx (fun b => decide (b.val < 128)) = j at wide ⊢
          by_cases c : j < (r.bytes.val.drop r.pos.val).length ∧ 7 * j < 64 ∧ bald_binary_read.value ((r.bytes.val.drop r.pos.val).take (j + 1)) < 2^64
          · rw [ite_eq_left c] at wide
            simp only [Option.map_some,bald_binary_read.Outcome.found,Option.some.injEq,Prod.mk.injEq,Nat.cast_inj] at wide
            obtain ⟨value,last⟩ := wide
            rw [ite_eq_left ⟨c.1,by omega,by rw [value]; exact bound⟩,value,last]
          · rw [ite_eq_right c] at wide
            cases wide
        have fits : r.pos.val + n.val ≤ r.bytes.val.length := by
          have := bald_binary_read.decoded_after (k := 0) (l := r.bytes.val.drop r.pos.val) ⟨by omega,by omega⟩ (by decide) found
          simp at this; omega
        obtain ⟨q,add,wadd,is⟩ := Straight.plusSize r.pos n (by omega)
        refine of_option (x := .Ok v) (q := q) ?_ ⟨v.val,?_,rfl⟩
        · simp [add,wadd,lift]
        · change (CoreLink.getUnsigned 32 (input r) r.pos.val).toOption = _
          rw [unsigned_option,narrow]
          simp only [Option.map_some,is]
  · have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Std.U8) r.bytes r.pos = ok none := by
      simp [core.slice.Slice.get,core.slice.index.Usize.get,h]
    refine Does.as ?_ (Straight.pass get _)
    unfold bald_wasm_binary.binary.Reader.u32_multibyte
    have : bald_wasm_parse.bald_binary_read.leb128.uleb128_2_or_3 r.bytes r.pos = ok none := by
      unfold bald_wasm_parse.bald_binary_read.leb128.uleb128_2_or_3
      by_cases e : r.pos.val = r.bytes.val.length
      · have empty : Slice.len (r.bytes.drop r.pos) < 2#usize := by
          change (Slice.len (r.bytes.drop r.pos)).val < 2
          simp; omega
        simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,show r.pos.val ≤ r.bytes.val.length by omega,
          core.option.Try.branch,empty]
        intro; omega
      · simp [core.slice.Slice.get,core.slice.index.SliceIndexRangeFromUsizeSlice.get,show ¬ r.pos.val ≤ r.bytes.val.length by omega,
          core.option.Try.branch,core.option.FromResidual.from_residual]
    refine Does.as ?_ (Straight.pass this _)
    exact u32_general_reads r

theorem u64_reads (r : Reader) : Reads r (Codec.unsigned 64).get Same64 (bald_wasm_binary.binary.Reader.u64 r) := by
  obtain ⟨x,q,run,is⟩ := unsigned_reference r.bytes r.pos
  unfold bald_wasm_binary.binary.Reader.u64
  rw [run]
  cases x with
  | Ok v =>
    refine of_option (x := .Ok v) (q := q) ?_ ⟨v.val,is,rfl⟩
    simp [core.result.Result.map_err]
  | Err e =>
    refine of_option (x := .Err ()) (q := q) ?_ is
    simp only [miss_u64,bind_ok,bind_tc_ok,uncurry,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem address_reads (r : Reader) (wide : Bool) : Reads r (WasmLink.Parse.address wide) Same64 (bald_wasm_binary.binary.Reader.address r wide) := by
  unfold bald_wasm_binary.binary.Reader.address
  cases wide with
  | true => exact u64_reads r
  | false =>
    obtain ⟨x,run,h⟩ := u32_reads r
    simp only [Bool.false_eq_true,ite_false]
    rw [run]
    rcases h with ⟨r',w,same,read,v,rfl,vw⟩ | ⟨no,e,s,rfl⟩
    · refine ⟨(.Ok (core.convert.num.FromU64U32.from v),r'),?_,.inl ⟨r',w,same,read,_,rfl,?_⟩⟩
      · simp [core.result.Result.map,P.Insts.CoreOpsFunctionFnOnceTupleU32U64.call_once]
      · rw [Same64,← vw]; simp
    · refine ⟨(.Err e,s),?_,.inr ⟨no,_,_,rfl⟩⟩
      simp [core.result.Result.map]

/-! ## Names -/

theorem blob_reads (r : Reader) : Reads r Codec.blob.get (fun (v : Slice Std.U8) w => bytes v.val = w) (bald_wasm_binary.binary.Reader.blob r) := by
  unfold bald_wasm_binary.binary.Reader.blob
  refine Does.bind (g := Codec.u32.get) (u32_reads r) ?_ ?_
  · intro v r' w same vw
    obtain ⟨x,run,h⟩ := take_reads r' (UScalar.cast .Usize v)
    have : (UScalar.cast .Usize v).val = w := by
      rw [← vw,UScalar.cast_val_eq]
      have := v.hBounds
      rcases Std.Usize.bounds_eq with h | h <;> scalar_tac
    rw [this] at h
    refine ⟨x,?_,h.imp (fun ⟨r',w,a,b,v,c,d,_⟩ => ⟨r',w,a,b,v,c,d⟩) id⟩
    simpa [core.result.Result.Insts.CoreOpsTry.branch,lift] using run
  · intro e s
    exact ⟨(.Err e,s),by simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],_,_,rfl⟩

/-- A name as the Lean linker holds it, with a character for each byte. -/
def named (s : Str) : String := CoreLink.spell (bytes s.val)

theorem name_ref_reads (r : Reader) : Reads r WasmLink.Parse.text (fun v w => named v = w) (bald_wasm_binary.binary.Reader.name_ref r) := by
  unfold bald_wasm_binary.binary.Reader.name_ref WasmLink.Parse.text
  refine Does.bind (blob_reads r) ?_ ?_
  · intro v r' w same vw
    subst vw
    have u : Str.utf8 v = bytes v.val := by
      apply ByteArray.ext
      simp only [Str.utf8,bytes,List.data_toByteArray]
      congr 1
      apply List.map_congr_left
      intro b _
      apply UInt8.toNat.inj
      have := b.hBounds
      simp [raw]
    have run : core.str.converts.from_utf8 v = ok (if (bytes v.val).validateUTF8 then .Ok v else .Err ()) := by
      rw [← u]; rfl
    refine Does.check (fun valid => ?_) (fun bad => ?_)
    · rw [valid] at run
      refine (Does.pure (x := (.Ok v,r')) ⟨v,rfl,rfl⟩).as ?_
      simp [core.result.Result.Insts.CoreOpsTry.branch,run]
    · rw [bad] at run
      refine ⟨(.Err (),r'),?_,_,_,rfl⟩
      simp [core.result.Result.Insts.CoreOpsTry.branch,run,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        anyhow.Error.Insts.CoreConvertFrom,anyhow.Error.Insts.CoreConvertFrom.from]
  · intro e s
    exact ⟨(.Err e,s),by simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual],_,_,rfl⟩

#print axioms name_ref_reads
end WasmParse
