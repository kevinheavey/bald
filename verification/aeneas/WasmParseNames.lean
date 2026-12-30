import WasmParseMeets

/-! Bald's reader of long numbers and names. -/
open Aeneas Aeneas.Std Result bald_wasm_parse LinkBytes
open CoreLink (Get Codec)
namespace WasmParse
set_option linter.unusedSimpArgs false

private theorem miss_u64 {α : Type} (e : bald_wasm_parse.bald_binary_read.leb128.Leb128Error) :
    core.result.Result.map_err bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
      (.Err e : core.result.Result α _) () = ok (.Err ()) := by
  have call : bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () :=
    (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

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

theorem name_meets (r : Reader) : Meets r Codec.name.get (Gives fun v w => named v = w) Fails (bald_wasm_binary.binary.Reader.name_ref r) := by
  intro w q read
  obtain ⟨x,run,⟨r',w',same,read',is⟩ | ⟨-,b⟩⟩ := name_ref_reads r
  · cases (WasmLink.Parse.text_name read').symm.trans read
    exact ⟨x,run,.inl ⟨r',same,rfl,is⟩⟩
  · exact ⟨x,run,.inr b⟩

#print axioms name_ref_reads
end WasmParse
