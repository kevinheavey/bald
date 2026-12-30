import WasmArchive
import WasmParseMeets
import PartialLoop

/-! The readers of an archive member are those of the parser, translated again. So what is proved about the parser's holds for them. -/
open Aeneas Aeneas.Std Result
open PartialLoop (bound)
open LinkBytes (bytes raw)
open CoreLink (Get Codec)
open WasmParse (Meets Fails named)
namespace WasmScan
set_option linter.unusedSimpArgs false

variable {σ : Type} [bald_wasm_archive.Foreign σ] [bald_wasm_archive.Calls σ]

abbrev Reader := bald_wasm_archive.bald_wasm_binary.binary.Reader

/-- The parser's reader at the same place. -/
def there (r : Reader) : WasmParse.Reader := ⟨r.bytes,r.pos⟩
def back (r : WasmParse.Reader) : Reader := ⟨r.bytes,r.pos⟩

/-- `run` does for this crate's reader what `run'` does for the parser's. -/
def Like {α : Type} (run : Result (core.result.Result α bald_wasm_archive.anyhow.Error × Reader)) (run' : Result (WasmParse.Answer α × WasmParse.Reader)) : Prop :=
  ∀ x r, run' = ok (x,r) → run = ok (x,back r)

theorem slice_same (d : Slice Std.U8) (p n : Std.Usize) : bald_wasm_archive.bald_binary_read.slice d p n = bald_wasm_parse.bald_binary_read.slice d p n := rfl

theorem short_same (d : Slice Std.U8) (p : Std.Usize) :
    bald_wasm_archive.bald_binary_read.leb128.uleb128_2_or_3 d p = bald_wasm_parse.bald_binary_read.leb128.uleb128_2_or_3 d p := rfl

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- Past the steps that compute, in the code on both sides. -/
local macro "steps " run:ident : tactic => `(tactic| (
  repeat (obtain ⟨_,e_,$run:ident⟩ := bound $run; cases ok_inj e_)
  repeat refine (Straight.pass rfl _).trans ?_))

theorem left_ {β ρ : Type} {K : WasmParse.Answer β → Result ρ} {x : ρ} {e' : bald_wasm_parse.anyhow.Error}
    (run : (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β (core.convert.FromSame bald_wasm_parse.anyhow.Error)
      (.Err e' : core.result.Result Never bald_wasm_parse.anyhow.Error) >>= K) = ok x) : K (.Err e') = ok x :=
  (Straight.pass (WasmParse.passed _) _).symm.trans run

/-- Both sides return an error. -/
local macro "refused " run:ident : tactic => `(tactic| (
  steps $run
  dsimp only at $run:ident ⊢
  replace $run := left_ $run
  cases ok_inj $run
  exact Straight.pass (WasmParse.passed _) _))

theorem take_like (r : Reader) (n : Std.Usize) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.take r n) (bald_wasm_parse.bald_wasm_binary.binary.Reader.take (there r) n) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.take at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.take
  rw [slice_same]
  obtain ⟨o,sliced,run⟩ := bound run
  refine (Straight.pass sliced _).trans ?_
  cases o with
  | none => refused run
  | some s =>
    steps run
    obtain ⟨i,add,run⟩ := bound run
    cases ok_inj run
    exact (Straight.pass add _)

theorem byte_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.byte r) (bald_wasm_parse.bald_wasm_binary.binary.Reader.byte (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.byte at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.byte
  obtain ⟨⟨o,s⟩,took,run⟩ := bound run
  refine (Straight.pass (take_like r _ _ _ took) _).trans ?_
  cases o with
  | Err e => refused run
  | Ok v =>
    steps run
    obtain ⟨i,at_,run⟩ := bound run
    cases ok_inj run
    exact (Straight.pass at_ _)

/-! ## Numbers -/

abbrev Here := bald_wasm_archive.bald_binary_read.leb128.Leb128Error
abbrev There := bald_wasm_parse.bald_binary_read.leb128.Leb128Error

def carry {T : Type} : core.result.Result T There → core.result.Result T Here
  | .Ok v => .Ok v
  | .Err .Truncated => .Err .Truncated
  | .Err .Overflow => .Err .Overflow
  | .Err .TooLong => .Err .TooLong

theorem digit_like {d : Slice Std.U8} {p : Std.Usize} {x q} (run : bald_wasm_parse.bald_binary_read.leb128.byte d p = ok (x,q)) :
    bald_wasm_archive.bald_binary_read.leb128.byte d p = ok (carry x,q) := by
  unfold bald_wasm_parse.bald_binary_read.leb128.byte at run
  unfold bald_wasm_archive.bald_binary_read.leb128.byte
  obtain ⟨o,got,run⟩ := bound run
  refine (Straight.pass got _).trans ?_
  cases o with
  | none =>
    steps run
    dsimp only at run ⊢
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run ⊢
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨rfl,rfl⟩
  | some b =>
    steps run
    obtain ⟨i,add,run⟩ := bound run
    cases ok_inj run
    exact Straight.pass add _

open ControlFlow in
theorem turn_like {d : Slice Std.U8} {it p v c} (run : bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop.body d it p v = ok c) :
    bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop.body d it p v = ok (match c with | cont x => cont x | done (r,q) => done (carry r,q)) := by
  unfold bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop.body at run
  unfold bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop.body
  obtain ⟨⟨o,it'⟩,next,run⟩ := bound run
  refine (Straight.pass next _).trans ?_
  cases o with
  | none => cases ok_inj run; rfl
  | some shift =>
    obtain ⟨⟨x,q⟩,digit,run⟩ := bound run
    refine (Straight.pass (digit_like digit) _).trans ?_
    cases x with
    | Err e =>
      cases e <;> steps run <;> dsimp only at run ⊢ <;> simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at run ⊢ <;> subst run <;> rfl
    | Ok b =>
      steps run
      split at run <;> rename_i h <;> simp only [h,ite_true,ite_false] at run ⊢
      · split at run <;> rename_i h' <;> simp only [h',ite_true,ite_false] at run ⊢
        · cases ok_inj run; rfl
        · obtain ⟨i,shl,run⟩ := bound run
          refine (Straight.pass shl _).trans ?_
          steps run
          split at run <;> rename_i h <;> simp only [h,ite_true,ite_false] at run ⊢ <;> cases ok_inj run <;> rfl
      · obtain ⟨i,shl,run⟩ := bound run
        refine (Straight.pass shl _).trans ?_
        steps run
        split at run <;> rename_i h <;> simp only [h,ite_true,ite_false] at run ⊢ <;> cases ok_inj run <;> rfl

theorem number_like {d : Slice Std.U8} {p : Std.Usize} {x q} (run : bald_wasm_parse.bald_binary_read.leb128.read_uleb128 d p = ok (x,q)) :
    bald_wasm_archive.bald_binary_read.leb128.read_uleb128 d p = ok (carry x,q) := by
  unfold bald_wasm_parse.bald_binary_read.leb128.read_uleb128 at run
  unfold bald_wasm_archive.bald_binary_read.leb128.read_uleb128
  obtain ⟨r,new,run⟩ := bound run
  refine (Straight.pass new _).trans ?_
  obtain ⟨it,by_,run⟩ := bound run
  refine (Straight.pass by_ _).trans ?_
  unfold bald_wasm_parse.bald_binary_read.leb128.read_uleb128_loop at run
  refine PartialLoop.returns (inv := fun x => bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop it d p 0#u64 =
      bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop x.1 d x.2.1 x.2.2)
    (post := fun y => bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop it d p 0#u64 = ok (carry y.1,y.2)) ?_ rfl run
  rintro ⟨it',p',v⟩ c inv one
  have here := turn_like one
  rw [inv]
  unfold bald_wasm_archive.bald_binary_read.leb128.read_uleb128_loop
  rw [loop.eq_def]
  cases c <;> exact (Straight.pass here _).trans rfl

theorem miss32 (e : There) : core.result.Result.map_err bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
    (.Err e : core.result.Result Std.U64 There) () = ok (.Err ()) := by
  have call : bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _
theorem miss32' (e : Here) : core.result.Result.map_err bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
    (.Err e : core.result.Result Std.U64 Here) () = ok (.Err ()) := by
  have call : bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_general.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _
theorem miss64 (e : There) : core.result.Result.map_err bald_wasm_parse.bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
    (.Err e : core.result.Result Std.U64 There) () = ok (.Err ()) := by
  have call : bald_wasm_parse.bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _
theorem miss64' (e : Here) : core.result.Result.map_err bald_wasm_archive.bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError
    (.Err e : core.result.Result Std.U64 Here) () = ok (.Err ()) := by
  have call : bald_wasm_archive.bald_wasm_binary.binary.Reader.u64.closure.Insts.CoreOpsFunctionFnOnceTupleLeb128ErrorError.call_once () e = ok () := (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  exact Straight.pass call _

theorem u32_general_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_general r)
    (bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_general (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_general at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_general
  steps run
  obtain ⟨s,cut,run⟩ := bound run
  refine (Straight.pass cut _).trans ?_
  obtain ⟨⟨o,q⟩,number,run⟩ := bound run
  refine (Straight.pass (number_like number) _).trans ?_
  cases o with
  | Err e =>
    replace run := (Straight.pass (miss32 e) _).symm.trans run
    obtain ⟨e',is⟩ : ∃ e', carry (T := Std.U64) (.Err e) = .Err e' := by cases e <;> exact ⟨_,rfl⟩
    rw [is]
    refine (Straight.pass (miss32' e') _).trans ?_
    refused run
  | Ok v =>
    steps run
    obtain ⟨o,narrow,run⟩ := bound run
    refine (Straight.pass narrow _).trans ?_
    cases o <;> (steps run; cases ok_inj run; rfl)

theorem u32_multibyte_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_multibyte r)
    (bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_multibyte (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.u32_multibyte at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.u32_multibyte
  rw [short_same]
  obtain ⟨o,short,run⟩ := bound run
  refine (Straight.pass short _).trans ?_
  cases o with
  | none => exact u32_general_like r _ _ run
  | some v =>
    obtain ⟨i,add,run⟩ := bound run
    cases ok_inj run
    exact Straight.pass add _

theorem u32_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.u32 r) (bald_wasm_parse.bald_wasm_binary.binary.Reader.u32 (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.u32 at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.u32
  obtain ⟨o,got,run⟩ := bound run
  refine (Straight.pass got _).trans ?_
  cases o with
  | none => exact u32_multibyte_like r _ _ run
  | some v =>
    dsimp only at run ⊢
    split at run <;> rename_i h <;> simp only [h,ite_true,ite_false] at run ⊢
    · obtain ⟨i,add,run⟩ := bound run
      steps run
      cases ok_inj run
      exact (Straight.pass add _).trans ((Straight.pass rfl _).trans rfl)
    · exact u32_multibyte_like r _ _ run

theorem u64_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.u64 r) (bald_wasm_parse.bald_wasm_binary.binary.Reader.u64 (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.u64 at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.u64
  obtain ⟨⟨o,q⟩,number,run⟩ := bound run
  refine (Straight.pass (number_like number) _).trans ?_
  cases o with
  | Err e =>
    replace run := (Straight.pass (miss64 e) _).symm.trans run
    obtain ⟨e',is⟩ : ∃ e', carry (T := Std.U64) (.Err e) = .Err e' := by cases e <;> exact ⟨_,rfl⟩
    rw [is]
    refine (Straight.pass (miss64' e') _).trans ?_
    cases ok_inj run; rfl
  | Ok v => steps run; cases ok_inj run; rfl

theorem blob_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.blob r) (bald_wasm_parse.bald_wasm_binary.binary.Reader.blob (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.blob at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.blob
  obtain ⟨⟨o,s⟩,number,run⟩ := bound run
  refine (Straight.pass (u32_like r _ _ number) _).trans ?_
  cases o with
  | Err e => refused run
  | Ok v => steps run; exact take_like (back s) _ _ _ run

theorem name_ref_like (r : Reader) : Like (bald_wasm_archive.bald_wasm_binary.binary.Reader.name_ref r)
    (bald_wasm_parse.bald_wasm_binary.binary.Reader.name_ref (there r)) := by
  intro x r' run
  unfold bald_wasm_parse.bald_wasm_binary.binary.Reader.name_ref at run
  unfold bald_wasm_archive.bald_wasm_binary.binary.Reader.name_ref
  obtain ⟨⟨o,s⟩,number,run⟩ := bound run
  refine (Straight.pass (blob_like r _ _ number) _).trans ?_
  cases o with
  | Err e => refused run
  | Ok v =>
    steps run
    obtain ⟨o,text,run⟩ := bound run
    refine (Straight.pass text _).trans ?_
    cases o with
    | Continue v => cases ok_inj run; rfl
    | Break e =>
      cases e with
      | Ok v => cases v
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bald_wasm_parse.anyhow.Error.Insts.CoreConvertFrom,
          bald_wasm_parse.anyhow.Error.Insts.CoreConvertFrom.from] at run
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,bald_wasm_archive.anyhow.Error.Insts.CoreConvertFrom,
          bald_wasm_archive.anyhow.Error.Insts.CoreConvertFrom.from]
        obtain ⟨rfl,rfl⟩ := run
        exact ⟨rfl,rfl⟩

/-! ## What the readers do -/

/-- An accepted value and the reader after it. -/
def Gave {α β : Type} (is : β → α → Prop) (x : core.result.Result β bald_wasm_archive.anyhow.Error × Reader) (r : WasmParse.Reader) (w : α) : Prop :=
  ∃ v, x = (.Ok v,back r) ∧ is v w

theorem Like.meets {α β : Type} {r : Reader} {g : Get α} {is : β → α → Prop} {run run'} (l : Like run run') (h : Meets (there r) g (WasmParse.Gives is) Fails run') :
    Meets (there r) g (Gave is) Fails run := by
  intro w q read
  obtain ⟨⟨x,s⟩,ran,⟨r',same,at_,v,e,ok_⟩ | ⟨e,s',b⟩⟩ := h w q read
  · cases e
    exact ⟨_,l _ _ ran,.inl ⟨_,same,at_,v,rfl,ok_⟩⟩
  · cases b
    exact ⟨_,l _ _ ran,.inr ⟨e,_,rfl⟩⟩

theorem step {α β γ ρ : Type} {r : Reader} {g : Get α} {is : β → α → Prop} {run} {f : α → Get γ} {good : ρ → WasmParse.Reader → γ → Prop} {bad : ρ → Prop}
    {K : core.result.Result β bald_wasm_archive.anyhow.Error × Reader → Result ρ} (h : Meets (there r) g (Gave is) Fails run)
    (more : ∀ v s w, s.bytes = r.bytes → is v w → Meets (there s) (f w) good bad (K (.Ok v,s)))
    (stop : ∀ e s, ∃ x, K (.Err e,s) = ok x ∧ bad x) : Meets (there r) (g >>= f) good bad (Bind.bind run K) :=
  h.then (by rintro _ r' w same ⟨v,rfl,vw⟩; exact more v (back r') w same vw) (by rintro _ ⟨e,s,rfl⟩; exact stop e s)

theorem byte_meets (r : Reader) : Meets (there r) Get.byte (Gave fun v w => raw v = w) Fails (bald_wasm_archive.bald_wasm_binary.binary.Reader.byte r) :=
  (byte_like r).meets (WasmParse.byte_reads _).meets
theorem u32_meets (r : Reader) : Meets (there r) Codec.u32.get (Gave WasmParse.Same) Fails (bald_wasm_archive.bald_wasm_binary.binary.Reader.u32 r) :=
  (u32_like r).meets (WasmParse.u32_reads _).meets
theorem u64_meets (r : Reader) : Meets (there r) (Codec.unsigned 64).get (Gave WasmParse.Same64) Fails (bald_wasm_archive.bald_wasm_binary.binary.Reader.u64 r) :=
  (u64_like r).meets (WasmParse.u64_reads _).meets
theorem blob_meets (r : Reader) : Meets (there r) Codec.blob.get (Gave fun (v : Slice Std.U8) w => bytes v.val = w) Fails (bald_wasm_archive.bald_wasm_binary.binary.Reader.blob r) :=
  (blob_like r).meets (WasmParse.blob_reads _).meets
theorem name_meets (r : Reader) : Meets (there r) Codec.name.get (Gave fun v w => named v = w) Fails (bald_wasm_archive.bald_wasm_binary.binary.Reader.name_ref r) :=
  (name_ref_like r).meets (WasmParse.name_meets _)
end WasmScan
