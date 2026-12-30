import WasmScanSymbol
import WasmParseLists

/-! The symbol table of an archive member. -/
open Aeneas Aeneas.Std Result
open PartialLoop (bound)
open LinkBytes (bytes raw)
open CoreLink (Get Codec)
open WasmParse (Meets Fails named Same Same64 input)
open WasmLink (symbolEntry)
open WasmLink.Parse (get_bind get_check get_pure get_fail)
namespace WasmScan
set_option linter.unusedSimpArgs false

variable {σ : Type} [bald_wasm_archive.Foreign σ] [bald_wasm_archive.Calls σ]

/-! ## Readers end within their bytes -/

def Ends {α : Type} (g : Get α) : Prop := ∀ (b : ByteArray) (p : Nat) (w : α) (q : Nat), g b p = .ok (w,q) → p ≤ b.size → q ≤ b.size

theorem Ends.bind {α β : Type} {g : Get α} {f : α → Get β} (h : Ends g) (k : ∀ x, Ends (f x)) : Ends (g >>= f) := by
  intro b p w q read le
  obtain ⟨x,r,one,two⟩ := get_bind.1 read
  exact k x b r w q two (h b p x r one le)

theorem Ends.pure {α : Type} (x : α) : Ends (Pure.pure x : Get α) := by
  intro b p w q read le
  obtain ⟨-,rfl⟩ := get_pure.1 read
  exact le

theorem Ends.fail {α : Type} {reason : String} : Ends (Get.fail reason : Get α) := fun _ _ _ _ read => absurd read get_fail

theorem Ends.check {α : Type} {test : Bool} {reason : String} {f : Unit → Get α} (h : Ends (f ())) : Ends (Get.check test reason >>= f) :=
  fun b p w q read => h b p w q (get_check.1 read).2

theorem Ends.map {α β : Type} {g : Get α} (f : α → β) (h : Ends g) : Ends (f <$> g) := by
  intro b p w q read le
  simp only [Functor.map] at read
  cases e : g b p with
  | error => rw [e] at read; cases read
  | ok x => rw [e] at read; cases read; exact h b p x.1 x.2 e le

theorem ends_unsigned (bits : Nat) (pos : 0 < bits) : Ends (Codec.unsigned bits).get := by
  intro b p w q read _
  obtain ⟨_,k,pos,_,rfl,_,spelled⟩ := (CoreLink.getUnsigned_iff bits pos b p w q).1 read
  have : ∀ (cs : List UInt8) (p : Nat), cs ≠ [] → CoreLink.Spelled b p cs → p + cs.length ≤ b.size := by
    intro cs
    induction cs with
    | nil => intro _ h; exact absurd rfl h
    | cons c cs ih =>
      rintro p - ⟨⟨lt,_⟩,rest⟩
      cases cs with
      | nil => simpa using lt
      | cons d ds => have := ih (p + 1) (by simp) rest; simp at this ⊢; omega
  have := this _ p (by intro e; have := congrArg List.length e; simp at this; omega) spelled
  simpa using this

theorem ends_u32 : Ends Codec.u32.get := ends_unsigned 32 (by decide)

theorem ends_byte : Ends Get.byte := by
  intro b p w q read _
  unfold Get.byte at read
  split at read
  · cases read; omega
  · cases read

theorem ends_bytes (n : Nat) : Ends (Get.bytes n) := by
  intro b p w q read _
  unfold Get.bytes at read
  split at read
  · cases read; assumption
  · cases read

theorem ends_blob : Ends Codec.blob.get := ends_u32.bind ends_bytes

theorem ends_name : Ends Codec.name.get := by
  intro b p w q read le
  obtain ⟨x,r,one,two⟩ := get_bind.1 read
  obtain ⟨-,rfl⟩ := get_pure.1 two
  exact ends_blob b p x r one le

theorem ends_symbol (n : WasmLink.Numbered) : Ends (symbolEntry n) := by
  have indexed kind (is : _root_.Array Nat) f : Ends (WasmLink.indexed n kind is f) := by
    unfold WasmLink.indexed
    refine ends_u32.bind fun i => Ends.bind ?_ fun e => ?_
    · split
      · exact ends_name.map _
      · exact .pure _
    · split
      · exact .pure _
      split
      · exact .fail
      split
      · exact .fail
      · exact .pure _
  unfold symbolEntry
  refine ends_byte.bind fun k => ends_u32.bind fun f => .check ?_
  split
  · exact indexed ..
  · refine ends_name.bind fun z => ?_
    split
    · exact .pure _
    · exact ends_u32.bind fun _ => (ends_unsigned 64 (by decide)).bind fun _ => (ends_unsigned 64 (by decide)).bind fun _ => .pure _
  · exact indexed ..
  · refine .check (ends_u32.bind fun i => ?_)
    unfold WasmLink.Numbered.custom
    split
    · exact .pure _
    · exact .fail
  · exact indexed ..
  · exact indexed ..
  · exact .fail

/-! ## One turn -/

theorem Like.total {α β : Type} {run run'} (l : Like (α := α) run run') {r} {g : Get β} {is} (h : WasmParse.Reads r g is run') : ∃ x s, run = ok (x,s) := by
  obtain ⟨⟨x,s⟩,ran,-⟩ := h
  exact ⟨x,_,l _ _ ran⟩

theorem byte_total (r : Reader) : ∃ x s, bald_wasm_archive.bald_wasm_binary.binary.Reader.byte r = ok (x,s) := (byte_like r).total (WasmParse.byte_reads _)
theorem u32_total (r : Reader) : ∃ x s, bald_wasm_archive.bald_wasm_binary.binary.Reader.u32 r = ok (x,s) := (u32_like r).total (WasmParse.u32_reads _)
theorem name_total (r : Reader) : ∃ x s, bald_wasm_archive.bald_wasm_binary.binary.Reader.name_ref r = ok (x,s) := (name_ref_like r).total (WasmParse.name_ref_reads _)

abbrev State := core.ops.range.Range Std.U32 × Reader × Names

/-- What the loop does with a symbol. -/
def onward (it : core.ops.range.Range Std.U32) (x : Out) : Result (ControlFlow State Out) :=
  match x with
  | (.Ok _,s,v) => ok (.cont (it,s,v))
  | (.Err e,s,v) => ok (.done (.Err e,s,v))

theorem turn_slow {it s names} (total : ∃ x, bald_wasm_archive.archive.symbol s names = ok x) : (do
    let (r,sub1,definitions1) ← bald_wasm_archive.archive.symbol s names
    let cf ← core.result.Result.Insts.CoreOpsTry.branch r
    match cf with
    | core.ops.control_flow.ControlFlow.Continue _ => ok (.cont (it,sub1,definitions1))
    | core.ops.control_flow.ControlFlow.Break residual =>
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Unit (core.convert.FromSame bald_wasm_archive.anyhow.Error) residual
      ok (.done (r1,sub1,definitions1)) : Result (ControlFlow State Out)) = (bald_wasm_archive.archive.symbol s names >>= onward it) := by
  obtain ⟨⟨x,s',v⟩,run⟩ := total
  rw [run]
  cases x with
  | Ok _ => rfl
  | Err e => sorry

end WasmScan
