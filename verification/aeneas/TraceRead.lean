import ElfFormat
import LinkFields
import LoopRounds
import Sframe

/-! What a successful run of Bald's reader for stack traces says about the section, in the terms of the reader of the claim (`Relr.Elf`).
The files of the claim are little-endian. -/
open Aeneas Aeneas.Std Result
open bald_sframe
namespace TraceRead
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false

/-- The bytes of a section as the claim sees them. -/
def file (r : Reader) : ByteArray := LinkBytes.bytes r.bytes.val

theorem file_size (r : Reader) : (file r).size = r.bytes.val.length := LinkBytes.bytes_size _

/-- The steps before a result succeed, too. -/
theorem bound {m : Result α} {f : α → Result β} {y : β} (ran : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using ran⟩
  | vis e k => simp at ran
  | div => simp at ran

theorem ok_inj {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

/-- After `?` the call has returned a value. -/
theorem tried {r : core.result.Result α ε} {k : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α → Result (core.result.Result β String)}
    {y : β} (ran : (core.result.Result.Insts.CoreOpsTry.branch r >>= k) = ok (.Ok y)) (stop : ∀ e, k (.Break e) ≠ ok (.Ok y)) :
    ∃ v, r = .Ok v ∧ k (.Continue v) = ok (.Ok y) := by
  cases r with
  | Ok v => exact ⟨v,rfl,by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran⟩
  | Err e => exact absurd (by simpa [core.result.Result.Insts.CoreOpsTry.branch] using ran) (stop _)

/-- An error stays one. -/
theorem residual_err {F : Type} {f : core.convert.From String F} {e : core.result.Result Never F} {y : β} :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual β f e ≠ ok (.Ok y) := by
  intro ran
  cases e with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual] at ran
    obtain ⟨_,_,no⟩ := bound ran
    cases ok_inj no

/-- A number of the section, in the byte order of its target. -/
def num (r : Reader) (p n : Nat) : Nat := (⟨8,r.big_endian⟩ : Relr.Elf.Format).number (file r) p n

theorem unsigned_snoc (l : List Std.U8) (x : Std.U8) : Stub.unsigned (l++[x]) = Stub.unsigned l+256^l.length*x.val := by
  induction l with
  | nil => simp [Stub.unsigned]
  | cons y l ih => simp only [List.cons_append,Stub.unsigned,ih,List.length_cons,Nat.pow_succ,Nat.mul_add,Nat.add_assoc]; ring

theorem byte_at (l : List Std.U8) (p : Nat) (h : p < l.length) : Relr.Elf.bytes (LinkBytes.bytes l) p = l[p].val := by
  have one := LinkFields.number_unsigned l p 1 (by omega)
  simpa [Stub.unsigned,Relr.Elf.number,Relr.Store.read,Relr.value,Stub.field,List.take_one,List.head?_drop,h] using one

/-- A number with its high byte first. -/
theorem big_unsigned (l : List Std.U8) (n : Nat) : ∀ p v, p+n ≤ l.length →
    Relr.Elf.bigNumber (LinkBytes.bytes l) p n v = 256^n*v+Stub.unsigned (Stub.field l p n).reverse := by
  induction n with
  | zero => intro p v _; simp [Relr.Elf.bigNumber,Stub.field,Stub.unsigned]
  | succ n ih =>
    intro p v fit
    have split_ : Stub.field l p (n+1) = l[p] :: Stub.field l (p+1) n := by
      simp only [Stub.field]; rw [List.drop_eq_getElem_cons (by omega),List.take_succ_cons]
    have long : (Stub.field l (p+1) n).length = n := by simp [Stub.field]; omega
    rw [Relr.Elf.bigNumber,ih _ _ (by omega),split_,List.reverse_cons,unsigned_snoc,List.length_reverse,long,byte_at l p (by omega)]
    ring

/-- A field that Bald reads lies in the section. -/
theorem number_ok {N : Std.Usize} {r : Reader} {p : Std.Usize} {a : Array Std.U8 N} (room : p.val+N.val ≤ Std.Usize.max)
    (ran : Reader.field N r p = ok (.Ok a)) : p.val+N.val ≤ (file r).size ∧ Stub.unsigned a.val = num r p N := by
  obtain ⟨i,sum,wraps,at_⟩ := Straight.plusSize p N room
  unfold Reader.field at ran
  simp only [sum,wraps,lift,bind_ok] at ran
  obtain ⟨o,got,ran⟩ := bound ran
  simp only [core.slice.Slice.get,core.slice.index.SliceIndexRangeUsizeSlice.get] at got
  split at got
  · rename_i both
    cases ok_inj got
    have fit : p.val+N.val ≤ r.bytes.val.length := by have := both.2; scalar_tac
    refine ⟨by rw [file_size]; exact fit,?_⟩
    simp only [core.option.Option.ok_or,bind_ok] at ran
    obtain ⟨v,is,ran⟩ := tried ran fun _ => residual_err
    cases is
    obtain ⟨b,copy,same⟩ := Stub.array (n := N) (.from (r.bytes.val.slice p i) (by scalar_tac)) (by simp [List.slice,at_]; omega)
    have same : b.val = Stub.field r.bytes.val p.val N.val := by rw [same]; simp [List.slice,Stub.field,at_]
    simp only [copy,bind_ok,core.result.Result.unwrap] at ran
    unfold num Relr.Elf.Format.number
    split at ran
    · rename_i big
      rw [ite_eq_left big]
      have turned : a.val = b.val.reverse := by
        cases ok_inj ran
        have long : (core.slice.Slice.reverse (Array.to_slice b)).val.length = N.val := by simp [core.slice.Slice.reverse,Array.to_slice]
        simp only [Array.to_slice_mut,Array.from_slice]
        simp [core.slice.Slice.reverse,Array.to_slice]
      rw [turned,same,file,big_unsigned _ _ _ _ fit]; simp
    · rename_i little
      rw [ite_eq_right little]
      cases ok_inj ran
      rw [same]; exact (LinkFields.number_unsigned _ _ _ fit).symm
  · cases ok_inj got
    simp only [core.option.Option.ok_or,bind_ok] at ran
    obtain ⟨v,is,_⟩ := tried ran fun _ => residual_err
    cases is

theorem num_one (r : Reader) (p : Nat) : num r p 1 = Relr.Elf.bytes (file r) p := by
  unfold num Relr.Elf.Format.number
  split <;> simp [Relr.Elf.bigNumber,Relr.Elf.number,Relr.Store.read,Relr.value]

theorem u8_ok {r : Reader} {p : Std.Usize} {v : Std.U8} (room : p.val+1 ≤ Std.Usize.max)
    (ran : Reader.u8 r p = ok (.Ok v)) : p.val+1 ≤ (file r).size ∧ v.val = Relr.Elf.bytes (file r) p := by
  unfold Reader.u8 at ran
  obtain ⟨o,got,ran⟩ := bound ran
  obtain ⟨a,is,last⟩ := tried ran fun _ => residual_err
  subst is
  clear ran
  rename' last => ran
  obtain ⟨fit,same⟩ := number_ok room got
  obtain ⟨w,item,ran⟩ := bound ran
  cases core.result.Result.Ok.inj (ok_inj ran)
  obtain ⟨b,again,one⟩ := Stub.at_byte a 0#usize (by decide)
  rw [item] at again
  cases ok_inj again
  refine ⟨fit,?_⟩
  have whole : a.val = [v] := by rw [← one]; simp [Stub.field]
  rw [whole] at same
  rw [← num_one]; simpa [Stub.unsigned] using same

theorem u16_ok {r : Reader} {p : Std.Usize} {v : Std.U16} (room : p.val+2 ≤ Std.Usize.max)
    (ran : Reader.u16 r p = ok (.Ok v)) : p.val+2 ≤ (file r).size ∧ v.val = num r p 2 := by
  unfold Reader.u16 at ran
  obtain ⟨o,got,ran⟩ := bound ran
  obtain ⟨a,is,last⟩ := tried ran fun _ => residual_err
  subst is
  clear ran
  rename' last => ran
  obtain ⟨fit,same⟩ := number_ok room got
  simp only [lift,bind_ok] at ran
  cases core.result.Result.Ok.inj (ok_inj ran)
  exact ⟨fit,(Stub.word16 a).trans same⟩

theorem u32_ok {r : Reader} {p v : Std.Usize} (room : p.val+4 ≤ Std.Usize.max)
    (ran : Reader.u32 r p = ok (.Ok v)) : p.val+4 ≤ (file r).size ∧ v.val = num r p 4 := by
  unfold Reader.u32 at ran
  obtain ⟨o,got,ran⟩ := bound ran
  obtain ⟨a,is,last⟩ := tried ran fun _ => residual_err
  subst is
  clear ran
  rename' last => ran
  obtain ⟨fit,same⟩ := number_ok room got
  simp only [lift,bind_ok] at ran
  cases core.result.Result.Ok.inj (ok_inj ran)
  refine ⟨fit,?_⟩
  calc _ = (core.num.U32.from_le_bytes a).val := by simp
    _ = _ := (Stub.word32 a).trans same

end TraceRead
