import PePadding

/-! `/base:ADDRESS[,SIZE]`: the address is the number before the first comma. -/
open Aeneas Aeneas.Std Result bald_args_pe_values
open CliText CliNumeric
namespace PeBase
set_option linter.unusedSimpArgs false

/-- What lld-link reads as the address. -/
def front (word : Str) : List Std.U8 := (bytes word).takeWhile (· != 44#u8)

/-- The option stores an address exactly if the front spells it, in any radix, up to the last 64-bit one. -/
theorem base_exact (word : Str) (edges : ∀ s, bytes s = front word → AsciiEdges s) (address : Std.U64) :
    ∃ r, numbers false word = ok r ∧
      (r = .Ok (address,none) ↔ PePadding.number ((front word).map UScalar.val) = some address.val) := by
  have comma : core.str.pattern.character ',' = [44#u8] := by decide +kernel
  obtain ⟨v,run,is⟩ := CliText.split word ',' 44#u8 comma
  have cut : bytes (core.option.Option.unwrap_or v (word,toStr "")).1 = front word := by
    unfold partition at is
    split at is
    · rename_i found
      cases v with
      | none => simp at is
      | some p => simp at is; exact is.1
    · rename_i absent
      cases v with
      | some p => simp at is
      | none =>
        have all : ∀ b ∈ bytes word, (b != 44#u8) = true := by
          intro b h; simp only [bne_iff_ne]; rintro rfl; exact absent h
        simpa [core.option.Option.unwrap_or,front] using (List.takeWhile_append_of_pos (l₂ := []) all).symm
  rcases p : core.option.Option.unwrap_or v (word,toStr "") with ⟨first,rest⟩
  rw [p] at cut
  have cut : bytes first = front word := cut
  obtain ⟨o,read,exact_⟩ := PePadding.reads first (edges first cut) address
  have code_ : PePadding.code first = (front word).map UScalar.val := by rw [← cut]
  rw [code_] at exact_
  rw [← exact_]
  have start (f : Str × Str → Result (core.result.Result (Std.U64 × Option Std.U64) anyhow.Error)) :
      (do let o ← core.str.Str.split_once core.str.pattern.PatternChar word ','
          let q ← lift (core.option.Option.unwrap_or o (word,toStr ""))
          f q) = f (first,rest) := by
    refine (Straight.pass run _).trans ((Straight.pass (x := (first,rest)) (congrArg ok p) _).trans rfl)
  unfold numbers
  refine ⟨match o with | some n => .Ok (n,none) | none => .Err (),(start _).trans ?_,by cases o <;> simp⟩
  have parsed : number first = ok (match o with | some n => .Ok n | none => .Err ()) := by
    unfold number
    refine (Straight.pass read _).trans ?_
    cases o with
    | some n => rfl
    | none =>
      simp only [core.option.Option.ok_or_else]
      refine (Straight.pass (x := ()) ?_ _).trans rfl
      exact (Straight.pass rfl _).trans ((Straight.pass rfl _).trans ((Straight.pass rfl _).trans rfl))
  refine (Straight.pass parsed _).trans ?_
  cases o <;> simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame]

/-- `/base:0x140000000,0x1000` -/
theorem base_example : numbers false (toStr "0x140000000,0x1000") = ok (.Ok (0x140000000#u64,none)) := by
  have front_ : front (toStr "0x140000000,0x1000") = bytes (toStr "0x140000000") := by decide +kernel
  obtain ⟨r,run,is⟩ := base_exact (toStr "0x140000000,0x1000")
    (fun s h => by rw [CliText.same.mpr (h.trans front_)]; exact ascii_edges _ _) 0x140000000#u64
  rw [run,is.mpr (by decide +kernel)]

#print axioms base_exact
#print axioms base_example
end PeBase
