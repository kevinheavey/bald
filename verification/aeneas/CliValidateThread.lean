import CliValidateRun
import CliThreadRun

/-! Joined ELF worker requests reach the count parser independently of
the packed tables. Validation treats the part before the first equals
as a Bald extension. The complete suffix still belongs to the request. -/
open Aeneas Aeneas.Std Result CliText CliChoice.Extracted core.iter.traits.iterator
namespace CliWidths.Check

attribute [local implicit_reducible] Str
set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

theorem joinedKey (arg key value : Str) (plainKey : 61#u8 ∉ bytes key)
    (joined : bytes arg = bytes key ++ 61#u8 :: bytes value) : before arg = key := by
  apply same.mpr
  simp only [before, bytes, Slice.from_val]
  change (bytes arg).take ((bytes arg).findIdx fun b => decide (b = 61#u8)) = bytes key
  have len : (bytes key).findIdx (fun b => decide (b = 61#u8)) = (bytes key).length := by
    apply List.findIdx_eq_length_of_false
    intro b hit
    exact decide_eq_false (fun h => plainKey (h ▸ hit))
  rw [joined, List.findIdx_append, len]
  simp [List.findIdx_cons]

variable {σ : Type} [Tables σ]

theorem accepted (d : Driver) (w k v : Str) (h : CliNumeric.AsciiEdges w)
    (member : k ∈ common) (plainKey : 61#u8 ∉ bytes k)
    (joined : bytes w = bytes k ++ 61#u8 :: bytes v) :
    validate d w = ok plain := by
  rw [classify d w h]
  simp [verdict, extra, joinedKey w k v plainKey joined, member]

theorem workers (d : Driver) (arg v : Str) (h : CliThreads.attached arg v)
    (edges : CliNumeric.AsciiEdges arg) : validate d arg = ok plain := by
  apply accepted d arg (toStr "--threads") v edges (by decide +kernel) (by decide +kernel)
  have eq : bytes (toStr "--threads=") = bytes (toStr "--threads") ++ [61#u8] := by decide +kernel
  rw [show bytes arg = _ from h, eq]; simp

end CliWidths.Check

open bald_args_spelling bald_args_threads CliMode
namespace CliThreads

theorem checked {σ : Type} [CliWidths.Tables σ] {I : Type} (it : Iterator I Str)
    (i : I) (bfd : Bool) (h : List Kind) (cap : Std.Usize) (old : Selection)
    (arg v : Str) (input : attached arg v) (edges : CliNumeric.AsciiEdges arg) :
    (do
      let word ← CliWidths.Check.run it (.Elf bfd) i true arg arg false
      match word with
      | .prepared w parts c =>
        let (a, m, d) ← dispatch it (mode (!bfd) h) true w c
        match a with
        | .request req =>
          let lld ← m.lld
          let g ← Grammar.select lld true
          let out ← Threads.apply cap old req g
          ok (some (w, parts, d, out))
        | _ => ok none
      | _ => ok none) =
      ok (some (arg, none, (⟨i, none, true⟩ : ArgumentCursor I),
        update old (setting cap (grammar (!bfd) true) (.Count v)))) := by
  have proven := fromWord it i bfd h cap old arg v input edges
  simp only [normalized it i bfd arg v input, bind_ok, uncurry] at proven
  simp only [CliWidths.Check.run, CliWidths.Check.selected, bind_ok, CliDriver.Parser.model,
    CliWidths.Check.dialect, CliWidths.Check.workers _ arg v input edges, CliWidths.Check.plain,
    CliWidths.Check.selectLibrary, CliWidths.Check.library, reduceCtorEq, false_and, or_false,
    ↓reduceIte, normalized it i bfd arg v input, uncurry]
  exact proven

end CliThreads
