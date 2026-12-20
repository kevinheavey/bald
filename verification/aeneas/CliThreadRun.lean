import CliThreadRoute

/-! Follow the attached value from a validated ELF parser word to the
worker state. Any invalid count is returned with its original spelling. -/
open Aeneas Aeneas.Std Result core.iter.traits.iterator
open bald_args_threads bald_args_spelling CliText CliMode
namespace CliThreads

attribute [local implicit_reducible] Str

theorem suffix (arg v : Str) (input : attached arg v) (edges : CliNumeric.AsciiEdges arg) :
    CliNumeric.AsciiEdges v := by
  have len : (bytes (toStr "--threads=")).length = 10 := by decide +kernel
  have eq : Slice.drop arg 10#usize = v := by
    apply Slice.ext
    rw [Slice.getElem!_val_drop, show Slice.val arg = _ from input]
    change (bytes (toStr "--threads=") ++ bytes v).drop 10 = bytes v
    rw [← len, List.drop_left]
  exact eq ▸ CliDriver.Extracted.drop_edges edges 10#usize

def applyCount (h : List Kind) (lld llvm : Bool) (cap : Std.Usize)
    (old : Selection) (req : Request) := do
  let semantics ← (mode lld h).lld
  let g ← Grammar.select semantics llvm
  Threads.apply cap old req g

theorem selectedCount (h : List Kind) (lld llvm : Bool) (cap : Std.Usize)
    (old : Selection) (req : Request) (edges : valid req) :
    applyCount h lld llvm cap old req =
      ok (update old (setting cap (grammar lld llvm) req)) := by
  simp [applyCount, mode, CliRoute.semantics, choose, apply_eq _ _ _ _ edges]

theorem fromWord {σ : Type} [CliWidths.Tables σ] {I : Type} (it : Iterator I Str)
    (i : I) (bfd : Bool) (h : List Kind) (cap : Std.Usize) (old : Selection)
    (arg v : Str) (input : attached arg v) (edges : CliNumeric.AsciiEdges arg) :
    (do
      let ((w, replacement), c) ← bald_args_pe_gnu.ParserDriver.prepare_argument it
        (.Elf bfd) ⟨i, none, true⟩ arg arg false false
      let (a, m, d) ← dispatch it (mode (!bfd) h) true w c
      match a with
      | .request req =>
        let lld ← m.lld
        let g ← Grammar.select lld true
        let out ← Threads.apply cap old req g
        ok (some (w, replacement, d, out))
      | _ => ok none) =
      ok (some (arg, none, (⟨i, none, true⟩ : ArgumentCursor I),
        update old (setting cap (grammar (!bfd) true) (.Count v)))) := by
  have validV : valid (.Count v) := suffix _ _ input edges
  simp only [normalized it i bfd arg v input, bind_ok]
  simp [joinedRoute it h (!bfd) true _ arg v input]
  simp [mode, CliRoute.semantics, choose, apply_eq _ _ _ _ validV]

end CliThreads
