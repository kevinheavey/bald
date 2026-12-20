import CliErrors
import CliText

/-! Resolve each recognized word to its error destination. The specification
is over the original bytes, including any attached operand. ELF and MinGW
keys are case-sensitive. COFF ignores ASCII case after its first slash or
dash. A forwarded MinGW word uses the same destination as its COFF alias. -/
open Aeneas Aeneas.Std Result bald_args_parser bald_args_parser.bald_args_last_wins CliText core.str.pattern

namespace CliSlot

abbrev Key := List Std.U8

def elfNames : List Str :=
  [toStr "color-diagnostics", toStr "compress-debug-sections", toStr "error-limit",
   toStr "hash-style", toStr "image-base", toStr "lto-partitions",
   toStr "opt-remarks-hotness-threshold", toStr "orphan-handling", toStr "package-metadata",
   toStr "rsp-quoting", toStr "sort-section", toStr "target2", toStr "thinlto-jobs",
   toStr "threads", toStr "time-trace-granularity"]

def translations : List (Str × Str) :=
  [(toStr "file-alignment", toStr "filealign"), (toStr "image-base", toStr "base"),
   (toStr "section-alignment", toStr "align"), (toStr "subsystem", toStr "subsystem"),
   (toStr "threads", toStr "threads")]

def coffNames : List Str :=
  [toStr "guard", toStr "lldemit", toStr "lldltocachepolicy", toStr "machine", toStr "manifest",
   toStr "manifestuac", toStr "osversion", toStr "pdbpagesize", toStr "timestamp", toStr "version"]
   ++ translations.map Prod.snd

def foldCase (key : Key) : List Nat :=
  key.map (fun b => if 65 ≤ b.val ∧ b.val ≤ 90 then b.val + 32 else b.val)

def find (key : Key) : List (Str × Str) → Option Str
  | [] => none
  | (k, dest) :: rest => if key = bytes k then some dest else find key rest

def folded (key : Key) : List Str → Option Str
  | [] => none
  | k :: rest =>
    if foldCase key = foldCase (bytes k) then some k else folded key rest

def direct (key : Key) := find key (elfNames.map (fun n => (n,n)))

def mingw (key : Key) := find key
  ((toStr "error-limit", toStr "error-limit") :: (toStr "icf", toStr "icf") :: translations)

private theorem distribute {p : Prop} [Decidable p] (a b : Option Str) :
    ok (if p then a else b) = (if p then ok a else ok b) := by
  split <;> rfl

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

theorem elf_table (key : Str) : elf key = ok (direct (bytes key)) := by
  simp only [elf, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, same,
    direct, elfNames, List.map_cons, List.map_nil, find, distribute]

theorem translated_table (key : Str) : translated key = ok (find (bytes key) translations) := by
  simp only [translated, core.str.traits.PartialEqStr.eq, bind_ok, decide_eq_true_eq, same,
    translations, find, distribute]

private theorem eqFold (a b : Str) :
    core.str.Str.eq_ignore_ascii_case a b = ok (decide (foldCase (bytes a) = foldCase (bytes b))) := by
  rfl

theorem coff_table (key : Str) : coff key = ok (folded (bytes key) coffNames) := by
  simp only [coff, eqFold, bind_ok, decide_eq_true_eq, PDB_PAGE_SIZE, coffNames, translations,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, folded, distribute]

private theorem delimiter (w : Str) (c : Char) (b : Std.U8) (byte : character c = [b]) :
    ∃ t, before w c = ok t ∧ bytes t = (bytes w).takeWhile (· != b) := by
  obtain ⟨v, call, parts⟩ := CliText.split w c b byte
  unfold partition at parts
  split at parts
  · cases v with
    | none => contradiction
    | some p =>
      rcases p with ⟨t,u⟩
      exact ⟨t, by simp [before, call], (Prod.mk.inj (Option.some.inj parts)).1⟩
  · rename_i absent
    have none := Option.map_eq_none_iff.mp parts
    refine ⟨w, by simp [before, call, none], ?_⟩
    have all (xs : Key) (h : b ∉ xs) : xs.takeWhile (· != b) = xs := by
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp at h
        have keep : (a != b) = true := by simp [Ne.symm h.1]
        simp [List.takeWhile, keep, ih h.2]
    exact (all _ absent).symm


private theorem dash : character '-' = [45#u8] := by decide +kernel
private theorem slash : character '/' = [47#u8] := by decide +kernel
private theorem colon : character ':' = [58#u8] := by decide +kernel
private theorem equalsSign : character '=' = [61#u8] := by decide +kernel

def begins (s : Key) (p : Str) := (bytes p).isPrefixOf s

def unix (arg : Key) (pe : Bool) : Option Str :=
  let body := arg.dropWhile (· == 45#u8)
  let k := body.takeWhile (· != 61#u8)
  if !([45#u8].isPrefixOf arg) then none
  else if begins arg (toStr "-O") then some (toStr "O")
  else if begins body (toStr "lto-O") && (pe || begins arg (toStr "--")) then some (toStr "lto-O")
  else if begins arg (toStr "--lto-CGO") then some (toStr "lto-CGO")
  else if pe then mingw k else direct k

def coffArg (arg : Key) : Option Str :=
  if begins arg (toStr "--rsp-quoting=") then some (toStr "rsp-quoting")
  else if arg.head? = some 47#u8 ∨ arg.head? = some 45#u8 then
    let k := arg.tail.takeWhile (· != 58#u8)
    if foldCase k = foldCase (bytes (toStr "brepro")) then some (toStr "timestamp")
    else folded k coffNames
  else none

def lookup (arg : Str) : Grammar → Option Str
  | .Coff => coffArg (bytes arg)
  | .ElfLld => unix (bytes arg) false
  | .MingwLld => unix (bytes arg) true

deriving instance DecidableEq for Grammar

private theorem compareGrammar (a b : Grammar) :
    Grammar.Insts.CoreCmpPartialEqGrammar.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [Grammar.Insts.CoreCmpPartialEqGrammar.eq,
    Discriminant.read_discriminant, Grammar.read_discriminant]

private theorem unixWord (arg : Str) (g : Grammar) (outside : g ≠ .Coff) :
    slot arg g = ok (unix (bytes arg) (decide (g = .MingwLld))) := by
  obtain ⟨body, strip, bs⟩ := trim arg '-' 45#u8 dash
  obtain ⟨key, read, ks⟩ := delimiter body '=' 61#u8 equalsSign
  simp only [slot, compareGrammar, bind_ok, decide_eq_true_eq, outside, ↓reduceIte,
    startsChar, dash, starts, strip, read, core.str.traits.PartialEqStr.eq, same,
    translated_table, elf_table, unix, begins, mingw, find, ks, bs]
  split_ifs <;> simp_all [-List.isPrefixOf_iff_prefix]


private def introduced (arg : Key) : Prop :=
  arg.head? = some 47#u8 ∨ arg.head? = some 45#u8

private theorem introducer (arg : Str) :
    let read := core.str.Str.strip_prefix (PatternArrayChar 2#usize) arg
      (Array.make 2#usize ['/', '-'])
    (introduced (bytes arg) → ∃ v, read = ok (some v) ∧ bytes v = (bytes arg).tail) ∧
    (¬ introduced (bytes arg) → read = ok none) := by
  have check (xs : Key) :
      width [[47#u8], [45#u8]] xs = if xs.head? = some 47#u8 ∨ xs.head? = some 45#u8
        then some 1 else none := by
    cases xs with
    | nil => simp [width]
    | cons a xs =>
      by_cases s : a = 47#u8
      · subst a; simp [width]
      · by_cases d : a = 45#u8
        · subst a; simp [width]
        · simp [width, s, d, Ne.symm s, Ne.symm d]
  simp [core.str.Str.strip_prefix, Array.make, slash, dash, check, introduced, bytes]
  simp [Str.dropBytes]

private theorem coffWord (arg : Str) : slot arg .Coff = ok (coffArg (bytes arg)) := by
  obtain ⟨present, absent⟩ := introducer arg
  simp only [slot, compareGrammar, bind_ok, decide_eq_true_eq, ↓reduceIte, starts,
    coffArg, begins]
  split
  · rfl
  · split
    · rename_i yes
      obtain ⟨v, strip, vs⟩ := present yes
      obtain ⟨key, read, ks⟩ := delimiter v ':' 58#u8 colon
      simp only [strip, core.option.Try.branch, bind_ok, read, eqFold, decide_eq_true_eq,
        coff_table, ks, vs, distribute]
    · rename_i no
      simp [absent no, core.option.Try.branch, core.option.FromResidual.from_residual]

theorem classify (arg : Str) (g : Grammar) : slot arg g = ok (lookup arg g) := by
  cases g with
  | Coff => exact coffWord arg
  | ElfLld => exact unixWord arg .ElfLld (by decide)
  | MingwLld => exact unixWord arg .MingwLld (by decide)

end CliSlot
