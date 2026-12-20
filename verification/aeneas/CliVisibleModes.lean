import CliStartupRefines
import CliModeRefines
import CliSwitchRefines

open Aeneas Aeneas.Std Result bald_driver_options bald_args_parse_a.bald_args_output_mode
open CliStartup CliDriver.Extracted CliMode CliMode.Extracted
open bald_args_parse_a.bald_args_spelling.link_mode

/-! Compose the option iterator, production link-mode dispatch and ELF resolver.
The projection assumes normalized heads reach the mode handler. It observes
only output-kind decisions, including their exact first error. -/
namespace CliVisibleModes
open bald_args_parse_a.bald_args_elf

def request : LinkMode → Option Kind
  | .Pie => some .pie
  | .Executable => some .exe
  | .Shared _ => some .shared
  | .Relocatable _ => some .reloc
  | .Archive | .Dynamic | .Static => none

/-- Output-kind meaning for each spelling, independently of the Rust tags.
Search-only flags have no output request. -/
def modes : List (Str × Option Kind) :=
  [(toStr "-static", none), (toStr "--static", none),
   (toStr "-Bstatic", none), (toStr "-dn", none), (toStr "-non_shared", none),
   (toStr "-Bdynamic", none), (toStr "-dy", none), (toStr "-call_shared", none),
   (toStr "-pie", some .pie), (toStr "--pic-executable", some .pie),
   (toStr "-no-pie", some .exe), (toStr "--no-pie", some .exe),
   (toStr "-nopie", some .exe), (toStr "--nopie", some .exe),
   (toStr "-shared", some .shared), (toStr "--shared", some .shared),
   (toStr "-Bshareable", some .shared), (toStr "--dll", some .shared),
   (toStr "-r", some .reloc), (toStr "--relocatable", some .reloc),
   (toStr "-i", some .reloc), (toStr "-Ur", some .reloc)]

def lookup (w : Str) : List (Str × Option Kind) → Option Kind
  | [] => none
  | (key, k) :: rest => if w = key then k else lookup w rest

def reference (x : String) := lookup (word x) modes

theorem projection (x : String) :
    (CliSwitch.Extracted.lookup (word x) CliSwitch.Extracted.catalogue).bind request = reference x := by
  have aux (entries : List (Str × LinkMode)) :
      (CliSwitch.Extracted.lookup (word x) entries).bind request =
        lookup (word x) (entries.map fun e => (e.1, request e.2)) := by
    induction entries with
    | nil => rfl
    | cons pair rest ih =>
      rcases pair with ⟨key, tag⟩
      by_cases h : word x = key <;> simp [CliSwitch.Extracted.lookup, lookup, ih, h]
  exact aux _

abbrev Answer := core.result.Result OutputKind Str

/-- The handler returns the right tag even on a conflict. It makes
exactly the prescribed selection, with no writes for a search switch
or a word that belongs to a later handler. -/
theorem dispatch (s : OutputMode) (w : Str) (macho : Bool) :
    bald_args_parse_a.link_mode.dispatch s w macho =
      (match CliSwitch.Extracted.lookup w CliSwitch.Extracted.catalogue with
      | none => ok (none, s)
      | some tag => do
        let (outcome, next) ← (match request tag with
          | some k => s.select (kind k) macho
          | none => ok (.Ok (), s))
        ok (some (tag, outcome), next)) := by
  rw [bald_args_parse_a.link_mode.dispatch, CliSwitch.Extracted.classify]
  cases CliSwitch.Extracted.lookup w CliSwitch.Extracted.catalogue with
  | none => simp [core.option.Try.branch, core.option.FromResidual.from_residual]
  | some tag => cases tag <;> simp [core.option.Try.branch, request, kind]

def consume (s : OutputMode) : List (Str × List Str) → Result Answer
  | [] => s.resolve false
  | (w, _) :: rest => do
    let (handled, next) ← bald_args_parse_a.link_mode.dispatch s w false
    match handled with
    | some (_, .Err e) => ok (.Err e)
    | _ => consume next rest

theorem visible (s : OutputMode) (gs : List CliGroups.Group) :
    consume s (gs.map (encoded word)) =
      applyAll s ((gs.map CliGroups.Group.head).filterMap reference) := by
  induction gs generalizing s with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons, encoded, consume, dispatch, List.filterMap_cons]
    rw [← projection g.head]
    cases CliSwitch.Extracted.lookup (word g.head) CliSwitch.Extracted.catalogue with
    | none => simp [ih]
    | some tag =>
      cases h : request tag with
      | none => simp [h, ih]
      | some k =>
        simp [h, applyAll, ih]
        congr 1
        funext pair
        rcases pair with ⟨outcome, next⟩
        cases outcome <;> simp

def grammar (lld : Bool) : Driver := if lld then .Elf else .Gnu

def inspect {μ : Type} [scan.Arity μ] (lld : Bool) (args : Slice Str) : Result Answer := do
  let opts ← scan.Options.new args (grammar lld)
  let groups ← collect opts (args.val.length + 1)
  let s ← OutputMode.new lld
  consume s groups

def read (table : Table) (lld : Bool) (args : Slice Str) : Result Answer :=
  let _ : scan.Arity Unit := ⟨fun d w v => ok (table d w v)⟩
  inspect lld args

def heads (table : Table) (lld : Bool) (ws : List String) :=
  (CliGroups.split (width table (grammar lld)) ws).options.map CliGroups.Group.head

/-- All words are represented using CliStartup.word. For UTF-8 strings up
to the extraction bound this is the exact byte representation. -/
private theorem project {μ : Type} [scan.Arity μ] (table : Table)
    (counts : ∀ d x y, scan.operand_count d (word x) (Option.map word y) = ok (table d (word x) (y.map word))) (lld : Bool) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) :
    let ks := (heads table lld ws).filterMap reference
    inspect lld (argsOf ws fits) =
      ok (match firstConflict lld [] ks with
        | some e => .Err (message e)
        | none => resolved (finish (describe lld ks.reverse))) := by
  let d := grammar lld
  let args := argsOf ws fits
  have scanAll := CliDriver.Extracted.partition word (width table d) separator d
    (fun x y => ⟨_, counts d x y, rfl⟩)
    ws ⟨args, 0#usize, d⟩ (args.val.length + 1) rfl (by simp [args, argsOf])
      (by simp [args, argsOf])
  simp only [inspect, start, bind_ok]
  rw [scanAll, bind_ok]
  simp only [visible]
  exact CliMode.Extracted.from_requests lld ((heads table lld ws).filterMap reference)

theorem decision (table : Table) (lld : Bool) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) :
    let ks := (heads table lld ws).filterMap reference
    read table lld (argsOf ws fits) =
      ok (match firstConflict lld [] ks with
        | some e => .Err (message e)
        | none => resolved (finish (describe lld ks.reverse))) := by
  let _ : scan.Arity Unit := ⟨fun d w v => ok (table d w v)⟩
  exact project table (fun _ _ _ => rfl) lld ws fits

/-- The startup scanner uses the extracted operand-count function and
the same table searches as the driver and response-quoting proof. -/
theorem production {σ : Type} [CliWidths.Tables σ] (lld : Bool) (ws : List String)
    (fits : ws.length ≤ Std.Usize.max) :
    let _ : scan.Arity Unit := CliWidths.implementation
    let ks := (heads CliWidths.table lld ws).filterMap reference
    inspect lld (argsOf ws fits) =
      ok (match firstConflict lld [] ks with
        | some e => .Err (message e)
        | none => resolved (finish (describe lld ks.reverse))) := by
  let _ : scan.Arity Unit := CliWidths.implementation
  exact project CliWidths.table CliStartup.realizes lld ws fits

theorem same (table : Table) (lld : Bool) (ws vs : List String)
    (left : ws.length ≤ Std.Usize.max) (right : vs.length ≤ Std.Usize.max)
    (h : heads table lld ws = heads table lld vs) :
    read table lld (argsOf ws left) = read table lld (argsOf vs right) := by
  rw [decision, decision, h]

/-- At any visible head, replace its whole value list. An optional
operand may even appear or disappear if both arity checks agree. -/
theorem values (table : Table) (lld : Bool) (pre : List String) (x : String) (a b rest : List String)
    (left : (pre ++ x :: (a ++ rest)).length ≤ Std.Usize.max)
    (right : (pre ++ x :: (b ++ rest)).length ≤ Std.Usize.max)
    (boundary : pre.length ∈ CliGroups.cuts 0
      (CliGroups.split (width table (grammar lld)) (pre ++ x :: (a ++ rest))).options)
    (head : x ≠ "--")
    (ha : width table (grammar lld) x (a ++ rest).head? = a.length)
    (hb : width table (grammar lld) x (b ++ rest).head? = b.length) :
    read table lld (argsOf (pre ++ x :: (a ++ rest)) left) =
      read table lld (argsOf (pre ++ x :: (b ++ rest)) right) :=
  same table lld _ _ left right (CliGroups.change_values _ pre x a b rest boundary head ha hb)

/-- This is a property of the scan. The ELF LLD parser separately
rejects a visible separator before resolving its final output mode. -/
theorem stopped (table : Table) (lld : Bool) (pre a b : List String)
    (left : (pre ++ "--" :: a).length ≤ Std.Usize.max)
    (right : (pre ++ "--" :: b).length ≤ Std.Usize.max)
    (boundary : pre.length ∈ CliGroups.cuts 0
      (CliGroups.split (width table (grammar lld)) (pre ++ "--" :: a)).options) :
    read table lld (argsOf (pre ++ "--" :: a) left) =
      read table lld (argsOf (pre ++ "--" :: b) right) :=
  same table lld _ _ left right (CliGroups.after_stop _ pre a b boundary)

end CliVisibleModes
