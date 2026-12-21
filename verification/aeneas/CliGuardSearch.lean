import CliGuardSpellings
import CliClusterRun

/-! Dispatch at the parser's second spelling pass. Abbreviation works
on the original argument and preserves an ambiguity as a failure.
Only an unchanged decision proceeds to PE normalization and then
to short-option scanning on the current spelling. -/
open Aeneas Aeneas.Std Result CliText CliAbbrev CliWidths
open core.iter.traits.iterator IteratorStream
namespace CliGuard
open CliGuard.switch
set_option maxHeartbeats 1500000

abbrev Resolution := core.result.Result (Option Str) Unit

def resolve (s : Spellings) (d : bald_driver_options.Driver) (arg : Str)
    (em : Target) : Result Resolution := do
  let search ← s.search d arg
  match search with
  | .Skip => ok (.Ok none)
  | .Emulation =>
    let empty ← core.iter.sources.empty.empty Str
    CliPrefix.gnu_name (IteratorEmpty Str) (core.clone.CloneEmpty Str) arg empty em
  | .Pe =>
    let extras ← scan.pe_long_options
    CliPrefix.gnu_name peIter peCopy arg extras .Unknown

def resolution (s : Spellings) (d : bald_driver_options.Driver) (arg : Str)
    (em : Target) : Resolution :=
  match plan s d arg with
  | .Skip => .Ok none
  | .Emulation => decision arg [] em
  | .Pe => decision arg peNames .Unknown

theorem selected (s : Spellings) (d : bald_driver_options.Driver) (arg : Str)
    (em : Target) (valid : CliNumeric.AsciiEdges arg) :
    resolve s d arg em = ok (resolution s d arg em) := by
  rw [resolve, prefixSearch s d arg valid, bind_ok, resolution]
  cases plan s d arg with
  | Skip => rfl
  | Emulation =>
    let i : core.iter.sources.empty.Empty Str := ⟨⟩
    have empty : Reads (IteratorEmpty Str).next i [] := .nil (j := i) rfl
    have copy : (core.clone.CloneEmpty Str).clone i = ok i := rfl
    simp only [core.iter.sources.empty.empty, bind_ok]
    exact CliAbbrev.search _ _ empty copy empty copy empty arg em
  | Pe =>
    have entry : scan.pe_long_options = ok peStart := by
      simp [scan.pe_long_options, core.slice.Slice.iter, Iterator.map.default, peStart]
    simp only [entry, bind_ok]
    exact CliAbbrev.search _ _ peRead peClone peRead peClone peRead arg .Unknown

inductive Next where
  | ambiguous
  | retry (full : Str)
  | proceed (arg : Str)
  | invalid (reason : CliCluster.Invalid)
  | cluster (switches : CliCluster.Output)

private def group (w : Str) : CliCluster.Verdict CliCluster.Output → Next
  | .Err e => .invalid e
  | .Ok none => .proceed w
  | .Ok (some commands) => .cluster commands

def process (s : Spellings) (d : bald_driver_options.Driver) (original current : Str)
    (em : Target) (quiet : Bool) (dash : Str → Str) : Result Next := do
  let r ← resolve s d original em
  match r with
  | .Err () => ok .ambiguous
  | .Ok (some full) => ok (.retry full)
  | .Ok none =>
    let normalize ← if s.pe then single_dash_pe current else ok false
    let w := if normalize then dash current else current
    let enabled ← s.clusters
    if enabled then
      let flags ← CliCluster.expand w quiet
      ok (group w flags)
    else ok (.proceed w)

def intended (s : Spellings) (d : bald_driver_options.Driver) (original current : Str)
    (em : Target) (quiet : Bool) (dash : Str → Str) : Next :=
  match resolution s d original em with
  | .Err () => .ambiguous
  | .Ok (some full) => .retry full
  | .Ok none =>
    let w := if s.pe && addDash current then dash current else current
    if s.lld || s.ld64 || s.cross_driver then .proceed w
    else group w (CliCluster.expansion w quiet)

theorem secondPass (s : Spellings) (d : bald_driver_options.Driver) (original current : Str)
    (em : Target) (quiet : Bool) (dash : Str → Str) (valid : CliNumeric.AsciiEdges original) :
    process s d original current em quiet dash = ok (intended s d original current em quiet dash) := by
  rw [process, selected s d original em valid, bind_ok, intended]
  rcases resolution s d original em with (_|word)|⟨⟩
  · simp only [peLong,clusters]
    cases s.pe <;> cases (s.lld || s.ld64 || s.cross_driver) <;> simp [CliCluster.decision]
  · rfl
  · rfl

end CliGuard
