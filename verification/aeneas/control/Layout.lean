import Control_bald_layout_dyn_strings
import Control_bald_elf_types
import DynLayoutMir
import Decision
import Operands

/-! Version indices, explicit aliases, binding strength and bare demands.
Map hits, node lookups and reference strengths are external inputs. -/
open Aeneas.Control Aeneas.Control.Data Control_bald_layout_dyn_strings
open Control_bald_elf_types Relr.Dynamic.Layout Observe

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace VersionLayout

structure Policy where
  start : Nat
  first : Nat
  step : Nat
  grow : Nat
  weak : Nat
  strong : Nat
  clear : Nat
  base : Nat
  hidden : Nat
  deriving DecidableEq

private def u16 (n : Nat) : Rhs := .use (.int .u16 n)
private def hidden : Arg := .read "bald_elf_types::VERSYM_HIDDEN" .u16
private def base : Arg := .read "bald_elf_types::VER_NDX_GLOBAL" .u16
private def truncate (n : Nat) : Rhs :=
  .call "alloc::vec::{alloc::vec::Vec<T>}::truncate" [.move "_61" .other, .int .usize n]
private def bare (weak : Bool) : Rhs :=
  .call "bald_layout_dyn_strings::versions::intern_requirement"
    [.move "_201" .other, .move "_202" .other, .move "_204" .other, .move "_206" .other,
     .move "_208" .other, .move "_209" .other, .bool weak]

def read (i d r cap : Table) : Option Policy := do
  let some (.use (.int .u16 (.ofNat mask))) := at? data_fn_hidden 0 "_0" | none
  let some (.use (.int .u16 (.ofNat global))) := at? data_fn_global 0 "_0" | none
  let some (.use (.int .u16 (.ofNat first))) := at? d 35 "_65" | none
  let some (.binary (.add .panic) (.copy "_65" .u16) (.int .u16 (.ofNat step))) :=
    at? d 122 "_106" | none
  let some (.binary (.add .panic) (.int .u16 (.ofNat start)) (.copy "_143" .u16)) :=
    at? r 72 "_145" | none
  let some (.binary (.add .panic) (.copy "(*_4)" .u16) (.int .u16 (.ofNat grow))) :=
    at? i 8 "_27" | none
  let some (.use (.int .u16 (.ofNat weak))) := at? i 15 "_50" | none
  let some (.use (.int .u16 (.ofNat strong))) := at? i 16 "_50" | none
  let some (.use (.int .u16 (.ofNat clear))) := at? i 6 "(*_18).flags" | none
  guard (at? data_fn_weak 0 "_0" == some (u16 weak))
  guard (writes i [
    (0, "_13", .use (.copy "_5" .other)),
    (0, "_14", .other "&(*_6) with_metadata(read _6.metadata)"),
    (0, "_12", .construct "()<bald_input_types::DsoId, &'55 [u8]>" none
      [.move "_13" .other, .move "_14" .other]),
    (2, "_17", .use (.copy "_7" .bool)), (5, "_25", .use (.copy "_16" .usize)),
    (7, "_0", .use (.copy "_15" .u16)), (8, "_26", .use (.copy "(*_4)" .u16)),
    (8, "(*_4)", .use (.move "_27" .u16)), (11, "_38", .use (.copy "_5" .other)),
    (11, "_39", .use (.copy "_6" .other)), (11, "_41", .use (.copy "_26" .u16)),
    (12, "_40", .construct "()<u16, usize>" none [.move "_41" .u16, .move "_42" .usize]),
    (14, "_49", .use (.copy "_26" .u16)), (14, "_51", .use (.copy "_7" .bool)),
    (17, "_46", .construct "bald_layout_types::VersionRequirement" none
      [.move "_47" .u32, .move "_49" .u16, .move "_50" .u16, .move "_52" .other]),
    (18, "_0", .use (.copy "_26" .u16))])
  guard (writes d [
    (122, "_65", .use (.move "_106" .u16)),
    (190, "_234", .binary .or base hidden),
    (196, "_243", .use (.copy "(*_226)" .bool)),
    (197, "_242", .use (.copy "_238" .u16)),
    (198, "_242", .binary .or (.move "_244" .u16) hidden)])
  guard (writes cap [(1, "_3", .binary .le (.move "_4" .usize) (.move "_5" .usize))])
  guard (writes r [
    (25, "_59", .use (.copy "_6.lld" .bool)), (26, "_60", truncate 1),
    (72, "_143", .cast .u16 (.move "_144" .usize)), (72, "_142", .use (.move "_145" .u16)),
    (154, "_200", bare false), (161, "_172", .use (.copy "_6.lld" .bool)),
    (167, "_171", .use (.bool false)),
    (168, "_159", .call "bald_layout_dyn_strings::versions::intern_requirement"
      [.move "_162" .other, .move "_163" .other, .move "_165" .other, .move "_167" .other,
       .move "_169" .other, .move "_170" .other, .move "_171" .bool])])
  return ⟨start, first, step, grow, weak, strong, clear, global, mask⟩

def policy : Policy := ⟨2,2,1,1,2,0,0,1,32768⟩

theorem indices :
    ∃ p, read data_fn_intern data_fn_definitions data_fn_requirements data_fn_limit = some p ∧
      (∀ n, p.start + n = Mir.first n) ∧
      (∀ n, p.first + n * p.step = Mir.node n) ∧
      (∀ n, decide (n ≤ p.hidden) = Mir.fits n) ∧
      (∀ n (w : Bool), (n, if w then p.weak else p.strong, n + p.grow) = Mir.intern n none w) ∧
      (∀ n (w : Bool) x f, (x, if w then f else p.clear, n) = Mir.intern n (some (x,f)) w) ∧
      (∀ (empty defaultAlias : Bool) lookup script, ((if empty then
        (if !defaultAlias then some (p.base ||| p.hidden) else none)
        else (lookup : Option Nat).map (fun x => if defaultAlias then x else x ||| p.hidden)).orElse
          (fun _ => script)).getD p.base = Mir.explicitIndex empty defaultAlias lookup script) := by
  refine ⟨policy, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  decide +kernel

theorem relrDemand :
    at? data_fn_relr 0 "_3" = some (.array
      ("GLIBC_ABI_DT_RELR".toList.map fun c => .int .u8 c.toNat)) ∧
    at? data_fn_undeclared 61 "_109" =
      some (.binary (.add .panic) (.copy "_106" .u16) (.int .u16 1)) := by
  decide +kernel

def controls : IO Unit := do
  let check := fun i d r c => read i d r c == some policy
  let i := data_fn_intern
  let d := data_fn_definitions
  let r := data_fn_requirements
  let c := data_fn_limit
  rejectChanges i (check · d r c) [
    (0, "_14", .use (.copy "_5" .other)), (15, "_50", u16 0),
    (6, "(*_18).flags", u16 2),
    (8, "_27", .binary (.add .panic) (.copy "(*_4)" .u16) (.int .u16 2)),
    (12, "_40", .construct "()<u16, usize>" none [.move "_41" .u16, .int .usize 0])]
  rejectChanges d (check i · r c) [
    (198, "_242", .binary .and (.move "_244" .u16) hidden), (197, "_242", u16 1), (35, "_65", u16 1)]
  rejectChanges r (check i d · c) [
    (26, "_60", truncate 0), (154, "_200", bare true), (167, "_171", .use (.bool true))]
  rejectChanges c (check i d r ·) [(1, "_3", .binary .lt (.move "_4" .usize) (.move "_5" .usize))]

end VersionLayout

def main : IO Unit := do
  VersionLayout.controls
  require fn_limit [(0, "read bald_elf_types::VERSYM_HIDDEN"), (1, "::not")]
  decisions "version limit" fn_limit 1 (fun b => [(2, bit (!b 0))]) (fun b => b 0)
    [(6, "::Err", false), (8, "::Ok", true)] {} [2]
  require fn_version [(0, "::get"), (2, "::or_else"), (3, "read bald_elf_types::VER_NDX_GLOBAL")]
  require fn_fallback [(1, "::get"), (5, "::get"), (6, "::copied")]
  require fn_definitions [(8, "::validate_version_count"), (143, "::define_undeclared_versions")]
  require fn_undeclared [(20, "::validate_version_count"), (64, "::VerDef")]
  sequences "explicit aliases" fn_definitions 3 (fun b =>
    [(187, bit (b 0)), (189, bit (!b 1)), (195, arm (b 2) "Some" "*"), (196, bit (b 1))])
    (fun b => if b 0 then (if b 1 then [] else ["hidden global"])
      else if b 2 then [if b 1 then "default" else "hidden", "set"] else [])
    [(190, "::insert", "hidden global"), (197, "_242 = copy", "default"),
     (198, "VERSYM_HIDDEN", "hidden"), (199, "::insert", "set")]
    {entry := 186, stop := [166]} [187,189,195,196]
  sequences "provider order" fn_requirements 1 (fun b => [(25, bit (b 0))])
    (fun b => ["sort","dedup"] ++ if b 0 then [] else ["first"])
    [(23, "::sort_unstable", "sort"), (24, "::dedup", "dedup"), (26, "::truncate", "first")]
    {entry := 22, stop := [28]} [25]
  require fn_requirements [(63, "::validate_version_count"), (154, "::RELR_VERSION"),
    (164, "::strong_ref"), (168, "::intern_requirement")]
  decisions "weak import" fn_requirements 1 (fun b => [(161, bit (b 0))])
    (fun b => [Mir.weakImport (b 0) false, Mir.weakImport (b 0) true])
    [(165, "::is_none", [true,false]), (167, "const false", [false,false])]
    {entry := 161, stop := [168]} [161]
  require fn_intern [(0, "::get"), (5, "::index_mut"), (11, "::len"), (13, "::elf_hash")]
  sequences "intern" fn_intern 2 (fun b =>
    [(1, arm (b 0) "Some" "*"), (2, bit (b 1)), (14, bit (b 1))])
    (fun b => if b 0 then (if b 1 then [] else ["promote"]) ++ ["old"]
      else ["string", "provider", "index", if b 1 then "weak" else "strong", "push", "fresh"])
    [(6, "flags", "promote"), (7, "_0 = copy", "old"), (8, "::append_string", "string"),
     (9, "::entry", "provider"), (12, "::insert", "index"), (15, "_50 = const", "weak"),
     (16, "_50 = const", "strong"), (17, "::push", "push"), (18, "_0 = copy", "fresh")]
    {} [1,2,14]
  IO.println "Checked version assignment, provider order and 12 typed mutations."
