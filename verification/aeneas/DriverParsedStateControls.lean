import DriverParsedState
import CommandCases

/-! Exercise the actual default constructor, start and MIR continuation.
Outside the direct slice, use visible error payloads at the two calls. -/
namespace DriverParsedState.Controls
open Aeneas Aeneas.Std Result bald_args

private def calls : FrontCalls Unit where
  short _ _ _ _ := some (.error "short")
  exports _ _ := some (.error "exports")

private def ops : Ops where
  hash h _ := h
  push a _ := a
  parse text lld := ([text],.error (if lld then "wrong mode" else "metadata"))

private def run (strip : Bool) : Option (Nat × Bool × Bool × Bool × List Effect) :=
  let args := argv strip ["a.o","b.o","a.o"]
  let line := Slice.from (args.map fun w => if h : w.toByteArray.size ≤ U32.max then toStr w h else toStr "") (by
    simp [args,LinkReference.Equivalence.DriverGnuDomain.argv]
    split <;> simp <;> scalar_tac)
  match (do
    let s ← bald_args_state.ParseState.Insts.CoreDefaultDefault.default
    parse calls ops 15 args line s ⟨none,none,none,s.input.native_argv,alloc.vec.Vec.new _,false,true⟩).match with
  | .ok (.continued events t) =>
    some (t.input.inputs.val.length,t.common.args.strip_all,t.common.cross_driver_options,
      t.elf_layout.static_mode,events)
  | _ => none

#guard run false == some (3,false,false,true,trace 15)
#guard run true == some (3,true,false,true,trace 15)

private def test (observe : State Unit → Bool) : Bool :=
  match (bald_args_state.ParseState.Insts.CoreDefaultDefault.default (σ := Unit)).match with
  | .ok s => observe s
  | _ => false

private def post := afterRead (frontWith calls) ops .gnu false 2

#guard test fun s =>
  match post ["a"] 0 s with
  | .slow log _ => log == trace 2
  | _ => false

#guard test fun s =>
  match post [] 1 s with
  | .badIndex [.keepNames []] => true
  | _ => false

#guard test fun s =>
  match post [] 0 { s with common.information.output_format := some "elf" } with
  | .slow log _ => log == trace 2
  | _ => false

#guard test fun s =>
  match post [] 0 { s with elf_link.reports.nameless := true, common.cross_driver_options := true } with
  | .continued log t =>
    log == trace 2 ++ [.ignoredSoname] && !t.elf_link.reports.nameless && !t.common.cross_driver_options
  | _ => false

#guard test fun s =>
  match post [] 0 { s with elf_layout.args.package_metadata := some "bad" } with
  | .failed log "metadata" => log == trace 2 ++ [.metadata "bad" ["bad"]]
  | _ => false

#guard test fun s =>
  match post [] 0 { s with elf_dynamic.exports := alloc.vec.Vec.from [.Data] (by scalar_tac) } with
  | .failed [.keepNames []] "exports" => true
  | _ => false

#guard test fun s =>
  match post [] 0 { s with elf_link.reports.exe_suffix := true } with
  | .outside => true
  | _ => false

#guard test fun s =>
  match post [] 0 { s with elf_link.reports.common := some true } with
  | .continued _ t => t.diagnostics.args.warn_common && t.elf_link.reports.common.isNone
  | _ => false

#guard test fun s =>
  match post [] 0 { s with
      elf_layout.args.control.short_segment_starts := Array.make 3#usize [none,some 1#u64,none] } with
  | .failed [.keepNames []] "short" => true
  | _ => false

#guard test fun s =>
  match afterRead (frontWith calls) {ops with parse := fun _ _ => (["parsed"],.ok (some "new"))}
      .gnu false 2 [] 0 { s with elf_layout.args.package_metadata := some "raw" } with
  | .continued log t => log == trace 2 ++ [.metadata "raw" ["parsed"]] &&
      t.elf_layout.args.package_metadata == some "new"
  | _ => false

#guard test fun s =>
  match afterRead (frontWith calls) {ops with hash := fun _ _ => 11#u64}
      .native true 0 ["-Rd","--stats","-Re"] 2 s with
  | .slow log t => t.common.cross_driver_options && t.common.aux_hash.val == 11 &&
      log == [.keepNames [],.directories ["d"],.ignoredArgs ["--stats"],.style 0 2]
  | _ => false

end DriverParsedState.Controls
