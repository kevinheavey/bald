import DynRust

/-! Run with the same directory of MIR as DriverPreFinish:

    lean -DwarningAsError=true --run DriverFinishInvokeSlots.lean DIR

Check the missing operand links at the boundaries of the existing
windows. The earlier AfterOptions path supplies bb113, no address error
and Silent (short_version does not write through _187). No execution
claim about reaching those blocks. DriverFinishParse checks _34, _61,
the finish call and take. DriverPreFinish specializes the _46 tag to GNU.
Use the normal-edge decoder and trust the Rust register, closure,
reference, Option and drop semantics as in those windows. -/
open Relr.Dynamic.Rust

namespace DriverFinishInvokeSlots

private def body (src name : String) : Option (List (List String)) := do
  let [sig] := (src.splitOn "\n").filter (·.startsWith name) | none
  extract src (sig.dropEnd 2).toString

private def mentions (line : String) : Bool :=
  (line.splitToList (fun c => !(c.isAlphanum || c == '_'))).any
    (["_181","_182","_183","_187"].contains ·)

/-- Translate just the slot choice. The first coordinate distinguishes
a borrow of the external slot from one of the empty local even if both
have the same contents. -/
def decode (src : String) : Option String := do
  let rows ← body src "fn parse_with_diagnostics_inner("
  guard (rows[22]? == some ["_46 = ParserDriver::grammar(copy _34) -> [return: bb23, unwind: bb331]"])
  guard (rows[113]? == some ["_166 = const false","goto -> bb116"])
  guard (rows[116]? == some ["_171 = copy _166","switchInt(move _171) -> [0: bb118, otherwise: bb117]"])
  let [assign,"goto -> bb119"] ← rows[118]? | none
  let flag ← match assign with
    | "_170 = const false" => some "false"
    | "_170 = const true" => some "true"
    | _ => none
  guard (rows[119]? == some ["_175 = &_170",
    "_174 = {closure@crates/bald-args/src/lib.rs:213:46: 213:49} { elf_banner: move _175 }",
    "_173 = Option::<&mut Option<String>>::filter::<{closure@crates/bald-args/src/lib.rs:213:46: 213:49}>(copy _14, move _174) -> [return: bb120, unwind: bb636]"])
  guard ((← body src "fn parse_with_diagnostics_inner::{closure#5}(") ==
    [["_3 = no_retag copy (_1.0: &bool)","_0 = copy (*_3)","return"]])
  guard (rows[120]? == some ["_176 = discriminant(_161)",
    "switchInt(move _176) -> [1: bb121, 0: bb123, otherwise: bb2]"])
  guard (rows[123]? == some ["_181 = Option::<String>::None","_183 = &mut _181",
    "_182 = Option::<&mut Option<String>>::unwrap_or(copy _173, copy _183) -> [return: bb124, unwind: bb326]"])
  guard (rows[124]? == some ["_185 = &_124","_186 = copy _170",
    "_187 = core::bool::<impl bool>::then_some::<&mut Option<String>>(copy _11, copy _182) -> [return: bb125, unwind: bb326]"])
  guard (rows[125]? == some [
    "_184 = short_version::<{closure@crates/bald-args/src/lib.rs:124:19: 124:21}>(copy _185, move _186, copy _65, move _187) -> [return: bb126, unwind: bb326]"])
  guard (rows[290]? == some ["_409 = Option::<String>::take(copy _182) -> [return: bb291, unwind: bb322]"])
  guard (rows[308]? == some ["drop(_181) -> [return: bb309, unwind: bb636]"])
  guard ((rows.zipIdx.filter (fun p => p.1.any mentions)).map Prod.snd == [123,124,125,290,308])
  return "namespace LinkReference.Equivalence.DriverFinishInvoke\n" ++
    "def borrow (link : Option String) : Bool × Option String :=\n" ++
    "  let pending := (some (true,link)).filter (fun _ => " ++ flag ++ ")\n" ++
    "  pending.getD (false,none)\nend LinkReference.Equivalence.DriverFinishInvoke\n"

end DriverFinishInvokeSlots

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  let src ← IO.FS.readFile (dir ++ "/args.mir")
  let some code := DriverFinishInvokeSlots.decode src | throw (IO.userError "slot operands changed")
  for (before,after) in [("grammar(copy _34)","grammar(copy _35)"),
      ("_183 = &mut _181","_183 = &mut _180"),("_0 = copy (*_3);","_0 = const true;"),
      ("take(copy _182)","take(copy _183)"),("_186 = copy _170","_186 = copy _171")] do
    unless (DriverFinishInvokeSlots.decode (src.replace before after)).isNone do
      throw (IO.userError s!"did not reject {before}")
  let some changed := DriverFinishInvokeSlots.decode (src.replace "_170 = const false;" "_170 = const true;")
    | throw (IO.userError "missing alternate banner control")
  if changed == code then throw (IO.userError "lost banner selector")
  IO.FS.writeFile (dir ++ "/DriverFinishInvokeSlotsMir.lean") code
  IO.FS.writeFile (dir ++ "/changed-banner.lean") changed
  IO.println "checked driver and banner operands, rejected five mutations, generated changed selector"
