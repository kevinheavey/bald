import DynRust

/-! Additional projection needed for a stable BALD_INCREMENTAL reply.
Use proof_mir.py with bald-native-runtime, bald-args-incremental and
the same bald-env MIR as DriverPreFinish. Run lean --run FILE DIR.
Compile DIR/DriverLaunchReadyHintMir.lean against DriverPreFinishMir.

Normal call slice run bb11..15 (including the named-driver join).
Project only Hints.requested. Other nullary calls, unrelated options
and drops may have effects but have no loan of the requested local.
We require normal returns, as for the rest of the caller. Reuse the
PreFinish switch projection for the error tag, keeping the successful
payload here. DriverNativeArgv checks forwarding Hints to the inner
parser and DriverCommandInit checks its .0 operand. -/
open Relr.Dynamic.Rust
namespace HintExtract

abbrev Rows := List (List String)

def body (src name : String) : Option Rows := do
  let [sig] := (src.splitOn "\n").filter (·.startsWith ("fn " ++ name ++ "(")) | none
  extract src (sig.dropEnd 2).toString

def call (row : List String) (args : List String) (cmd : String) : Option Nat := do
  let last :: rev := row.reverse | none
  let (some op,.next pc) ← exit? last | none
  guard (rev.reverse == args && op == cmd ++ " -> return")
  return pc

def lower (runtime hints env : String) : Option String := do
  let blocks ← body runtime "run"
  guard ((← call (← blocks[11]?) [] "_19 = hints()") == 12)
  guard ((← blocks[12]?) == ["_20 = &mut _13","_22 = copy _12",
    "switchInt(move _22) -> [0: bb14, otherwise: bb13]"])
  let join ← call (← blocks[13]?) ["_23 = &_5","_24 = const run::<impl NativeBackend>::promoted[3]"]
    "_21 = <Option<InputFormat> as PartialEq>::eq(move _23, move _24)"
  guard ((← blocks[join]?) == ["goto -> bb15"])
  guard ((← blocks[14]?) == ["_21 = const false","goto -> bb15"])
  guard ((← call (← blocks[15]?) []
    "_15 = parse_link::<'_, std::iter::Copied<std::slice::Iter<'_, &str>>>(copy _1, copy _16, move _17, copy _10, move _19, copy _20, move _21)") == 16)
  guard ((← extract runtime "const run::promoted[3]: &Option<InputFormat> =") ==
    [["_2 = bald_input_format::InputFormat::Coff","_1 = Option::<InputFormat>::Some(move _2)",
      "_0 = &_1","return"]])
  let init ← body hints "hints"
  -- Every ordinary edge reaches the very next block. No intervening
  -- read, loan or assignment to _8 or the aggregate is permitted.
  for pc in [:20] do
    let last :: rev := (← init[pc]?).reverse | none
    let (_, .next dst) ← exit? last | none
    guard (dst == pc + 1)
    if pc == 5 then
      guard (rev.isEmpty && (← call [last] [] "_8 = incremental()") == 6)
    else
      if pc == 16 then
        let move :: rest := rev | none
        guard (move == "_0 = Hints { requested: move _8, allowed: move _9, compiler_optimized: move _10, compiler_lto: move _13, plain_first: const true, cargo_target: move _16, debug_info: move _25, gcc_lto: move _27, patchable: move _29 }")
        guard ((last :: rest).all fun x => !x.contains "_8" && !x.contains "_0")
      else
        guard ((last :: rev).all fun x => !x.contains "_8" && !x.contains "_0")
  guard ((← init[20]?) == ["return"])
  guard ((← body env "incremental") == [
    ["_3 = Var::Incremental","_2 = switch(move _3) -> [return: bb1, unwind continue]"],
    ["_1 = Result::<Option<bool>, EnvError>::ok(move _2) -> [return: bb2, unwind continue]"],
    ["_0 = Option::<Option<bool>>::flatten(move _1) -> [return: bb3, unwind continue]"],["return"]])
  let words ← body env "words_value"
  guard ((← words[6]?) == ["_5 = Option::<T>::None","_0 = Result::<Option<T>, EnvError>::Ok(move _5)","goto -> bb14"])
  guard ((← words[11]?) == ["_22 = no_retag copy ((_13 as Some).0: &(&str, T))","_19 = copy ((*_22).1: T)",
    "_20 = Option::<T>::Some(copy _19)","_0 = Result::<Option<T>, EnvError>::Ok(move _20)","goto -> bb12"])
  guard ((← extract env "const switch_value::promoted[0]: &[(&str, bool); 2] =") ==
    [["_4 = const \"0\"","_3 = &(*_4)","_2 = (move _3, const false)","_7 = const \"1\"",
      "_6 = &(*_7)","_5 = (move _6, const true)","_1 = [move _2, move _5]","_0 = &_1","return"]])
  return String.intercalate "\n" [
    "import DriverPreFinishMir","namespace DriverLaunchReady.Mir","open DriverPreFinish",
    "def linkHint (env : Env) (named coff : Bool) : Option (Option Bool × Bool) := do",
    "  let failed ← envSwitch env",
    "  let table : List (Bytes × Bool) := [([48],false),([49],true)]",
    "  let found := env.bind fun v => table.find? fun p => same v p.1",
    "  let result := if failed then none else some (found.map Prod.snd)",
    "  let requested := result.join",
    "  return (requested,if named then coff else false)",
    "end DriverLaunchReady.Mir",""]

def check (dir : System.FilePath) : IO Unit := do
  let r ← IO.FS.readFile (dir / "native-runtime.mir")
  let h ← IO.FS.readFile (dir / "args-incremental.mir")
  let e ← IO.FS.readFile (dir / "env.mir")
  let some src := lower r h e | throw (IO.userError "unexpected native hint path")
  let bad := [
    lower (r.replace "move _19, copy _20, move _21" "move _18, copy _20, move _21") h e,
    lower (r.replace "0: bb14, otherwise: bb13" "0: bb13, otherwise: bb14") h e,
    lower r (h.replace "requested: move _8" "requested: move _9") e,
    lower r (h.replace "_8 = incremental()" "_8 = default_incremental()") e,
    lower r h (e.replace "_3 = Var::Incremental;" "_3 = Var::LdEmulation;"),
    lower r h (e.replace "_5 = (move _6, const true)" "_5 = (move _6, const false)")]
  unless bad.all Option.isNone do throw (IO.userError "accepted native hint mutation")
  IO.FS.writeFile (dir / "DriverLaunchReadyHintMir.lean") src
  IO.println "native hint transport and six mutations passed"

end HintExtract

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  HintExtract.check dir
