import DynRust

/-!
Normal MIR continuation of bald_args::parse_with_diagnostics_inner.
For each dev profile (overflow checks and debug assertions both on or
both off) use verification/proof_mir.py bald-N DIR/N.mir with N in
args args-output-mode args-elf args-native elf-error-policy args-macho
env args-state args-last-wins args-parse-c args-parse-macho driver-options.
Compile DynRust and DriverPreFinishTypes. Run
    lean -DwarningAsError=true --run DriverPreFinish.lean DIR
then compile DIR/DriverPreFinishMir.lean, DriverPreFinishProof, DriverPreFinishState, DriverPreFinishControls and
DriverPreFinishReady with the corresponding ELF Args and CommandEnd.

DynRust supplies the actual normal edges. Only decimal register numbers
and trusted instruction translations enter generated Lean. Check switch
operands and both destinations as well as straight-line instructions.
Unlisted PCs yield none. Only Ok at bb195 and no emulation at bb210
are supported. bb277 is the untouched search_dirs boundary.

Trust the dictionary, MIR printer/parser, normal Rust semantics (no
unwind, ordinary drop, references, standard Result/Try, byte equality,
Vec/Option and iterator operations), enum tags and the measured OS
lookup. Only the error source survives map_err and FromResidual.
-/

open Relr.Dynamic.Rust
namespace PreFinishExtract

structure Slice where
  file : String
  name : String
  header : String
  /-- PC, exact straight-line commands, Lean operations. -/
  dict : List (Nat × String × String)
  start : Nat := 0
  stop : List (Nat × String) := []
  numeric : List Nat := []
  total : Bool := false

def body (src name : String) : IO (List (List String)) := do
  let src := src.replace ("// MIR FOR CTFE\n" ++ name) ("// MIR FOR CTFE\nctfe " ++ name)
  let [sig] := (src.splitOn "\n").filter (·.startsWith name)
    | throw (IO.userError s!"missing or ambiguous {name}")
  let some rows := extract src (sig.dropEnd 2).toString
    | throw (IO.userError s!"cannot decode {sig}")
  return rows

def block (name : String) (row : List String) : Option (String × Edge) := do
  let last::rev := row.reverse | none
  -- The check_filtees tuple in bb4 binds _6 and _8 in that order.
  let term := if name == "fn check_filtees(" then
      (last.replace "switchInt(copy (_5.0: bool))" "switchInt(copy _6)").replace
        "switchInt(copy (_5.1: bool))" "switchInt(copy _8)"
    else last
  let (call,edge) ← exit? term
  let normal := match edge with
    | .next pc => call.getD "goto" ++ " bb" ++ toString pc
    | _ => last
  return (String.intercalate "; " (rev.reverse ++ [normal]),edge)

private def compile (p : Slice) (rows : List (List String)) : Nat → Nat → IO String
  | 0, _ => throw (IO.userError "cycle in slice")
  | fuel+1, pc => do
    if let some out := p.stop.lookup pc then return out
    let some (expected,code) := p.dict.lookup pc
      | if p.total then throw (IO.userError s!"missing bb{pc}") else return "none"
    let some (cmd,edge) := rows[pc]?.bind (block p.name)
      | throw (IO.userError s!"bad terminator in {p.name} bb{pc}")
    unless cmd == expected do throw (IO.userError s!"{p.name} bb{pc}: unexpected {cmd}")
    let next := compile p rows fuel
    let tail ← match edge with
      | .done => pure (if p.total then "r0" else "some r0")
      | .trap => throw (IO.userError "trap")
      | .next n => next n
      | .branch i arms d => do
        let mut s ← next d
        for (k,n) in arms.reverse do
          let value := if p.numeric.contains i then toString k else if k == 0 then "false" else "true"
          unless p.numeric.contains i || k < 2 do throw (IO.userError "unexpected switch")
          s := s!"(if r{i} == {value} then {← next n} else {s})"
        pure s
    return if code.isEmpty then tail else
      "(" ++ code ++ (if code.endsWith "=>" then " " else ";\n") ++ tail ++ ")"

private def coordinate? (s : String) : Option Nat := do
  let n ← s.toNat?
  guard (n > 0 && toString n == s)
  return n

/-- Tie the local, constructor and find specialization to the predicate
whose body the catalog checks. Only the source coordinates may drift. -/
private def wordsClosure? (src : String) : Option String := do
  let [_, tail] := src.splitOn "\nfn words_value(" | none
  let decls :: _ := tail.splitOn "\n    bb0: {" | none
  let [decl] := (decls.splitOn "\n").filter (·.startsWith "    let mut _16: ") | none
  let base := "{closure@crates/bald-env/src/lib.rs:"
  let [lhs, span] := decl.splitOn base | none
  guard (lhs == "    let mut _16: " && span.endsWith "};")
  let loc := (span.dropEnd 2).toString
  let [start, stop] := loc.splitOn ": " | none
  let [l, c] := start.splitOn ":" | none
  let [r, d] := stop.splitOn ":" | none
  let first ← coordinate? l
  let last ← coordinate? r
  let col ← coordinate? c
  let endCol ← coordinate? d
  guard (first < last || (first == last && col < endCol))
  let tag := base ++ loc ++ "}"
  let [sig] := (src.splitOn "\n").filter (fun line =>
    line.startsWith "fn " && line.contains ("(_1: &mut " ++ tag ++ ",")) | none
  guard (sig == "fn words_value::{closure#0}(_1: &mut " ++ tag ++ ", _2: &&(&str, T)) -> bool {")
  return tag

def catalog (predicate : String) : List Slice := [
  -- Driver::Native and Driver::Gnu have tags zero and one.
  { file := "driver-options", name := "fn <impl at crates/bald-driver-options/src/lib.rs:7:30: 7:39>::eq("
    header := "driverEq (r1 r2 : Nat) : Bool"
    total := true
    dict := [
      (0,"_3 = discriminant((*_1)); _4 = discriminant((*_2)); _0 = Eq(move _3, move _4); return",
        "let r3 := r1; let r4 := r2; let r0 := r3 == r4")] },
  -- The direct GNU executable has State::Gnu tag 0 and Gnu::Executable
  -- tag 0. OutputKind::Executable is 0 (repr(u8)). The history bit
  -- was_shared is not read by these queries.
  { file := "args-output-mode", name := "fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::lld("
    header := "gnuLld : Option Bool"
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(((*_1).0: State)); switchInt(move _2) -> [2: bb2, 3: bb2, otherwise: bb1]","let r2 := (0 : Nat)"),
      (1,"_0 = const false; goto bb3","let r0 := false"),
      (2,"_0 = const true; goto bb3","let r0 := true"),
      (3,"return","")] },
  { file := "args-output-mode", name := "fn <impl at crates/bald-args-output-mode/src/lib.rs:24:1: 24:9>::kind("
    header := "gnuKind (tag : Nat) : Option Nat"
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(_1); switchInt(move _2) -> [0: bb5, 1: bb4, 2: bb3, 3: bb2, otherwise: bb1]","let r2 := tag"),
      (5,"_0 = Executable; goto bb6","let r0 := (0 : Nat)"),
      (6,"return","")] },
  { file := "args-elf", name := "fn <impl at crates/bald-args-elf/src/lib.rs:172:1: 172:16>::is_shared("
    header := "kindShared (tag : Nat) : Bool"
    total := true
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(_1); switchInt(move _2) -> [2: bb2, otherwise: bb1]","let r2 := tag"),
      (1,"_0 = const false; goto bb3","let r0 := false"),
      (2,"_0 = const true; goto bb3","let r0 := true"),
      (3,"return","")] },
  { file := "args-elf", name := "fn <impl at crates/bald-args-elf/src/lib.rs:172:1: 172:16>::is_pie("
    header := "kindPie (tag : Nat) : Bool"
    total := true
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(_1); switchInt(move _2) -> [1: bb2, otherwise: bb1]","let r2 := tag"),
      (1,"_0 = const false; goto bb3","let r0 := false"),
      (2,"_0 = const true; goto bb3","let r0 := true"),
      (3,"return","")] },
  { file := "args-elf", name := "fn <impl at crates/bald-args-elf/src/lib.rs:172:1: 172:16>::is_relocatable("
    header := "kindReloc (tag : Nat) : Bool"
    total := true
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(_1); switchInt(move _2) -> [3: bb2, otherwise: bb1]","let r2 := tag"),
      (1,"_0 = const false; goto bb3","let r0 := false"),
      (2,"_0 = const true; goto bb3","let r0 := true"),
      (3,"return","")] },
  { file := "args-output-mode", name := "fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::requests("
    header := "gnuRequests : Option (Bool × Bool × Bool)"
    numeric := [2]
    dict := [
      (0,"_2 = discriminant((_1.0: State)); switchInt(move _2) -> [0: bb5, 1: bb3, 2: bb4, 3: bb2, otherwise: bb1]","let r2 := (0 : Nat)"),
      (5,"_3 = copy (((_1.0: State) as Gnu).0: Gnu); _4 = Gnu::kind(copy _3) -> return bb6",
        "let r3 := (0 : Nat); (gnuKind r3).bind fun r4 =>"),
      (6,"_5 = OutputKind::is_shared(copy _4) -> return bb7","let r5 := kindShared r4"),
      (7,"_6 = OutputKind::is_pie(copy _4) -> return bb8","let r6 := kindPie r4"),
      (8,"_7 = OutputKind::is_relocatable(copy _4) -> return bb9","let r7 := kindReloc r4"),
      (9,"_0 = Requests { shared: move _5, pie: move _6, relocatable: move _7 }; goto bb11","let r0 := (r5,r6,r7)"),
      (11,"return","")] },
  { file := "args-output-mode", name := "fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::shared("
    header := "gnuShared : Option Bool"
    dict := [
      (0,"_2 = OutputMode::requests(copy _1) -> return bb1","gnuRequests.bind fun r2 =>"),
      (1,"_0 = copy (_2.0: bool); return","let r0 := r2.1")] },
  { file := "args-output-mode", name := "fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::relocatable("
    header := "gnuReloc : Option Bool"
    dict := [
      (0,"_2 = OutputMode::requests(copy _1) -> return bb1","gnuRequests.bind fun r2 =>"),
      (1,"_0 = copy (_2.2: bool); return","let r0 := r2.2.2")] },
  -- GNU passes None as the error limit. Preserve each refusal, including
  -- -F precedence over -f. Unsupported limits stay outside the slice.
  { file := "elf-error-policy", name := "fn check_filtees("
    header := "filtees (r1 r2 r3 r4 : Bool) : Option Nat"
    dict := [
      (0,"switchInt(copy _1) -> [0: bb2, otherwise: bb1]",""),
      (1,"_0 = Result::<(), &str>::Ok(const ()); goto bb14","let r0 := (0 : Nat)"),
      (2,"_7 = core::slice::<impl [String]>::is_empty(copy _2) -> return bb3","let r7 := r2"),
      (3,"_6 = Not(move _7); _9 = core::slice::<impl [String]>::is_empty(copy _3) -> return bb4",
        "let r6 := !r7; let r9 := r3"),
      (4,"_8 = Not(move _9); _5 = (move _6, move _8, copy _4); switchInt(copy (_5.0: bool)) -> [0: bb5, otherwise: bb7]","let r8 := !r9; let r5 := (r6,r8,r4)"),
      (5,"switchInt(copy (_5.1: bool)) -> [0: bb13, otherwise: bb6]",""),
      (6,"_14 = const \"-f may not be used without -shared\"; _0 = Result::<(), &str>::Err(move _14); goto bb14",
        "let r0 := (2 : Nat)"),
      (7,"switchInt(copy (_5.1: bool)) -> [0: bb10, otherwise: bb8]",""),
      (8,"_10 = discriminant((_5.2: std::option::Option<usize>)); switchInt(move _10) -> [1: bb9, 0: bb10, otherwise: bb15]","let r10 := r5.2.2"),
      (10,"_13 = const \"-F may not be used without -shared\"; _0 = Result::<(), &str>::Err(move _13); goto bb14",
        "let r0 := (1 : Nat)"),
      (13,"_0 = Result::<(), &str>::Ok(const ()); goto bb14","let r0 := (0 : Nat)"),
      (14,"return","")] },
  { file := "args-native", name := "fn check_gnu_filtees("
    header := "gnuFiltees (filterEmpty auxEmpty : Bool) : Option Nat"
    dict := [
      (0,"_3 = copy (((*_1).2: bald_args_state::CommonState<'_>).3: bald_args_output_mode::OutputMode); _2 = bald_args_output_mode::OutputMode::shared(move _3) -> return bb1",
        "gnuShared.bind fun r2 =>"),
      (1,"_5 = &((((*_1).5: bald_args_state::ElfDynamicState).0: bald_args_elf::DynamicArgs).5: std::vec::Vec<std::string::String>); _4 = <Vec<String> as Deref>::deref(copy _5) -> return bb2",
        "let r4 := filterEmpty"),
      (2,"_7 = &((((*_1).5: bald_args_state::ElfDynamicState).0: bald_args_elf::DynamicArgs).6: std::vec::Vec<std::string::String>); _6 = <Vec<String> as Deref>::deref(copy _7) -> return bb3",
        "let r6 := auxEmpty"),
      (3,"_8 = Option::<usize>::None; _0 = check_filtees(move _2, copy _4, copy _6, move _8) -> return bb4",
        "let r8 := false; (filtees r2 r4 r6 r8).bind fun r0 =>"),
      (4,"return","")] },
  { file := "args-macho", name := "fn <impl at crates/bald-args-macho/src/lib.rs:431:1: 431:15>::uses_macho_options("
    header := "usesMacho (ld64 hasOption : Bool) : Bool"
    total := true
    dict := [
      (0,"_2 = copy ((*_1).77: bool); switchInt(move _2) -> [0: bb2, otherwise: bb1]","let r2 := ld64"),
      (1,"_0 = const true; goto bb3","let r0 := true"),
      (2,"_3 = &((*_1).80: std::option::Option<&str>); _0 = Option::<&str>::is_some(move _3) -> return bb3",
        "let r0 := hasOption"),
      (3,"return","")] },
  -- The safe arm returns None before consulting relocatability. With
  -- Mach-O options, platform_error is outside this GNU projection.
  { file := "args-macho", name := "fn <impl at crates/bald-args-macho/src/lib.rs:431:1: 431:15>::selected_platform_error("
    header := "platform (ld64 hasOption _reloc : Bool) : Option Bool"
    dict := [
      (0,"_3 = MachoArgs::uses_macho_options(copy _1) -> return bb1","let r3 := usesMacho ld64 hasOption"),
      (1,"switchInt(move _3) -> [0: bb3, otherwise: bb2]",""),
      (3,"_0 = Option::<&str>::None; goto bb4","let r0 := false"),
      (4,"return","")] },
  -- Zero is None, successors carry OrderFile discriminants (symbols,
  -- call graph, conflict). Only None and conflict reach modeled results.
  -- The standard take operations leave None and an empty Vec respectively.
  -- A supported return witnesses a path without any order-file reads.
  { file := "args-state", name := "fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::take("
    header := "takeElf (request : Nat) : Option Nat"
    numeric := [5]
    dict := [
      (0,"_9 = const false; _4 = &mut ((*_1).0: std::option::Option<ordering::OrderFile>); _9 = const true; _3 = Option::<OrderFile>::take(move _4) -> return bb1",
        "let r3 := request"),
      (1,"_6 = discriminant(_3); switchInt(move _6) -> [1: bb3, 0: bb2, otherwise: bb12]","let r6 := r3 != 0"),
      (2,"_9 = const false; _8 = move _3; _0 = move _8; goto bb11","let r9 := false; let r8 := r3; let r0 := r8"),
      (3,"_5 = discriminant(((_3 as Some).0: ordering::OrderFile)); switchInt(move _5) -> [1: bb4, otherwise: bb2]","let r5 := r3 - 1"),
      (7,"_9 = const false; return",""),
      (11,"switchInt(copy _9) -> [0: bb7, otherwise: bb10]","")] },
  { file := "args-state", name := "fn ordering::<impl at crates/bald-args-state/src/ordering.rs:22:1: 22:12>::take_macho("
    header := "takeMach (empty : Bool) : Bool"
    total := true
    dict := [
      (0,"_2 = &mut ((*_1).5: std::vec::Vec<ordering::MachOrder>); _0 = std::mem::take::<Vec<MachOrder>>(copy _2) -> return bb1",
        "let r2 := empty; let r0 := r2"),
      (1,"return","")] },
  { file := "args-state", name := "fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::has_call_graph("
    header := "hasGraph (request : Nat) : Option Bool"
    numeric := [2]
    dict := [
      (0,"_3 = discriminant(((*_1).0: std::option::Option<ordering::OrderFile>)); switchInt(move _3) -> [1: bb2, 0: bb1, otherwise: bb5]",
        "let r3 := request != 0"),
      (1,"_0 = const false; goto bb4","let r0 := false"),
      (2,"_2 = discriminant(((((*_1).0: std::option::Option<ordering::OrderFile>) as Some).0: ordering::OrderFile)); switchInt(move _2) -> [1: bb3, otherwise: bb1]",
        "let r2 := request - 1"),
      (3,"_0 = const true; goto bb4","let r0 := true"),
      (4,"return","") ] },
  -- Errors before the transfer drop the still-owned fields. A conflict
  -- after the transfer reaches the same cleanup with both flags cleared.
  { file := "args-parse-c", name := "fn finish_order(_1: &mut ParseState"
    header := "orderCleanup (r5 r78 r79 r80 r0 : Bool) : Option Bool"
    start := 78
    dict := [
      (78,"_83 = discriminant(_5); switchInt(move _83) -> [1: bb88, 0: bb79, otherwise: bb35]","let r83 := r5"),
      (79,"_78 = const false; switchInt(copy _79) -> [0: bb93, otherwise: bb95]",""),
      (80,"return",""),
      (88,"switchInt(copy _78) -> [0: bb79, otherwise: bb89]",""),
      (89,"drop(((_5 as Some).0: std::string::String)) -> return bb79",""),
      (90,"_79 = const false; _79 = const false; _80 = const false; goto bb80",""),
      (93,"switchInt(copy _80) -> [0: bb90, otherwise: bb94]",""),
      (94,"drop((_3.5: std::option::Option<std::vec::Vec<std::vec::Vec<std::vec::Vec<u8>>>>)) -> return bb90",""),
      (95,"drop((_3.1: std::vec::Vec<bald_balanced_order_types::CompressionSection>)) -> return bb93","") ] },
  -- Only the non-Mach-O continuation without a temporal file read
  -- reaches bb53. Move the settings before taking the ELF request.
  -- bb59 and bb60 would open order files, outside this slice.
  { file := "args-parse-c", name := "fn finish_order(_1: &mut ParseState"
    header := "finishOrder (s : Columns) : Option (Bool × Columns)"
    numeric := [53]
    stop := [(78,"(orderCleanup r5 r78 r79 r80 r0).map fun ok => (ok,s)"), (80,"some (r0,s)")]
    dict := [
      (0,"_79 = const false; _78 = const false; _80 = const false; _2 = &mut ((*_1).2: bald_args_state::CommonState<'_>); _4 = &mut (((*_2).5: bald_args_state::ordering::Orders).0: bald_balanced_order_types::BalancedOrder); _79 = const true; _80 = const true; _3 = std::mem::take::<BalancedOrder>(copy _4) -> return bb1",
        "let r3 := s.pending; let s := { s with pending := unbalanced }; let r79 := true; let r80 := true"),
      (1,"_6 = &mut (((*_2).5: bald_args_state::ordering::Orders).2: std::option::Option<std::string::String>); _5 = Option::<String>::take(move _6) -> return bb2",
        "let r5 := s.profile; let s := { s with profile := false }"),
      (2,"_78 = const true; _8 = &((*_1).7: bald_args_macho::MachoArgs); _7 = MachoArgs::uses_macho_options(move _8) -> return bb3",
        "let r78 := true; let r7 := usesMacho s.ld64 s.outputOption"),
      (3,"switchInt(copy _7) -> [0: bb9, otherwise: bb4]",""),
      (9,"switchInt(copy _7) -> [0: bb10, otherwise: bb16]",""),
      (10,"_14 = &(_3.1: std::vec::Vec<bald_balanced_order_types::CompressionSection>); _13 = Vec::<CompressionSection>::is_empty(move _14) -> return bb11",
        "let r13 := r3.sectionsEmpty"),
      (11,"switchInt(move _13) -> [0: bb12, otherwise: bb16]",""),
      (12,"_16 = &(((*_2).5: bald_args_state::ordering::Orders).3: bald_args_state::ordering::Requests); _15 = Requests::has_call_graph(move _16) -> return bb13",
        "(hasGraph s.order).bind fun r15 =>"),
      (13,"switchInt(move _15) -> [0: bb16, otherwise: bb14]",""),
      (14,"_17 = bald_error::implementation::literal(const \"--bp-compression-sort-section is incompatible with --call-graph-ordering-file\") -> return bb15",""),
      (15,"_0 = Result::<(), anyhow::Error>::Err(move _17); goto bb78","let r0 := false"),
      (16,"switchInt(copy _7) -> [0: bb21, otherwise: bb17]",""),
      (21,"switchInt(copy _7) -> [0: bb28, otherwise: bb22]",""),
      (28,"_26 = discriminant(_5); switchInt(move _26) -> [1: bb29, 0: bb49, otherwise: bb35]","let r26 := r5"),
      (49,"switchInt(copy _7) -> [0: bb53, otherwise: bb50]",""),
      (53,"_79 = const false; _80 = const false; _49 = move _3; drop(((((*_1).14: bald_args_state::OptimizationState).0: bald_args_elf::OptimizationArgs).4: bald_balanced_order_types::BalancedOrder)) -> return bb54",
        "let r79 := false; let r80 := false; let r49 := r3"),
      (54,"((((*_1).14: bald_args_state::OptimizationState).0: bald_args_elf::OptimizationArgs).4: bald_balanced_order_types::BalancedOrder) = move _49; goto bb56",
        "let s := { s with installed := r49 }"),
      (56,"_51 = &mut (((*_2).5: bald_args_state::ordering::Orders).3: bald_args_state::ordering::Requests); _52 = copy ((((*_1).14: bald_args_state::OptimizationState).0: bald_args_elf::OptimizationArgs).5: bald_call_graph_types::CallGraphProfileSort); _50 = Requests::take(move _51, move _52) -> return bb57",
        "(takeElf s.order).bind fun r50 =>"),
      (57,"_54 = discriminant(_50); switchInt(move _54) -> [0: bb86, 1: bb58, otherwise: bb35]","let r54 := r50 != 0"),
      (58,"_53 = discriminant(((_50 as Some).0: bald_args_state::ordering::OrderFile)); switchInt(move _53) -> [0: bb60, 1: bb59, 2: bb61, otherwise: bb35]",
        "let r53 := r50 - 1"),
      (61,"_55 = bald_error::implementation::literal(const \"--symbol-ordering-file and --call-graph-ordering-file may not be used together\") -> return bb62",""),
      (62,"_0 = Result::<(), anyhow::Error>::Err(move _55); goto bb87","let r0 := false"),
      (76,"_0 = Result::<(), anyhow::Error>::Ok(const ()); _78 = const false; _79 = const false; _80 = const false; goto bb80",
        "let r0 := true"),
      (86,"_81 = discriminant(_50); switchInt(move _81) -> [1: bb76, 0: bb76, otherwise: bb35]","let r81 := r50 != 0"),
      (87,"_82 = discriminant(_50); switchInt(move _82) -> [1: bb78, 0: bb78, otherwise: bb35]","let r82 := r50 != 0") ] },
  { file := "args-parse-macho", name := "fn finish_order(_1: &mut CommonState"
    header := "machoOrder (empty : Bool) : Option Bool"
    dict := [
      (0,"_37 = const false; _5 = &mut ((*_1).5: bald_args_state::ordering::Orders); _4 = Orders::take_macho(move _5) -> return bb1",
        "let r5 := empty; let r4 := takeMach r5"),
      (1,"_3 = <Vec<MachOrder> as IntoIterator>::into_iter(move _4) -> return bb2","let r3 := r4"),
      (2,"_6 = move _3; goto bb3","let r6 := r3"),
      (3,"_8 = &mut _6; _7 = <std::vec::IntoIter<MachOrder> as Iterator>::next(copy _8) -> return bb4",
        "let r8 := r6; let r7 := !r8"),
      (4,"_9 = discriminant(_7); switchInt(move _9) -> [0: bb7, 1: bb6, otherwise: bb5]","let r9 := r7"),
      (7,"drop(_6) -> return bb23",""),
      (23,"_0 = Result::<(), anyhow::Error>::Ok(const ()); goto bb25","let r0 := true"),
      (25,"return","")] },
  { file := "args-state", name := "fn pe_sizes::<impl at crates/bald-args-state/src/pe_sizes.rs:17:1: 17:16>::finish("
    header := "sizes (stack heap : Bool) : Option Bool"
    dict := [
      (0,"_9 = const false; _4 = &mut ((*_1).0: std::option::Option<anyhow::Error>); _9 = const true; _3 = Option::<anyhow::Error>::take(move _4) -> return bb1",
        "let r3 := stack"),
      (1,"_6 = &mut ((*_1).1: std::option::Option<anyhow::Error>); _5 = Option::<anyhow::Error>::take(move _6) -> return bb2",
        "let r5 := heap"),
      (2,"_9 = const false; _2 = Option::<anyhow::Error>::or(move _3, move _5) -> return bb3","let r2 := r3 || r5"),
      (3,"_9 = const false; _7 = discriminant(_2); switchInt(move _7) -> [0: bb5, 1: bb6, otherwise: bb4]","let r7 := r2"),
      (5,"_0 = Result::<(), anyhow::Error>::Ok(const ()); goto bb7","let r0 := false"),
      (6,"_8 = move ((_2 as Some).0: anyhow::Error); _0 = Result::<(), anyhow::Error>::Err(copy _8); goto bb7",
        "let r0 := true"),
      (7,"return","")] },
  { file := "args-last-wins", name := "fn <impl at crates/bald-args-last-wins/src/lib.rs:173:1: 173:14>::finish("
    header := "deferred (empty : Bool) : Option Bool"
    dict := [
      (0,"_3 = &((*_1).0: std::vec::Vec<(Owner, anyhow::Error)>); _2 = Vec::<(Owner, anyhow::Error)>::is_empty(move _3) -> return bb1",
        "let r2 := empty"),
      (1,"switchInt(move _2) -> [0: bb3, otherwise: bb2]",""),
      (2,"_0 = Result::<(), anyhow::Error>::Ok(const ()); goto bb5","let r0 := false"),
      (3,"_6 = &mut ((*_1).0: std::vec::Vec<(Owner, anyhow::Error)>); _5 = Vec::<(Owner, anyhow::Error)>::remove(move _6, const 0_usize) -> return bb4",""),
      (4,"_4 = move (_5.1: anyhow::Error); _0 = Result::<(), anyhow::Error>::Err(move _4); goto bb5","let r0 := true"),
      (5,"return","")] },
  -- Var::Incremental is tag 4. Only presence and failure are live after the switch.
  { file := "env", name := "fn <impl at crates/bald-env/src/lib.rs:20:9: 20:17>::name("
    header := "varName : Option String"
    numeric := [2]
    dict := [
      (0,"_2 = discriminant(_1); switchInt(move _2) -> [0: bb71, 1: bb70, 2: bb69, 3: bb68, 4: bb67, 5: bb66, 6: bb65, 7: bb64, 8: bb63, 9: bb62, 10: bb61, 11: bb60, 12: bb59, 13: bb58, 14: bb57, 15: bb56, 16: bb55, 17: bb54, 18: bb53, 19: bb52, 20: bb51, 21: bb50, 22: bb49, 23: bb48, 24: bb47, 25: bb46, 26: bb45, 27: bb44, 28: bb43, 29: bb42, 30: bb41, 31: bb40, 32: bb39, 33: bb38, 34: bb37, 35: bb36, 36: bb35, 37: bb34, 38: bb33, 39: bb32, 40: bb31, 41: bb30, 42: bb29, 43: bb28, 44: bb27, 45: bb26, 46: bb25, 47: bb24, 48: bb23, 49: bb22, 50: bb21, 51: bb20, 52: bb19, 53: bb18, 54: bb17, 55: bb16, 56: bb15, 57: bb14, 58: bb13, 59: bb12, 60: bb11, 61: bb10, 62: bb9, 63: bb8, 64: bb7, 65: bb6, 66: bb5, 67: bb4, 68: bb3, 69: bb2, otherwise: bb1]","let r2 := (4 : Nat)"),
      (67,"_0 = const \"BALD_INCREMENTAL\"; goto bb72","let r0 := \"BALD_INCREMENTAL\""),
      (72,"return","")] },
  { file := "env", name := "fn get("
    header := "readEnv (env : Env) : Option Env"
    dict := [
      (0,"_2 = Var::name(copy _1) -> return bb1","varName.bind fun r2 =>"),
      (1,"_0 = var_os::<&str>(move _2) -> return bb2","let r0 := if r2 == \"BALD_INCREMENTAL\" then env else none"),
      (2,"return","")] },
  { file := "env", name := "fn refuse("
    header := "refused : Bool"
    total := true
    dict := [
      (0,"_4 = EnvError { var: copy _1, value: copy _2, expected: copy _3 }; _0 = Result::<T, EnvError>::Err(move _4); return",
        "let r0 := true")] },
  { file := "env", name := "fn present("
    header := "present (env : Env) : Option Bool"
    dict := [
      (0,"_10 = const false; _10 = const true; _4 = discriminant(_2); switchInt(move _4) -> [1: bb2, 0: bb1, otherwise: bb11]","let r4 := env.isSome"),
      (1,"_10 = const false; _9 = move _2; _0 = Result::<Option<OsString>, EnvError>::Ok(copy _9); goto bb6",
        "let r0 := false"),
      (2,"_6 = &((_2 as Some).0: std::ffi::OsString); _8 = <OsString as Deref>::deref(copy _6) -> return bb3",
        "let r8 := env.getD []"),
      (3,"_7 = OsStr::is_empty(copy _8) -> return bb4","let r7 := r8.isEmpty"),
      (4,"switchInt(move _7) -> [0: bb1, otherwise: bb5]",""),
      (5,"_10 = const false; _5 = move ((_2 as Some).0: std::ffi::OsString); _0 = refuse::<Option<OsString>>(copy _1, copy _5, copy _3) -> return bb12",
        "let r0 := refused"),
      (6,"return",""),
      (12,"goto bb6","")] },
  { file := "env", name := "fn words_value::{closure#0}("
    header := "same (value word : Bytes) : Bool"
    total := true
    dict := [
      (0,"_5 = no_retag copy (*_2); _3 = copy ((*_5).0: &str); _6 = no_retag copy ((*_1).0: &std::ffi::OsString); _4 = &_3; _0 = <OsString as PartialEq<&str>>::eq(copy _6, move _4) -> return bb1",
        "let r0 := value == word"),
      (1,"return","")] },
  { file := "env", name := "fn words_value("
    header := "words (env : Env) (table : List Bytes) : Option Bool"
    dict := [
      (0,"_23 = const false; _8 = present(copy _1, copy _2, copy _4) -> return bb1","(present env).bind fun r8 =>"),
      (1,"_7 = <Result<Option<OsString>, EnvError> as Try>::branch(move _8) -> return bb2","let r7 := r8"),
      (2,"_9 = discriminant(_7); switchInt(move _9) -> [0: bb4, 1: bb5, otherwise: bb3]","let r9 := r7"),
      (4,"_11 = move ((_7 as Continue).0: std::option::Option<std::ffi::OsString>); _12 = discriminant(_11); switchInt(move _12) -> [1: bb7, 0: bb6, otherwise: bb3]",
        "let r12 := env.isSome"),
      (5,"_10 = move ((_7 as Break).0: std::result::Result<!, EnvError>); _0 = <Result<Option<T>, EnvError> as FromResidual<Result<!, EnvError>>>::from_residual(copy _10) -> return bb14",
        "let r0 := true"),
      (6,"_5 = Option::<T>::None; _0 = Result::<Option<T>, EnvError>::Ok(move _5); goto bb14","let r0 := false"),
      (7,"_23 = const true; _6 = copy ((_11 as Some).0: std::ffi::OsString); _15 = core::slice::<impl [(&str, T)]>::iter(copy _3) -> return bb8",
        "let r23 := true; let r6 := env.getD []; let r15 := table"),
      (8,"_14 = &mut _15; _17 = &_6; _16 = " ++ predicate ++ " { value: move _17 }; _13 = <std::slice::Iter<'_, (&str, T)> as Iterator>::find::<" ++ predicate ++ ">(move _14, move _16) -> return bb9",
        "let r13 := r15.find? (same r6)"),
      (9,"_18 = discriminant(_13); switchInt(move _18) -> [0: bb10, 1: bb11, otherwise: bb3]","let r18 := r13.isSome"),
      (10,"_23 = const false; _21 = move _6; _0 = refuse::<Option<T>>(copy _1, move _21, copy _4) -> return bb19",
        "let r23 := false; let r0 := refused"),
      (11,"_22 = no_retag copy ((_13 as Some).0: &(&str, T)); _19 = copy ((*_22).1: T); _20 = Option::<T>::Some(copy _19); _0 = Result::<Option<T>, EnvError>::Ok(move _20); goto bb12",
        "let r0 := false"),
      (12,"switchInt(copy _23) -> [0: bb13, otherwise: bb16]",""),
      (13,"_23 = const false; goto bb14",""),
      (14,"return",""),
      (16,"drop(_6) -> return bb13",""),
      (19,"goto bb12","")] },
  { file := "env", name := "fn switch_value("
    header := "switchValue (env : Env) : Option Bool"
    dict := [
      (0,"_4 = const switch_value::promoted[0]; _3 = copy _4 as &[(&str, bool)] (PointerCoercion(Unsize, Implicit)); _0 = words_value::<bool>(copy _1, copy _2, move _3, const \"0 or 1\") -> return bb1",
        "(words env [[48],[49]]).bind fun r0 =>"),
      (1,"return","")] },
  { file := "env", name := "fn switch("
    header := "envSwitch (env : Env) : Option Bool"
    dict := [
      (0,"_2 = get(copy _1) -> return bb1","(readEnv env).bind fun r2 =>"),
      (1,"_0 = switch_value(copy _1, move _2) -> return bb2","(switchValue r2).bind fun r0 =>"),
      (2,"return","")] },
  { file := "env", name := "fn check_incremental("
    header := "incremental (r1 : Bool) (env : Env) : Option Bool"
    dict := [
      (0,"switchInt(copy _1) -> [0: bb1, otherwise: bb7]",""),
      (1,"_4 = Var::Incremental; _3 = switch(move _4) -> return bb2","(envSwitch env).bind fun r3 =>"),
      (2,"_2 = <Result<Option<bool>, EnvError> as Try>::branch(move _3) -> return bb3","let r2 := r3"),
      (3,"_5 = discriminant(_2); switchInt(move _5) -> [0: bb5, 1: bb6, otherwise: bb4]","let r5 := r2"),
      (5,"_7 = copy ((_2 as Continue).0: std::option::Option<bool>); goto bb7",""),
      (6,"_6 = move ((_2 as Break).0: std::result::Result<!, EnvError>); _0 = <Result<(), EnvError> as FromResidual<Result<!, EnvError>>>::from_residual(copy _6) -> return bb8",
        "let r0 := true"),
      (7,"_0 = Result::<(), EnvError>::Ok(const ()); goto bb8","let r0 := false"),
      (8,"return","")] },
  { file := "args", name := "fn parse_with_diagnostics_inner("
    header := "finalGuards (s : Columns) : Option Exit"
    start := 262
    stop := [(308,"some r0"), (277,"some (.next s)")]
    dict := [
      (262,"_373 = &mut (_124.11: bald_args_state::pe_sizes::SizeErrors); _372 = SizeErrors::finish(move _373) -> return bb263",
        "(sizes s.stack s.heap).bind fun r372 =>"),
      (263,"_371 = <Result<(), anyhow::Error> as Try>::branch(move _372) -> return bb264","let r371 := r372"),
      (264,"_374 = discriminant(_371); switchInt(move _374) -> [0: bb265, 1: bb266, otherwise: bb2]","let r374 := r371"),
      (265,"_378 = &mut (_124.12: bald_args_last_wins::Deferred); _377 = bald_args_last_wins::Deferred::finish(move _378) -> return bb267",
        "(deferred s.deferredEmpty).bind fun r377 =>"),
      (266,"_375 = move ((_371 as Break).0: std::result::Result<!, anyhow::Error>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _375) -> return bb785",
        "let r0 := Exit.error .size"),
      (267,"_376 = <Result<(), anyhow::Error> as Try>::branch(move _377) -> return bb268","let r376 := r377"),
      (268,"_379 = discriminant(_376); switchInt(move _379) -> [0: bb269, 1: bb270, otherwise: bb2]","let r379 := r376"),
      (269,"_383 = &mut _124; _382 = bald_args_parse_c::optimization::finish_order(copy _383) -> return bb271",
        "(finishOrder s).bind fun (r382,s) =>"),
      (270,"_380 = move ((_376 as Break).0: std::result::Result<!, anyhow::Error>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _380) -> return bb786",
        "let r0 := Exit.error .deferred"),
      (271,"_381 = <Result<(), anyhow::Error> as Try>::branch(move _382) -> return bb272","let r381 := r382"),
      (272,"_384 = discriminant(_381); switchInt(move _384) -> [0: bb273, 1: bb274, otherwise: bb2]","let r384 := !r381"),
      (273,"_388 = &mut (_124.2: bald_args_state::CommonState<'_>); _389 = &mut (_124.7: bald_args_macho::MachoArgs); _387 = bald_args_parse_macho::finish_order(copy _388, copy _389) -> return bb275",
        "(machoOrder s.machEmpty).bind fun r387 =>"),
      (274,"_385 = move ((_381 as Break).0: std::result::Result<!, anyhow::Error>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _385) -> return bb787",
        "let r0 := Exit.error .elf"),
      (275,"_386 = <Result<(), anyhow::Error> as Try>::branch(move _387) -> return bb276","let r386 := r387"),
      (276,"_390 = discriminant(_386); switchInt(move _390) -> [0: bb277, 1: bb278, otherwise: bb2]","let r390 := !r386"),
      (278,"_391 = move ((_386 as Break).0: std::result::Result<!, anyhow::Error>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _391) -> return bb788",
        "let r0 := Exit.error .macho"),
      (785,"goto bb308",""),
      (786,"goto bb308",""),
      (787,"goto bb308",""),
      (788,"goto bb308","")] },
  { file := "args", name := "fn parse_with_diagnostics_inner("
    header := "quiet (s : Columns) (env : Env) (r11 : Bool) : Option Exit"
    start := 217
    stop := [(308,"some r0"), (262,"finalGuards s")]
    dict := [
      (217,"switchInt(copy _11) -> [0: bb228, otherwise: bb218]",""),
      (218,"_313 = &_46; _314 = const parse_with_diagnostics_inner::<'_, I>::promoted[2]; _312 = <bald_driver_options::Driver as PartialEq>::eq(move _313, move _314) -> return bb219",
        "let r312 := driverEq 1 0"),
      (219,"switchInt(move _312) -> [0: bb228, otherwise: bb220]",""),
      (228,"_325 = copy (((_124.2: bald_args_state::CommonState<'_>).16: bald_args_gnu_defaults::Information).0: bool); switchInt(move _325) -> [0: bb229, otherwise: bb230]",
        "let r325 := s.format"),
      (229,"_326 = copy (((_124.4: bald_args_state::ElfLinkState).1: bald_args_elf::LinkingArgs).7: bool); switchInt(move _326) -> [0: bb236, otherwise: bb230]",
        "let r326 := s.verbose"),
      (236,"switchInt(copy _11) -> [0: bb262, otherwise: bb237]",""),
      (237,"_337 = &_46; _338 = const parse_with_diagnostics_inner::<'_, I>::promoted[1]; _336 = <bald_driver_options::Driver as PartialEq>::eq(move _337, move _338) -> return bb238",
        "let r336 := driverEq 1 1"),
      (238,"switchInt(move _336) -> [0: bb244, otherwise: bb239]",""),
      (239,"_342 = &_124; _341 = check_gnu_filtees(copy _342) -> return bb240",
        "(gnuFiltees s.filterEmpty s.auxEmpty).bind fun r341 =>"),
      (240,"_340 = Result::<(), &str>::map_err::<anyhow::Error, fn(&str) -> anyhow::Error {invalid_invocation::<&str>}>(move _341, invalid_invocation::<&str>) -> return bb241",
        "let r340 := r341"),
      (241,"_339 = <Result<(), anyhow::Error> as Try>::branch(move _340) -> return bb242","let r339 := r340"),
      (242,"_343 = discriminant(_339); switchInt(move _343) -> [0: bb244, 1: bb243, otherwise: bb2]","let r343 := r339 != 0"),
      (243,"_344 = move ((_339 as Break).0: std::result::Result<!, anyhow::Error>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, anyhow::Error>>>::from_residual(copy _344) -> return bb782",
        "let r0 := Exit.error (if r339 == 1 then .filter else .auxiliary)"),
      (244,"_348 = &(_124.7: bald_args_macho::MachoArgs); _350 = copy ((_124.2: bald_args_state::CommonState<'_>).3: bald_args_output_mode::OutputMode); _349 = bald_args_output_mode::OutputMode::relocatable(move _350) -> return bb245",
        "gnuReloc.bind fun r349 =>"),
      (245,"_347 = MachoArgs::selected_platform_error(move _348, move _349) -> return bb246",
        "(platform s.ld64 s.outputOption r349).bind fun r347 =>"),
      (246,"_346 = &_347; _345 = Option::<&str>::is_some(move _346) -> return bb247","let r345 := r347"),
      (247,"switchInt(move _345) -> [0: bb252, otherwise: bb248]",""),
      (252,"_357 = &(_124.7: bald_args_macho::MachoArgs); _359 = copy ((_124.2: bald_args_state::CommonState<'_>).3: bald_args_output_mode::OutputMode); _358 = bald_args_output_mode::OutputMode::relocatable(move _359) -> return bb253",
        "gnuReloc.bind fun r358 =>"),
      (253,"_356 = MachoArgs::selected_platform_error(move _357, move _358) -> return bb254",
        "(platform s.ld64 s.outputOption r358).bind fun r356 =>"),
      (254,"_360 = discriminant(_356); switchInt(move _360) -> [1: bb255, 0: bb258, otherwise: bb2]","let r360 := r356"),
      (258,"_368 = copy (((_124.4: bald_args_state::ElfLinkState).1: bald_args_elf::LinkingArgs).32: bool); _367 = check_incremental(move _368) -> return bb259",
        "let r368 := s.requested; (incremental r368 env).bind fun r367 =>"),
      (259,"_366 = <Result<(), EnvError> as Try>::branch(move _367) -> return bb260","let r366 := r367"),
      (260,"_369 = discriminant(_366); switchInt(move _369) -> [0: bb262, 1: bb261, otherwise: bb2]","let r369 := r366"),
      (261,"_370 = move ((_366 as Break).0: std::result::Result<!, bald_env::EnvError>); _0 = <Result<ControlFlow<String, bald_args_types::Args<'_>>, anyhow::Error> as FromResidual<Result<!, EnvError>>>::from_residual(copy _370) -> return bb784",
        "let r0 := Exit.error .incremental"),
      (782,"goto bb308",""),
      (784,"goto bb308","")] },
  { file := "args", name := "fn parse_with_diagnostics_inner("
    header := "run (s : Columns) (env : Env) : Option Exit"
    start := 195
    stop := [(217,"quiet s env true")]
    dict := [
      (195,"_283 = discriminant(_281); switchInt(move _283) -> [1: bb196, 0: bb198, otherwise: bb2]","let r283 := false"),
      (198,"_290 = &((_124.2: bald_args_state::CommonState<'_>).3: bald_args_output_mode::OutputMode); _289 = bald_args_output_mode::OutputMode::lld(move _290) -> return bb199",
        "gnuLld.bind fun r289 =>"),
      (199,"switchInt(move _289) -> [0: bb200, otherwise: bb210]",""),
      (200,"_291 = copy ((_124.9: bald_args_pe::PeArgs).106: bool); switchInt(move _291) -> [0: bb201, otherwise: bb210]","let r291 := s.peLink"),
      (201,"_292 = copy ((_124.7: bald_args_macho::MachoArgs).77: bool); switchInt(move _292) -> [0: bb202, otherwise: bb210]","let r292 := s.ld64"),
      (202,"_297 = &(((_124.2: bald_args_state::CommonState<'_>).0: bald_args_common::CommonArgs<'_>).2: std::path::PathBuf); _296 = <PathBuf as Deref>::deref(move _297) -> return bb203",
        "let r296 := s.output"),
      (203,"_295 = std::path::Path::as_os_str(copy _296) -> return bb204","let r295 := r296"),
      (204,"_294 = &_295; _298 = const parse_with_diagnostics_inner::<'_, I>::promoted[3]; _293 = <&OsStr as PartialEq<&str>>::eq(move _294, move _298) -> return bb205",
        "let r293 := r295 == [45]"),
      (205,"switchInt(move _293) -> [0: bb210, otherwise: bb206]",""),
      (206,"_300 = const \"./-\"; _299 = <&str as std::convert::Into<PathBuf>>::into(move _300) -> return bb207",
        "let r299 := ([46,47,45] : Bytes)"),
      (207,"drop((((_124.2: bald_args_state::CommonState<'_>).0: bald_args_common::CommonArgs<'_>).2: std::path::PathBuf)) -> return bb208",""),
      (208,"_439 = const true; (((_124.2: bald_args_state::CommonState<'_>).0: bald_args_common::CommonArgs<'_>).2: std::path::PathBuf) = move _299; goto bb210",
        "let s := { s with output := r299 }"),
      (210,"_301 = discriminant((((_124.14: bald_args_state::OptimizationState).0: bald_args_elf::OptimizationArgs).22: std::option::Option<bald_elf_types::Arch>)); switchInt(move _301) -> [1: bb211, 0: bb217, otherwise: bb2]",
        "let r301 := s.emulation")] },
  ]

private def edits (predicate other : String) : List (String × Nat × String × String) := [
  ("fn <impl at crates/bald-driver-options/src/lib.rs:7:30: 7:39>::eq(",0,"move _4","move _3"),
  ("fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::lld(",1,"const false","const true"),
  ("fn <impl at crates/bald-args-output-mode/src/lib.rs:24:1: 24:9>::kind(",5,"Executable","Shared"),
  ("fn <impl at crates/bald-args-output-mode/src/lib.rs:132:1: 132:16>::requests(",9,"shared: move _5","shared: move _6"),
  ("fn check_filtees(",4,"move _6, move _8","move _8, move _6"),
  ("fn check_filtees(",6,"-f may","-F may"),
  ("fn check_filtees(",10,"-F may","-f may"),
  ("fn check_gnu_filtees(",0,"::shared","::pie"),
  ("fn check_gnu_filtees(",3,"copy _4, copy _6","copy _6, copy _4"),
  ("fn check_gnu_filtees(",3,"usize>::None","usize>::Some(const 1_usize)"),
  ("fn <impl at crates/bald-args-macho/src/lib.rs:431:1: 431:15>::uses_macho_options(",2,"::is_some","::is_none"),
  ("fn <impl at crates/bald-args-macho/src/lib.rs:431:1: 431:15>::selected_platform_error(",3,"::None","::Some"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::take(",0,"Option::<OrderFile>::take","Option::<OrderFile>::clone"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::take(",3,"_3 as Some","_4 as Some"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::take(",2,"move _3","move _4"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:22:1: 22:12>::take_macho(",0,"(*_1).5","(*_1).2"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:22:1: 22:12>::take_macho(",0,"std::mem::take","std::mem::replace"),
  ("fn ordering::<impl at crates/bald-args-state/src/ordering.rs:51:1: 51:14>::has_call_graph(",2,"1: bb3","1: bb1"),
  ("fn finish_order(_1: &mut ParseState",0,"Orders).0","Orders).1"),
  ("fn finish_order(_1: &mut ParseState",0,"std::mem::take","std::mem::replace"),
  ("fn finish_order(_1: &mut ParseState",1,"Orders).2","Orders).3"),
  ("fn finish_order(_1: &mut ParseState",1,"::take","::clone"),
  ("fn finish_order(_1: &mut ParseState",2,"uses_macho_options","ld64_syntax"),
  ("fn finish_order(_1: &mut ParseState",3,"0: bb9","0: bb4"),
  ("fn finish_order(_1: &mut ParseState",10,"_3.1","_3.2"),
  ("fn finish_order(_1: &mut ParseState",11,"0: bb12","0: bb16"),
  ("fn finish_order(_1: &mut ParseState",12,"Orders).3","Orders).4"),
  ("fn finish_order(_1: &mut ParseState",13,"0: bb16","0: bb14"),
  ("fn finish_order(_1: &mut ParseState",14,"incompatible","compatible"),
  ("fn finish_order(_1: &mut ParseState",15,"::Err","::Ok"),
  ("fn finish_order(_1: &mut ParseState",28,"discriminant(_5)","discriminant(_3)"),
  ("fn finish_order(_1: &mut ParseState",28,"0: bb49","0: bb29"),
  ("fn finish_order(_1: &mut ParseState",49,"0: bb53","0: bb50"),
  ("fn finish_order(_1: &mut ParseState",53,"move _3","move _5"),
  ("fn finish_order(_1: &mut ParseState",53,"_79 = const false","_79 = const true"),
  ("fn finish_order(_1: &mut ParseState",54,"OptimizationArgs).4","OptimizationArgs).5"),
  ("fn finish_order(_1: &mut ParseState",54,"move _49","move _48"),
  ("fn finish_order(_1: &mut ParseState",56,"Orders).3","Orders).4"),
  ("fn finish_order(_1: &mut ParseState",56,"Requests::take","Requests::symbols"),
  ("fn finish_order(_1: &mut ParseState",57,"discriminant(_50)","discriminant(_52)"),
  ("fn finish_order(_1: &mut ParseState",58,"2: bb61","2: bb59"),
  ("fn finish_order(_1: &mut ParseState",61,"may not be used together","may be used together"),
  ("fn finish_order(_1: &mut ParseState",62,"::Err","::Ok"),
  ("fn finish_order(_1: &mut ParseState",76,"::Ok","::Err"),
  ("fn finish_order(_1: &mut ParseState",78,"discriminant(_5)","discriminant(_3)"),
  ("fn finish_order(_1: &mut ParseState",79,"copy _79","copy _80"),
  ("fn finish_order(_1: &mut ParseState",93,"copy _80","copy _79"),
  ("fn finish_order(_1: &mut ParseState",95,"_3.1","_3.5"),
  ("fn finish_order(_1: &mut CommonState",0,"Orders::take_macho","Orders::macho_section"),
  ("fn finish_order(_1: &mut CommonState",1,"move _4","move _5"),
  ("fn finish_order(_1: &mut CommonState",3,"::next","::last"),
  ("fn finish_order(_1: &mut CommonState",4,"discriminant(_7)","discriminant(_6)"),
  ("fn finish_order(_1: &mut CommonState",23,"::Ok","::Err"),
  ("fn pe_sizes::<impl at crates/bald-args-state/src/pe_sizes.rs:17:1: 17:16>::finish(",2,"move _5","move _3"),
  ("fn <impl at crates/bald-args-last-wins/src/lib.rs:173:1: 173:14>::finish(",3,"0_usize","1_usize"),
  ("fn <impl at crates/bald-env/src/lib.rs:20:9: 20:17>::name(",67,"BALD_INCREMENTAL","BALD_CACHE"),
  ("fn refuse(",0,"::Err","::Ok"),
  ("fn present(",3,"is_empty","len"),
  ("fn words_value::{closure#0}(",0,"::eq(","::ne("),
  ("fn words_value(",8,"value: move _17","value: move _6"),
  ("fn words_value(",8,"_16 = " ++ predicate,"_16 = " ++ other),
  ("fn words_value(",8,"::find::<" ++ predicate,"::find::<" ++ other),
  ("fn words_value(",8,"::find","::last"),
  ("fn switch_value(",0,"promoted[0]","promoted[1]"),
  ("fn check_incremental(",1,"::Incremental","::Cache"),
  ("fn parse_with_diagnostics_inner(",262,"_124.11","_124.12"),
  ("fn parse_with_diagnostics_inner(",265,"_124.12","_124.11"),
  ("fn parse_with_diagnostics_inner(",269,"finish_order","read_order"),
  ("fn parse_with_diagnostics_inner(",273,"_124.7","_124.2"),
  ("fn parse_with_diagnostics_inner(",275,"move _387","move _382"),
  ("fn parse_with_diagnostics_inner(",218,"promoted[2]","promoted[1]"),
  ("fn parse_with_diagnostics_inner(",228,".0: bool",".1: bool"),
  ("fn parse_with_diagnostics_inner(",229,".7: bool",".6: bool"),
  ("fn parse_with_diagnostics_inner(",237,"promoted[1]","promoted[2]"),
  ("fn parse_with_diagnostics_inner(",239,"copy _342","copy _337"),
  ("fn parse_with_diagnostics_inner(",240,"invalid_invocation","literal"),
  ("fn parse_with_diagnostics_inner(",245,"move _349","move _350"),
  ("fn parse_with_diagnostics_inner(",253,"move _358","move _349"),
  ("fn parse_with_diagnostics_inner(",258,".32: bool",".31: bool"),
  ("fn parse_with_diagnostics_inner(",259,"_367","_368"),
  ("fn parse_with_diagnostics_inner(",195,"_281","_283"),
  ("fn parse_with_diagnostics_inner(",198,"::lld","::shared"),
  -- The former lld_link slot now selects no_default_libraries, also a bool.
  ("fn parse_with_diagnostics_inner(",200,".106:",".105:"),
  ("fn parse_with_diagnostics_inner(",200,".106:",".104:"),
  ("fn parse_with_diagnostics_inner(",200,".106:",".102:"),
  ("fn parse_with_diagnostics_inner(",201,".77:",".76:"),
  ("fn parse_with_diagnostics_inner(",202,".2: std::path",".1: std::path"),
  ("fn parse_with_diagnostics_inner(",204,"[3]","[2]"),
  ("fn parse_with_diagnostics_inner(",206,"./-","-"),
  ("fn parse_with_diagnostics_inner(",210,".22:",".21:"),
  ("fn parse_with_diagnostics_inner(",239,"return: bb240","return: bb244"),
  ("fn parse_with_diagnostics_inner(",258,"return: bb259","return: bb262"),
  ("fn parse_with_diagnostics_inner(",269,"return: bb271","return: bb273"),
  ("fn parse_with_diagnostics_inner(",273,"return: bb275","return: bb277"),
  ("fn parse_with_diagnostics_inner(",195,"0: bb198","0: bb196"),
  ("fn parse_with_diagnostics_inner(",205,"0: bb210","0: bb206"),
  ("fn parse_with_diagnostics_inner(",210,"0: bb217","0: bb211"),
  ("fn parse_with_diagnostics_inner(",229,"0: bb236","0: bb230"),
  ("fn parse_with_diagnostics_inner(",238,"0: bb244","0: bb239"),
  ("fn parse_with_diagnostics_inner(",242,"1: bb243","1: bb244"),
  ("fn parse_with_diagnostics_inner(",260,"1: bb261","1: bb262"),
  ("fn parse_with_diagnostics_inner(",272,"0: bb273","0: bb274"),
  ("fn parse_with_diagnostics_inner(",276,"0: bb277","0: bb278"),
  ]

private def anchors (dir : System.FilePath) : IO Unit := do
  unless (← body (← IO.FS.readFile (dir / "env.mir")) "const switch_value::promoted[0]:") ==
      [["_4 = const \"0\"", "_3 = &(*_4)", "_2 = (move _3, const false)", "_7 = const \"1\"", "_6 = &(*_7)", "_5 = (move _6, const true)", "_1 = [move _2, move _5]", "_0 = &_1", "return"]] do throw (IO.userError "const switch_value::promoted[0]:")
  unless (← body (← IO.FS.readFile (dir / "args.mir")) "const parse_with_diagnostics_inner::promoted[1]:") ==
      [["_1 = bald_driver_options::Driver::Gnu", "_0 = &_1", "return"]] do throw (IO.userError "const parse_with_diagnostics_inner::promoted[1]:")
  unless (← body (← IO.FS.readFile (dir / "args.mir")) "const parse_with_diagnostics_inner::promoted[2]:") ==
      [["_1 = bald_driver_options::Driver::Native", "_0 = &_1", "return"]] do throw (IO.userError "const parse_with_diagnostics_inner::promoted[2]:")
  unless (← body (← IO.FS.readFile (dir / "args.mir")) "const parse_with_diagnostics_inner::promoted[3]:") ==
      [["_1 = const \"-\"", "_0 = &_1", "return"]] do throw (IO.userError "const parse_with_diagnostics_inner::promoted[3]:")
  let rows ← body (← IO.FS.readFile (dir / "args.mir")) "fn parse_with_diagnostics_inner("
  unless rows[194]?.bind (block "") == some
      ("_282 = &mut _124; _281 = finish_options(copy _282, copy _42, copy _11) -> return bb195", .next 195) &&
      rows[277]?.bind List.head? == some "_392 = copy ((_124.2: bald_args_state::CommonState<'_>).8: bool)" do
    throw (IO.userError "continuation boundary")

private def reject (p : Slice) (rows : List (List String)) (pc : Nat)
    (before after : String) : IO Unit := do
  let some row := rows[pc]? | throw (IO.userError "missing mutation site")
  let changed := row.map (·.replace before after)
  unless changed != row do throw (IO.userError s!"missing operand {before}")
  try
    let _ ← compile p (rows.set pc changed) 128 p.start
  catch e =>
    if e.toString.contains s!"{p.name} bb{pc}: unexpected" then return
    throw e
  throw (IO.userError s!"accepted {p.name} bb{pc} mutation {before}")

def generate (dir : System.FilePath) : IO Unit := do
  anchors dir
  let env ← IO.FS.readFile (dir / "env.mir")
  let some predicate := wordsClosure? env
    | throw (IO.userError "unexpected words_value closure")
  -- Moving every occurrence together must work. Moving just the signature
  -- or changing the file even consistently must fail.
  let moved := (predicate.replace "lib.rs:" "lib.rs:1").replace ": " ": 1"
  unless wordsClosure? (env.replace predicate moved) == some moved &&
      (wordsClosure? (env.replace ("&mut " ++ predicate) ("&mut " ++ moved))).isNone &&
      (wordsClosure? (env.replace predicate (predicate.replace "lib.rs" "other.rs"))).isNone &&
      (wordsClosure? (env.replace predicate (predicate.replace "lib.rs:" "lib.rs:x"))).isNone do
    throw (IO.userError "words_value closure location controls")
  let catalog := catalog predicate
  let edits := edits predicate moved
  let mut defs := "import DriverPreFinishTypes\nnamespace DriverPreFinish\n"
  let mut count := 0
  for p in catalog do
    let src ← if p.file == "env" then pure env else IO.FS.readFile (dir / (p.file ++ ".mir"))
    let rows ← body src p.name
    let term ← compile p rows 128 p.start
    for (name,pc,before,after) in edits do
      if name == p.name && (p.dict.lookup pc).isSome then
        reject p rows pc before after
        count := count + 1
    defs := defs ++ s!"\ndef {p.header} :=\n  " ++ term.replace "\n" "\n  " ++ "\n"
  unless count == edits.length do throw (IO.userError "missing mutation")
  IO.println s!"{catalog.length} MIR slices, rejected {count} operand mutations"
  IO.FS.writeFile (dir / "DriverPreFinishMir.lean") defs

end PreFinishExtract

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  PreFinishExtract.generate dir
