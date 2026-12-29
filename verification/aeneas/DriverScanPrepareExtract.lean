import DynRust

/-!
Normal-path MIR slices at the first x86-64 scan. Regenerate in a temporary
directory for *each* dev profile (debug assertions and overflow checks
both on, both off). Use verification/proof_mir.py on bald-<name> for
elf-types, layout-dyn-common, layout-dyn-scan, layout-gnu-got-exports,
reloc, reloc-scan, reloc-scan-dispatch and reloc-scan-x86-64. Write
<name>.mir in DIR. From verification/aeneas with an absolute DIR on
LEAN_PATH, run these steps with -DwarningAsError=true:

    lean -R .. -o DIR/DynRust.olean ../DynRust.lean
    lean -o DIR/DriverScanPrepareExtractTypes.olean DriverScanPrepareExtractTypes.lean
    lean --run DriverScanPrepareExtract.lean DIR
    lean -DwarningAsError=true -o DIR/DriverScanPrepareExtractMir.olean DIR/DriverScanPrepareExtractMir.lean
    lean -o DIR/DriverScanPrepareExtractProof.olean DriverScanPrepareExtractProof.lean
    lean DriverScanPrepareExtractControls.lean

DriverScanPrepareExtractSeeds additionally uses the matching kept ELF
catalog output for reloc and reloc-scan-x86-64, DriverScanDirectStep
and DriverScanSeeds.

DynRust extracts the bodies and reads normal successors. The dictionary
translates straight-line instructions at their original register numbers.
Only trusted dictionary fragments and decimal register numbers go into
Lean. The generated definitions have no fallback result for an unsupported
path (none). Cuts skip unrelated work, not branches of the flag policy.
This is a projection, not a proof of MIR parsing or Rust memory semantics.
-/

open Relr.Dynamic.Rust
namespace ScanExtract

structure Slice where
  file : String
  name : String
  header : String
  /-- PC, exact straight-line commands, Lean operations. -/
  dict : List (Nat × String × String)
  start : Nat := 0
  stop : List (Nat × String) := []
  cuts : List (Nat × Nat) := []
  /-- Additional frame checks across the full regions containing new slices. -/
  audit : List (Nat × Nat) := []
  numeric : List Nat := []
  total : Bool := false
  result : String := "r0"

def body (src name : String) : IO (List (List String)) := do
  let src := if name.endsWith "is_ppc64(" || name.endsWith "is_riscv(" then src.replace ("// MIR FOR CTFE\n" ++ name) ("// MIR FOR CTFE\nctfe " ++ name) else src
  let [sig] := (src.splitOn "\n").filter (·.startsWith name)
    | throw (IO.userError s!"missing or ambiguous {name}")
  let some rows := extract src (sig.dropEnd 2).toString
    | throw (IO.userError s!"cannot decode {sig}")
  return rows

def block (row : List String) : Option (String × Edge) := do
  let last::rev := row.reverse | none
  -- DynRust.switch? expects a register. Retain the Some payload separately
  -- from the discriminant in the one switch on a projected place.
  let term := last.replace "switchInt(copy ((_352 as Some).0: u16))" "switchInt(copy _352)"
  let (call,edge) ← exit? term
  return (String.intercalate "; " (rev.reverse ++ call.toList),edge)

/-- Audit even the skipped regions. Walk *all* normal successors up to
the next entry, including loops and early returns. Check for a direct
write, move, or mutable borrow of each live register. This syntactic
guard does not prove normal completion, memory safety or aliasing. -/
private def frame (p : Slice) (rows : List (List String)) (first last : Nat) : IO Unit := do
  let live := if p.name == "fn scan_pre(" then [1,2,3,4,5,6,7,9,10,11,21,22,23,24,25]
    else [1,2,3,4,6,7,11,12,14,16,18,20,23,44,52]
  let mut seen := []
  let mut todo := [first]
  for _ in [:rows.length + 1] do
    let pc::rest := todo | break
    todo := rest
    seen := pc :: seen
    if pc == last then continue
    let some lines := rows[pc]? | throw (IO.userError "missing cut block")
    for line in lines do
      let parts := line.splitOn " = "
      for i in live do
        let reg := "_" ++ toString i
        let touches := fun (text : String) =>
          ((text.splitOn reg).drop 1).any fun suffix => !(suffix.take 1).all Char.isDigit || suffix.isEmpty
        if (parts.length > 1 && touches (parts.headD "")) ||
            (["&mut ","&raw mut ","move "].any fun op =>
              ((line.splitOn op).drop 1).any fun rhs =>
                touches ((rhs.takeWhile fun c => c != ',').toString) && rhs.startsWith reg) then
          throw (IO.userError s!"live register {reg} in bb{pc}: {line}")
    let some term := lines.getLast? | throw (IO.userError "empty cut block")
    -- Only destinations matter for this traversal. Visit both outcomes.
    let term := if term.startsWith "switchInt(" then
      "switchInt(copy _0) -> [" ++ ((term.splitOn ") -> [").getLastD "") else term
    let some (_,edge) := exit? term | throw (IO.userError s!"bad cut edge: {term}")
    let dst := match edge with
      | .next n => [n]
      | .branch _ arms d => d :: arms.map Prod.snd
      | _ => []
    for n in dst do
      unless seen.contains n || todo.contains n do todo := n :: todo
  unless todo.isEmpty && seen.contains last do throw (IO.userError s!"broken cut bb{first} to bb{last}")

private def compile (p : Slice) (rows : List (List String)) : Nat → Nat → IO String
  | 0, _ => throw (IO.userError "cycle in slice")
  | fuel+1, pc => do
    if let some out := p.stop.lookup pc then return out
    if let some dst := p.cuts.lookup pc then return ← compile p rows fuel dst
    let some (expected,code) := p.dict.lookup pc
      | if p.total then throw (IO.userError s!"missing bb{pc}") else return "none"
    let some (cmd,edge) := rows[pc]?.bind block
      | throw (IO.userError s!"bad terminator in {p.name} bb{pc}")
    unless cmd == expected do throw (IO.userError s!"{p.name} bb{pc}: unexpected {cmd}")
    let next := compile p rows fuel
    let tail ← match edge with
      | .done => pure (if p.total then p.result else "some " ++ p.result)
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

/- x86-64 is Arch tag 0, X86 tag 3, Ppc32 tag 19. Dispatch uses this
specialization. The boolean input empty is dsos.is_empty(). The cuts
in scan_prepare skip the rejected-symbol walk, export selection setup
and export processing up to the DSO guard. The supplementary slice at
bb168 checks both lookup sources past that guard. In scan_pre the cut
skips EH, TLS and GOT candidates up to diagnostics initialization.
The per-file projection follows successful indexing.
View these as slices conditional on reaching each next region normally.
References and iterators are projected to their underlying contents.
The new_demands closure observes only whether filter_imports is called. -/
def catalog : List Slice := [
  { file := "elf-types", name := "fn <impl at crates/bald-elf-types/src/lib.rs:86:1: 86:10>::is_ppc64("
    header := "isPpc64 (tag : Nat) : Bool"
    numeric := [2]
    total := true
    dict := [
      (0,"_2 = discriminant(_1)","let r2 := tag"),
      (1,"_0 = const false","let r0 := false"),
      (2,"_0 = const true","let r0 := true"),
      (3,"","")] },
  { file := "layout-dyn-common", name := "fn binding::<impl at crates/bald-layout-dyn-common/src/binding.rs:21:1: 21:27>::may_preempt("
    header := "mayPreempt (shared : Bool) : Option Bool"
    dict := [
      (0,"_2 = copy ((*_1).0: bool)","let r2 := shared"),
      (2,"_0 = const false","let r0 := false"),
      (12,"","")] },
  { file := "layout-dyn-common", name := "fn binding::<impl at crates/bald-layout-dyn-common/src/binding.rs:21:1: 21:27>::may_preempt_any("
    header := "mayAny (shared : Bool) : Option Bool"
    dict := [
      (0,"_3 = BindingPolicy::<'_>::may_preempt(copy _1) -> return","(mayPreempt shared).bind fun r3 =>"),
      (1,"",""),
      (3,"_4 = copy ((*_1).0: bool)","let r4 := shared"),
      (6,"_0 = const false","let r0 := false"),
      (8,"","")] },
  { file := "layout-gnu-got-exports", name := "fn tls_binding("
    header := "tls (r2 r3 : Bool) : Option (Bool × Bool)"
    dict := [
      (0,"",""),
      (1,"",""),
      (2,"_0 = (const false, const false)","let r0 := (false,false)"),
      (6,"","")] },
  { file := "layout-gnu-got-exports", name := "fn mark("
    header := "mark (r2 : List UInt8) (r4 : Bool) : Option (List UInt8)"
    result := "r2"
    dict := [
      (0,"_7 = copy (_3.0: &[&bald_input_types::ObjectFile<'_>]); _8 = copy (_3.1: &[bald_dynamic::SharedObject<'_>])",""),
      (35,"","")] },
  { file := "reloc", name := "fn imports_ignored_strong("
    header := "ignored (r1 r2 r3 : Bool) : Bool"
    total := true
    dict := [
      (0,"",""),
      (1,"",""),
      (2,"_0 = const true","let r0 := true"),
      (3,"_0 = copy _3","let r0 := r3"),
      (4,"","")] },
  { file := "reloc-scan", name := "fn absolute_global("
    header := "absoluteGlobal (r1 : UInt8) : Bool"
    total := true
    dict := [
      (0,"_4 = BitOr(const GF_RELAXABLE, const GF_BASE_REL); _3 = BitOr(move _4, const GF_DYNAMIC); _2 = BitAnd(copy _1, move _3); _0 = Eq(move _2, const GF_RELAXABLE)",
        "let r4 := GF_RELAXABLE ||| GF_BASE_REL; let r3 := r4 ||| GF_DYNAMIC; let r2 := r1 &&& r3; let r0 := r2 == GF_RELAXABLE")] },
  { file := "reloc-scan", name := "fn local_zero_weak("
    header := "zeroWeak (r1 : UInt8) : Bool"
    total := true
    dict := [
      (0,"_3 = BitOr(const GF_UNDEFINED_WEAK, const GF_INTERPOSABLE); _2 = BitAnd(copy _1, move _3); _0 = Eq(move _2, const GF_UNDEFINED_WEAK)",
        "let r3 := GF_UNDEFINED_WEAK ||| GF_INTERPOSABLE; let r2 := r1 &&& r3; let r0 := r2 == GF_UNDEFINED_WEAK")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#1}("
    header := "ifunc (r2 : File) : Bool"
    total := true
    dict := [
      (0,"_4 = no_retag copy (*_2); _3 = copy ((*_4).34: bald_input_facts::symbol_features::SymbolFeatures); _0 = bald_input_facts::symbol_features::SymbolFeatures::has_ifunc(move _3) -> return",
        "let r0 := r2.hasIfunc"),
      (1,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#19}("
    header := "nonzero (r2 : File) : Bool"
    total := true
    dict := [
      (0,"_4 = no_retag copy (*_2); _5 = no_retag copy (*_4); _3 = copy ((*_5).3: u16); _0 = Ne(move _3, const 0_u16)",
        "let r3 := r2.machine; let r0 := r3 != 0")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#20}("
    header := "machine (r2 : File) : Nat"
    total := true
    dict := [
      (0,"_3 = no_retag copy (*_2); _0 = copy ((*_3).3: u16)","let r0 := r2.machine")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#23}("
    header := "interposes (lld pie : Bool) (r2 : UInt8) : Bool"
    total := true
    dict := [
      (0,"_3 = copy (*_2); _5 = BitAnd(copy _3, const bald_reloc_scan::GF_INTERPOSABLE); _4 = Ne(move _5, const 0_u8)",
        "let r3 := r2; let r5 := r3 &&& GF_INTERPOSABLE; let r4 := r5 != 0"),
      (1,"_0 = const true","let r0 := true"),
      (2,"_9 = no_retag copy ((*_1).0: &bool); _6 = copy (*_9)","let r6 := lld"),
      (3,"_10 = no_retag copy ((*_1).1: &bool); _7 = copy (*_10)","let r7 := pie"),
      (4,"_8 = BitAnd(copy _3, const bald_reloc_scan::GF_UNDEFINED_WEAK); _0 = Ne(move _8, const 0_u8)",
        "let r8 := r3 &&& GF_UNDEFINED_WEAK; let r0 := r8 != 0"),
      (5,"_0 = const false","let r0 := false"),
      (6,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#24}::{closure#0}("
    header := "step (pic r2 : Bool) (r3 : UInt8) : Bool"
    total := true
    dict := [
      (0,"_4 = copy (*_3); _6 = absolute_global(copy _4) -> return","let r4 := r3; let r6 := absoluteGlobal r4"),
      (1,"_5 = BitOr(copy _2, move _6); _9 = no_retag copy ((*_1).0: &bool); _8 = copy (*_9)",
        "let r5 := r2 || r6; let r8 := pic"),
      (2,"_7 = local_zero_weak(copy _4) -> return","let r7 := zeroWeak r4"),
      (3,"_7 = const false","let r7 := false"),
      (4,"_0 = BitOr(move _5, move _7)","let r0 := r5 || r7")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#24}("
    header := "chunk (pic : Bool) (r2 : List UInt8) : Bool"
    total := true
    dict := [
      (0,"_3 = core::slice::<impl [u8]>::iter(copy _2) -> return","let r3 := r2"),
      (1,"_5 = no_retag copy ((*_1).0: &bool); _4 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:560:34: 560:45} { pic: copy _5 }; _0 = <std::slice::Iter<'_, u8> as Iterator>::fold::<bool, {closure@crates/bald-layout-dyn-scan/src/lib.rs:560:34: 560:45}>(move _3, const false, move _4) -> return",
        "let r5 := pic; let r0 := r3.foldl (step r5) false"),
      (2,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare("
    numeric := [352]
    header := "scanPrepare (build : Call → List UInt8) (r2 : List File) (empty : Bool) (r5 : Args) : Option Prepared"
    audit := [(29, 201)]
    cuts := [(1, 10), (24, 27), (26, 27), (29, 168)]
    dict := [
      (0,"_435 = const false; _434 = const false; _433 = const false; _432 = const false; _431 = const false; _430 = const false; _429 = const false; _428 = const false; _422 = const false; _426 = const false; _424 = const false; _425 = const false; _423 = const false; _427 = const false; _6 = copy (_5.0: bald_layout_dyn_common::binding::BindingPolicy<'_>); _7 = copy (_5.1: bool); _8 = copy (_5.2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _9 = copy (_5.3: bool); _10 = copy (_5.4: bool); _11 = copy (_5.5: std::option::Option<bool>); _12 = copy (_5.6: bool); _13 = copy (_5.7: bool); _14 = copy (_5.8: bool); _15 = copy (_5.9: std::option::Option<&bald_script_sections::Sections>); _16 = copy (_5.12: &bald_layout_dyn_common::needed::NeededLibraries<'_>); _17 = copy (_5.13: bool); _18 = copy (_6.0: bool); _19 = copy (_6.2: std::option::Option<&bald_version_script::DynamicList>); _20 = copy (_6.5: std::option::Option<&bald_version_script::VersionScript>); _21 = copy (_6.6: &[std::string::String]); _22 = copy (_6.8: &std::collections::HashSet<std::vec::Vec<u8>, rustc_hash::FxBuildHasher>); _23 = copy (_6.7: bool); _25 = Option::<&Sections>::map::<HashSet<&[u8], FxBuildHasher>, {closure@crates/bald-layout-dyn-scan/src/lib.rs:134:20: 134:24}>(copy _15, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:134:20: 134:24}) -> return",
        "let r6 := r5; let r7 := r5.memtag; let r11 := r5.dynamicWeak; let r12 := r5.pieLoader; let r14 := r5.pie; let r18 := r6.shared; let r23 := r6.lld"),
      (10,"",""),
      (17,"_47 = Not(copy _18)","let r47 := !r18"),
      (18,"",""),
      (20,"_49 = core::slice::<impl [SharedObject<'_>]>::is_empty(copy _3) -> return","let r49 := empty"),
      (21,"_48 = Not(move _49)","let r48 := !r49"),
      (22,"_46 = tls_binding(copy _2, move _47, move _48, copy _14) -> return",
        "(tls r47 r48).bind fun r46 =>"),
      (23,"_44 = copy (_46.0: bool); _45 = copy (_46.1: bool)","let r44 := r46.1"),
      (27,"_53 = Par::iter::<'_, [&ObjectFile<'_>]>(copy _1, copy _2) -> return","let r53 := r2"),
      (28,"_52 = <rayon::slice::Iter<'_, &ObjectFile<'_>> as rayon::iter::ParallelIterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:143:42: 143:47}>(move _53, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:143:42: 143:47}) -> return",
        "let r52 := r53.any ifunc"),
      (168,"_262 = &_68; _261 = Vec::<GlobalId>::len(move _262) -> return",""),
      (169,"",""),
      (170,"_263 = core::slice::<impl [SharedObject<'_>]>::is_empty(copy _3) -> return","let r263 := empty"),
      (171,"",""),
      (201,"_315 = &_6; _314 = BindingPolicy::<'_>::may_preempt_any(move _315, copy _2) -> return",
        "(mayAny r6.shared).bind fun r314 =>"),
      (202,"",""),
      (203,"",""),
      (219,"_316 = <GlobalSet as std::default::Default>::default() -> return",
        "let r316 := Preemption.defaultSet"),
      (316,"_424 = const true",""),
      (220,"",""),
      (221,"_339 = core::slice::<impl [SharedObject<'_>]>::is_empty(copy _3) -> return","let r339 := empty"),
      (222,"",""),
      (223,"",""),
      (228,"",""),
      (231,"_338 = const false","let r338 := false"),
      (232,"_346 = copy _338","let r346 := r338"),
      (238,"_345 = const 0_u8","let r345 := (0 : UInt8)"),
      (244,"_355 = core::slice::<impl [&ObjectFile<'_>]>::iter(copy _2) -> return","let r355 := r2"),
      (245,"_354 = &mut _355; _353 = <std::slice::Iter<'_, &ObjectFile<'_>> as Iterator>::find::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:521:37: 521:43}>(move _354, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:521:37: 521:43}) -> return",
        "let r353 := r355.find? nonzero"),
      (246,"_352 = Option::<&&ObjectFile<'_>>::map::<u16, {closure@crates/bald-layout-dyn-scan/src/lib.rs:521:69: 521:75}>(move _353, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:521:69: 521:75}) -> return",
        "let found := r353.map machine"),
      (247,"_357 = discriminant(_352)","let r357 := found.isSome"),
      (249,"","let r352 := found.getD 0"),
      (250,"_356 = const true","let r356 := true"),
      (251,"_359 = &_316; _360 = copy _345; _362 = copy _338; _361 = imports_ignored_strong(copy _18, copy _23, move _362) -> return",
        "let r359 := r316; let r360 := r345; let r362 := r338; let r361 := ignored r18 r23 r362"),
      (252,"",""),
      (253,"",""),
      (254,"_366 = &_11; _367 = const scan_prepare::promoted[1]; _365 = <Option<bool> as PartialEq>::ne(move _366, move _367) -> return",
        "let r365 := r11 != some true"),
      (255,"",""),
      (256,"_364 = copy _356","let r364 := r356"),
      (257,"_364 = const false","let r364 := false"),
      (258,"",""),
      (259,"",""),
      (260,"",""),
      (261,"_369 = &_352; _370 = const scan_prepare::promoted[0]; _368 = <Option<u16> as PartialEq>::eq(move _369, move _370) -> return",
        "let r368 := found == some 62"),
      (360,"",""),
      (263,"_363 = (move _364, move _368); _358 = build_global_flags(copy _1, copy _2, copy _4, copy _359, move _360, move _361, move _363) -> return",
        "let r363 := (r364,r368); let r358 := build ⟨r359,r360,r361,r363⟩"),
      (264,"_423 = const true",""),
      (277,"_390 = &mut _358; _389 = <Vec<u8> as DerefMut>::deref_mut(copy _390) -> return","let r389 := r358"),
      (278,"_391 = (copy _2, copy _3); _393 = copy _338","let r393 := r338"),
      (281,"_392 = const false","let r392 := false"),
      (282,"_388 = bald_layout_gnu_got_exports::waived::mark(copy _4, copy _389, move _391, move _392, copy _9, copy _19) -> return",
        "(mark r389 r392).bind fun marked =>"),
      (283,"_398 = &_358; _397 = <Vec<u8> as Deref>::deref(move _398) -> return","let r397 := marked"),
      (284,"_396 = core::slice::<impl [u8]>::iter(copy _397) -> return","let r396 := r397"),
      (285,"_395 = &mut _396; _400 = &_23; _401 = &_14; _399 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:553:46: 553:50} { lld_exports: move _400, pie: move _401 }; _394 = <std::slice::Iter<'_, u8> as Iterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:553:46: 553:50}>(move _395, move _399) -> return",
        "let r394 := r396.any (interposes r23 r14)"),
      (286,"",""),
      (288,"_402 = copy _18","let r402 := r18"),
      (289,"_407 = &_358; _406 = <Vec<u8> as Deref>::deref(move _407) -> return","let r406 := marked"),
      (290,"_405 = core::slice::<impl [u8]>::chunks(copy _406, const 256_usize) -> return",
        "let r405 := chunks r406"),
      (291,"_404 = &mut _405; _409 = &_402; _408 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:559:47: 559:54} { pic: move _409 }; _403 = <std::slice::Chunks<'_, u8> as Iterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:559:47: 559:54}>(move _404, move _408) -> return",
        "let r403 := r405.any (chunk r402)"),
      (292,"_434 = const false; _411 = move _68; _433 = const false; _412 = move _69; _432 = const false; _413 = move _70; _431 = const false; _414 = move _71; _424 = const false; _415 = move _316; _423 = const false; _416 = move _358; _435 = const false; _418 = move _56; _417 = bald_par::Mutex::<Vec<InputSymbolId>>::into_inner(move _418) -> return",
        "let r415 := r316; let r416 := marked"),
      (293,"_410 = ScanPrepare { exports: move _411, dso_name_globals: move _412, library_exports: copy _261, export_node: move _413, explicit_ver: move _414, preemptible: move _415, gflags: move _416, has_interposable: copy _394, has_absolute: copy _403, has_ifuncs: copy _52, ifunc_exports: move _417 }; _0 = Result::<ScanPrepare, anyhow::Error>::Ok(move _410); _423 = const false; _424 = const false; _422 = const false; _431 = const false; _432 = const false; _433 = const false; _434 = const false; _435 = const false; drop(_24) -> return",
        "let r0 := Prepared.mk r415 r416 r394 r403 r52"),
      (303,"","")] },
  { file := "elf-types", name := "fn <impl at crates/bald-elf-types/src/lib.rs:86:1: 86:10>::is_riscv("
    header := "isRiscv (r1 : Nat) : Bool"
    numeric := [2]
    total := true
    dict := [
      (0,"_2 = discriminant(_1)","let r2 := r1"),
      (1,"_0 = const false","let r0 := false"),
      (2,"_0 = const true","let r0 := true"),
      (3,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_pre::{closure#4}("
    header := "reportFilter (noinhibit : Bool) : Bool"
    total := true
    dict := [
      (0,"_3 = no_retag copy (_1.0: &bool); _0 = copy (*_3)","let r0 := noinhibit")] },
  { file := "layout-dyn-scan", name := "fn scan_pre("
    header := "scanPreWithWarnings (build : Call → List UInt8) (files : List File) (empty : Bool) (a : Args) (pie emit relax noOverflow : Bool) (r8 : Option Prepared) (diagnostics noinhibit : Bool) : Option ((Common × X86) × Bool × Bool)"
    stop := [(79,"some r137")]
    audit := [(24, 57)]
    cuts := [(24, 47)]
    dict := [
      (0,"_311 = const false; _310 = const false; _309 = const false; _308 = const false; _316 = const false; _307 = const false; _306 = const false; _315 = const false; _314 = const false; _313 = const false; _312 = const false; _9 = copy ((_7.15: ScanPrepareOptions<'_>).0: bald_layout_dyn_common::binding::BindingPolicy<'_>); _14 = copy (_7.5: bool)",
        "let r9 := a; let r14 := pie"),
      (1,"_13 = const true","let r13 := true"),
      (2,"_13 = copy (_9.0: bool)","let r13 := r9.shared"),
      (3,"_15 = copy (_9.7: bool); _12 = (move _13, move _15); _10 = copy (_12.0: bool); _11 = copy (_12.1: bool); _28 = discriminant(_8)",
        "let r15 := r9.lld; let r12 := (r13,r15); let r10 := r12.1; let r11 := r12.2; let r28 := r8.isSome"),
      (5,"_32 = copy (_7.15: ScanPrepareOptions<'_>); _31 = scan_prepare(copy _1, copy _2, copy _3, copy _4, move _32) -> return",
        "let r32 := a; let r31 := scanPrepare build files empty r32"),
      (7,"_30 = <Result<ScanPrepare, anyhow::Error> as Try>::branch(move _31) -> return","let r30 := r31"),
      (8,"_33 = discriminant(_30)","let r33 := r30.isNone"),
      (9,"_35 = move ((_30 as Continue).0: ScanPrepare); _27 = move _35","r30.bind fun r27 =>"),
      (11,"_311 = const true; _16 = move (_27.0: std::vec::Vec<bald_input_types::GlobalId>); _310 = const true; _17 = move (_27.1: std::vec::Vec<std::option::Option<bald_input_types::GlobalId>>); _18 = copy (_27.2: usize); _309 = const true; _19 = move (_27.3: bald_version_script::ExportNodes); _308 = const true; _20 = move (_27.4: std::collections::HashMap<bald_input_types::GlobalId, (std::vec::Vec<u8>, bool), rustc_hash::FxBuildHasher>); _316 = const true; _21 = move (_27.5: bald_layout_types::GlobalSet); _307 = const true; _22 = move (_27.6: std::vec::Vec<u8>); _23 = copy (_27.7: bool); _24 = copy (_27.8: bool); _25 = copy (_27.9: bool); _306 = const true; _26 = move (_27.10: std::vec::Vec<bald_input_types::InputSymbolId>); _37 = copy (_7.4: bald_elf_types::Arch); _36 = Arch::is_ppc64(move _37) -> return",
        "let r21 := r27.preemptible; let r22 := r27.gflags; let r23 := r27.interposable; let r24 := r27.absolute; let r25 := r27.ifuncs; let r36 := isPpc64 0"),
      (12,"",""),
      (18,"_44 = &(_7.4: bald_elf_types::Arch); _45 = const scan_pre::promoted[6]; _43 = <Arch as PartialEq>::eq(move _44, move _45) -> return",
        "let r43 := (0 : Nat) == 19"),
      (19,"",""),
      (47,"_78 = copy ((_7.15: ScanPrepareOptions<'_>).1: bool); _79 = copy ((_7.15: ScanPrepareOptions<'_>).2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _80 = copy (_7.4: bald_elf_types::Arch); _81 = copy ((_7.15: ScanPrepareOptions<'_>).7: bool); _86 = copy (_7.4: bald_elf_types::Arch); _85 = Arch::is_riscv(move _86) -> return",
        "let r79 := diagnostics; let r85 := isRiscv 0"),
      (48,"",""),
      (49,"_88 = &(_7.4: bald_elf_types::Arch); _89 = const scan_pre::promoted[4]; _87 = <Arch as PartialEq>::eq(move _88, move _89) -> return",
        "let r87 := (0 : Nat) == 19"),
      (50,"",""),
      (54,"_84 = const false",""),
      (56,"_83 = core::bool::<impl bool>::then_some::<&[SharedObject<'_>]>(move _84, copy _3) -> return",""),
      (57,"_94 = copy (_7.0: bool)","let r94 := emit"),
      (58,"",""),
      (59,"_95 = copy (_7.5: bool)","let r95 := pie"),
      (60,"_96 = copy (_9.0: bool); _93 = Not(move _96)","let r96 := r9.shared; let r93 := !r96"),
      (61,"_93 = const false","let r93 := false"),
      (62,"_98 = &((_7.15: ScanPrepareOptions<'_>).9: std::option::Option<&bald_script_sections::Sections>); _97 = Option::<&Sections>::is_some(move _98) -> return",""),
      (63,"_100 = &_49; _99 = Option::<&EhInputs<'_>>::Some(copy _100); _102 = copy ((_7.15: ScanPrepareOptions<'_>).2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _104 = &(_7.2: bool); _103 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:640:64: 640:67} { opts__noinhibit_exec: move _104 }; _101 = Option::<&Diagnostics>::filter::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:640:64: 640:67}>(move _102, move _103) -> return",
        "let r102 := diagnostics; let r104 := noinhibit; let r101 := r102 && reportFilter r104"),
      (64,"_106 = &_22; _105 = <Vec<u8> as Deref>::deref(copy _106) -> return","let r105 := r22"),
      (65,"_108 = &_69; _107 = Option::<GlobalSet>::as_ref(move _108) -> return",""),
      (66,"_109 = &_21; _110 = copy (_9.0: bool); _111 = copy (_7.11: bool); _112 = copy (_7.9: bool); _113 = copy (_7.10: bool); _92 = ScanCommonInputs::<'_> { gnu_hidden_calls: move _93, defer_global_got: const true, eh: move _99, report_errors: move _101, all_errors: const false, resolution: copy _4, section_flags: copy _6, global_flags: copy _105, gnu_got_exports: move _107, preemptible: copy _109, shared: move _110, pic: copy _10, has_ifuncs: copy _25, has_interposable: copy _23, lld: copy _11, scripted: move _97, no_copy_reloc: move _111, notext_words: move _112, notext_protected: move _113 }; _82 = ScanInputs::<'_> { files: copy _2, ifunc_dsos: move _83, common: move _92 }; _116 = &_50; _115 = Option::<HashSet<GlobalId, FxBuildHasher>>::as_ref(move _116) -> return",
        "let r109 := r21; let r110 := r9.shared; let r92 := Common.mk r93 true false r105 r109 r110 r10 r25 r23 r11; let r82 := (r92,r101)"),
      (67,"_118 = &((_7.15: ScanPrepareOptions<'_>).5: std::option::Option<bool>); _119 = const scan_pre::promoted[3]; _117 = <Option<bool> as PartialEq>::eq(move _118, move _119) -> return",
        "let r117 := a.dynamicWeak == some true"),
      (68,"_120 = copy (_7.8: bool); _121 = copy (_7.12: bool); _122 = copy (_7.13: std::option::Option<&std::collections::HashSet<bald_got_key::GotTarget, rustc_hash::FxBuildHasher>>); _123 = Option::<&HashSet<GotTarget, FxBuildHasher>>::None; _125 = copy (_7.12: bool)",
        "let r120 := noOverflow; let r125 := relax"),
      (69,"",""),
      (70,"_124 = const true","let r124 := true"),
      (72,"_114 = X86ScanOptions::<'_> { symbolic_ifuncs: move _115, files: copy _2, has_interposable: copy _23, publish_weak: move _117, has_absolute: copy _24, pie: copy _10, no_reloc_overflow: move _120, relax: move _121, keep_slots: move _124, far_got: move _122, initial_exec: move _123 }; _127 = copy (_7.7: bald_args_elf::ArmOptions); _74 = ScanContext::<'_> { tls_ie: move _75, memtag: move _78, diagnostics: move _79, arch: move _80, inputs: move _82, x86: move _114, arm: move _127, lld: copy _11, no_dynamic_linker: move _81 }; _129 = copy ((_7.15: ScanPrepareOptions<'_>).9: std::option::Option<&bald_script_sections::Sections>); _128 = Option::<&Sections>::filter::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:672:45: 672:53}>(move _129, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:672:45: 672:53}) -> return",
        "let r114 := X86.mk r23 r117 r24 r10 r120 r124; let r74 := ((r82.1,r114),r82.2,r79)"),
      (73,"_130 = <Warnings as std::default::Default>::default() -> return",""),
      (74,"_315 = const true; _134 = Par::iter::<'_, [&ObjectFile<'_>]>(copy _1, copy _2) -> return",""),
      (75,"_133 = <rayon::slice::Iter<'_, &ObjectFile<'_>> as rayon::iter::IndexedParallelIterator>::enumerate(move _134) -> return",""),
      (76,"_136 = &_130; _137 = &_74; _138 = &_128; _139 = &_22; _140 = &_26; _141 = &(_7.4: bald_elf_types::Arch); _142 = &(_7.6: bool); _135 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:676:45: 676:67} { warnings: move _136, scan_context: move _137, placements: copy _5, noload: move _138, files: copy _2, resolution: copy _4, gflags: move _139, ifunc_exports: move _140, opts__arch: move _141, opts__pack_relative_relocs: move _142 }; _132 = <rayon::iter::Enumerate<rayon::slice::Iter<'_, &ObjectFile<'_>>> as ParIteratorExt>::map_par::<Result<ScanResult, anyhow::Error>, {closure@crates/bald-layout-dyn-scan/src/lib.rs:676:45: 676:67}>(move _133, move _135) -> return",
        "let r137 := r74"),
      (77,"_131 = par_collect_ok::<ScanResult, rayon::iter::Map<rayon::iter::Enumerate<rayon::slice::Iter<'_, &ObjectFile<'_>>>, {closure@<rayon::iter::Enumerate<rayon::slice::Iter<'_, &ObjectFile<'_>>> as ParIteratorExt>::map_par<Result<ScanResult, anyhow::Error>, {closure@crates/bald-layout-dyn-scan/src/lib.rs:676:45: 676:67}>::{closure#0}}>>(copy _1, move _132) -> return",""),
      (78,"_314 = const true; _315 = const false; _144 = move _130; _145 = copy (_74.2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _143 = Warnings::report(move _144, move _145) -> return","")] },
  { file := "reloc-scan-x86-64", name := "fn scan_file_in("
    header := "scanFileIn (r2 : Common) (r3 : X86) (elf32 : Bool) : Option (Bool × List Bool × Bool)"
    stop := [(17,"some (r24,r25,r32)")]
    dict := [
      (0,"_86 = const false; _85 = const false; _89 = const false; _88 = const false; _87 = const false; _7 = FileCx::<'_>::new(copy _2, copy _4, copy _5) -> return",""),
      (1,"_9 = copy (_3.4: bool)","let r9 := r3.absolute"),
      (2,"_8 = const true","let r8 := true"),
      (3,"_10 = copy (_3.5: bool)","let r10 := r3.pie"),
      (5,"_8 = const false","let r8 := false"),
      (9,"_19 = copy (_3.2: bool)","let r19 := r3.interposable"),
      (10,"_20 = copy ((*_2).12: bool)","let r20 := r2.ifuncs"),
      (11,"_18 = const true","let r18 := true"),
      (12,"_21 = copy _8","let r21 := r8"),
      (13,"_18 = copy (_3.5: bool)","let r18 := r3.pie"),
      (14,"_18 = const false","let r18 := false"),
      (15,"_24 = copy ((*_5).4: bool); _26 = copy (_3.5: bool); _27 = copy ((*_2).10: bool); _28 = copy _18; _29 = copy (_3.6: bool); _30 = copy _8; _25 = [move _26, move _27, move _28, move _29, move _30]; _23 = link_classes(move _24, move _25) -> return",
        "let r24 := elf32; let r26 := r3.pie; let r27 := r2.shared; let r28 := r18; let r29 := r3.noOverflow; let r30 := r8; let r25 := [r26,r27,r28,r29,r30]"),
      (16,"_22 = X86::<'_> { placements: copy _6, options: copy _3, classes: move _23 }; _32 = &(_3.2: bool); _31 = {closure@crates/bald-reloc-scan-x86-64/src/lib.rs:523:23: 523:25} { options__has_interposable: move _32 }; _86 = const true; _33 = split_sections(copy _5, copy _6) -> return",
        "let r32 := r3.interposable")] },
  { file := "reloc-scan-x86-64", name := "fn scan_file_in::{closure#1}("
    header := "filterImports (captured : Bool) : Bool"
    total := true
    dict := [
      (0,"_2 = Demands::new() -> return","let r2 := false"),
      (1,"_6 = no_retag copy ((*_1).0: &bool); _3 = copy (*_6)","let r3 := captured"),
      (2,"_5 = &mut _2; _4 = Demands::filter_imports(move _5) -> return",
        "let filtered := true; let r2 := filtered"),
      (3,"_0 = move _2","let r0 := r2"),
      (6,"","")] },
  { file := "reloc-scan-x86-64", name := "fn scan_file_x86_64("
    header := "scanFileX86 (r2 : Common) (r3 : X86) (elf32 : Bool) : Option (Bool × List Bool × Bool)"
    total := true
    dict := [
      (0,"_0 = scan_file_in(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6) -> return",
        "let r0 := scanFileIn r2 r3 elf32"),
      (1,"","")] },
  { file := "reloc-scan-dispatch", name := "fn scan_file("
    numeric := [7]
    header := "dispatch (r2 : Common × X86) (elf32 : Bool) : Option (Bool × List Bool × Bool)"
    stop := [(18,"r0")]
    dict := [
      (0,"_6 = copy (((*_2).5: bald_reloc_scan::X86ScanOptions<'_>).5: bool); _7 = discriminant(((*_2).3: bald_elf_types::Arch))",
        "let r7 := (0 : Nat)"),
      (17,"_8 = &(((*_2).4: bald_reloc_scan::ScanInputs<'_>).2: bald_reloc_scan::ScanCommonInputs<'_>); _9 = copy ((*_2).5: bald_reloc_scan::X86ScanOptions<'_>); _0 = scan_file_x86_64(copy _1, copy _8, move _9, copy _3, copy _4, copy _5) -> return",
        "let r8 := r2.1; let r9 := r2.2; let r0 := scanFileX86 r8 r9 elf32")] },

  -- In addition to the dispatch, observe the held path and report_errors presence.
  -- messagesEmpty observes the retained vector after unwrap_or_default.
  { file := "layout-dyn-scan", name := "fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan_held("
    header := "scanHeld {α : Type} (scan : ScanCall α) (r3 : Common × X86) (elf32 report diagnostics messagesEmpty r7 : Bool) : α"
    total := true
    dict := [
      (0,"_30 = const false; _29 = const false; _28 = const false; _9 = copy ((*_3).2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _30 = const true; _8 = Option::<&Diagnostics>::map::<Diagnostics, for<'a> fn(&'a Diagnostics) -> Diagnostics {Diagnostics::held}>(move _9, Diagnostics::held) -> return",
        "let r9 := diagnostics; let r8 := r9"),
      (1,"_10 = copy (*_3); _12 = &_8; _11 = Option::<Diagnostics>::as_ref(move _12) -> return",
        "let r10 := (r3,diagnostics,report); let r11 := r8"),
      (2,"(_10.2: std::option::Option<&bald_args_diagnostics::Diagnostics>) = move _11",
        "let r10 := (r10.1,r11,r10.2.2)"),
      (3,"_14 = copy (((_10.4: bald_reloc_scan::ScanInputs<'_>).2: bald_reloc_scan::ScanCommonInputs<'_>).3: std::option::Option<&bald_args_diagnostics::Diagnostics>); _16 = &_8; _15 = Option::<Diagnostics>::as_ref(move _16) -> return",
        "let r14 := r10.2.2; let r15 := r8"),
      (4,"_13 = Option::<&Diagnostics>::and::<&Diagnostics>(move _14, move _15) -> return",
        "let r13 := r14 && r15"),
      (5,"(((_10.4: bald_reloc_scan::ScanInputs<'_>).2: bald_reloc_scan::ScanCommonInputs<'_>).3: std::option::Option<&bald_args_diagnostics::Diagnostics>) = move _13",
        "let r10 := (r10.1,r10.2.1,r13)"),
      (6,"_18 = &_10; _19 = FileId::from_usize_unchecked(copy _4) -> return","let r18 := r10"),
      (7,"_17 = scan_file(copy _2, copy _18, move _19, copy _5, copy _6) -> return",
        "let r17 := scan r18.1 elf32 true r18.2.2 r18.2.1"),
      (8,"_29 = const true; _30 = const false; _22 = move _8; _21 = Option::<Diagnostics>::map::<Vec<RetainedDiagnostic>, {closure@crates/bald-layout-dyn-scan/src/refused.rs:52:33: 52:39}>(move _22, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/refused.rs:52:33: 52:39}) -> return",""),
      (9,"_20 = Option::<Vec<RetainedDiagnostic>>::unwrap_or_default(move _21) -> return",
        "let r20 := messagesEmpty"),
      (10,"_28 = const true; _24 = &_20; _23 = Vec::<RetainedDiagnostic>::is_empty(move _24) -> return",
        "let r28 := true; let r23 := r20"),
      (11,"",""),
      (12,"_26 = &((*_1).0: bald_par::Mutex<std::vec::Vec<(usize, std::vec::Vec<bald_args_diagnostics::RetainedDiagnostic>)>>); _28 = const false; _27 = {closure@crates/bald-layout-dyn-scan/src/refused.rs:54:25: 54:35} { file: copy _4, messages: move _20 }; _25 = bald_par::Mutex::<Vec<(usize, Vec<RetainedDiagnostic>)>>::with::<(), {closure@crates/bald-layout-dyn-scan/src/refused.rs:54:25: 54:35}>(move _26, move _27) -> return",
        "let r28 := false"),
      (13,"_29 = const false; _0 = move _17","let r0 := r17"),
      (14,"_28 = const false; _29 = const false; _30 = const false",""),
      (16,"drop(_20) -> return",""),
      (23,"","")] },
  { file := "layout-dyn-scan", name := "fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan("
    header := "warningScan {α : Type} (scan : ScanCall α) (r3 : Common × X86) (elf32 report diagnostics messagesEmpty : Bool) : α"
    total := true
    dict := [
      (0,"_8 = &((((*_3).4: bald_reloc_scan::ScanInputs<'_>).2: bald_reloc_scan::ScanCommonInputs<'_>).3: std::option::Option<&bald_args_diagnostics::Diagnostics>); _7 = Option::<&Diagnostics>::is_some(move _8) -> return",
        "let r7 := report"),
      (1,"",""),
      (2,"_10 = &((*_3).3: bald_elf_types::Arch); _11 = const refused::Warnings::scan::promoted[0]; _9 = <Arch as PartialEq>::eq(move _10, move _11) -> return",
        "let r9 := (0 : Nat) == 3"),
      (3,"",""),
      (4,"_13 = copy ((*_3).3: bald_elf_types::Arch); _12 = Arch::is_riscv(move _13) -> return",
        "let r13 := (0 : Nat); let r12 := isRiscv r13"),
      (5,"",""),
      (6,"_0 = Warnings::scan_held(copy _1, copy _2, copy _3, copy _4, copy _5, copy _6, const true) -> return",
        "let r0 := scanHeld scan r3 elf32 report diagnostics messagesEmpty true"),
      (7,"_14 = FileId::from_usize_unchecked(copy _4) -> return",""),
      (8,"_0 = scan_file(copy _2, copy _3, move _14, copy _5, copy _6) -> return",
        "let r0 := scan r3 elf32 false report diagnostics"),
      (9,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_pre::{closure#6}("
    header := "perFileWithWarnings {α : Type} (scan : ScanCall α) (capture : Common × X86) (elf32 report diagnostics messagesEmpty : Bool) : α"
    total := true
    stop := [(2,"r8")]
    dict := [
      (0,"_4 = copy (_3.0: usize); _5 = copy (_3.1: &&bald_input_types::ObjectFile<'_>); _38 = no_retag copy ((*_1).0: &refused::Warnings); _39 = no_retag copy ((*_1).1: &bald_reloc_scan::ScanContext<'_>); _40 = no_retag copy (*_5); _41 = no_retag copy ((*_1).2: &[bald_layout_placement::ScanTargets<'_>]); _10 = &raw const (fake) (*_41); _11 = PtrMetadata(move _10); _12 = Lt(copy _4, copy _11); assert(move _12, \"index out of bounds: the length is {} but the index is {}\", move _11, copy _4) -> success",
        "let r39 := capture"),
      (1,"_42 = no_retag copy ((*_1).2: &[bald_layout_placement::ScanTargets<'_>]); _9 = copy (*_42)[_4]; _8 = Warnings::scan(copy _38, copy _2, copy _39, copy _4, copy _40, move _9) -> return",
        "let r8 := warningScan scan r39 elf32 report diagnostics messagesEmpty")] },
  -- Observe which call supplies found (r291). None skips the walk.
  -- The cut initializes seen and marks prior exports.
  -- The longer signature prefix keeps mutations of this second slice
  -- independent of mutations of the ordinary caller above.
  { file := "layout-dyn-scan", name := "fn scan_prepare(_1:"
    start := 168
    header := "exportLookup (r18 empty cacheEmpty : Bool) : Option ExportSource"
    total := true
    stop := [(201,"none"), (189,"some r291")]
    cuts := [(172, 179)]
    dict := [
      (168,"_262 = &_68; _261 = Vec::<GlobalId>::len(move _262) -> return",""),
      (169,"",""),
      (170,"_263 = core::slice::<impl [SharedObject<'_>]>::is_empty(copy _3) -> return","let r263 := empty"),
      (171,"",""),
      (179,"_279 = &mut _264; _280 = &_66; _281 = &_23; _282 = &_60; _283 = &_24; _284 = &_18; _285 = &_45; _286 = &_20; _287 = &_9; _288 = &mut _70; _289 = &mut _71; _290 = &mut _68; _278 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:420:28: 420:44} { files: copy _2, resolution: copy _4, seen: move _279, discarded: move _280, lld_exports: move _281, exclude_libs: copy _21, has_excluded_lto: move _282, excluded_lto_symbols: copy _22, script_defined: move _283, shared: move _284, gnu_weak_executable_tls: move _285, version_script: move _286, export_dynamic: move _287, export_node: move _288, explicit_ver: move _289, exports: move _290 }; _293 = &((*_4).22: std::vec::Vec<std::option::Option<bald_input_types::GlobalId>>); _292 = Vec::<Option<GlobalId>>::is_empty(move _293) -> return",
        "let r292 := cacheEmpty"),
      (182,"",""),
      (183,"_297 = &((*_16).0: std::vec::Vec<bald_dynamic::SharedObject<'_>>); _296 = <Vec<SharedObject<'_>> as Deref>::deref(copy _297) -> return",""),
      (184,"_294 = &((*_4).22: std::vec::Vec<std::option::Option<bald_input_types::GlobalId>>); _291 = <Vec<Option<GlobalId>> as Clone>::clone(move _294) -> return",
        "let r291 := ExportSource.cache"),
      (185,"_426 = const true",""),
      (186,"_295 = (copy _3, copy _296); _298 = Resolution::<'_>::batch_lookup(copy _4) -> return",""),
      (187,"_291 = map_export_names::<'_, GlobalId, {closure@bald_resolve_names::NameIndex<'_>::batch_lookup<'_, GlobalId, {closure@Resolution<'_>::batch_lookup::{closure#0}}, for<'a> fn(&'a [u8]) -> u64 {name_hash}, fn(u64) -> usize {shard_of_hash}, {closure@Resolution<'_>::batch_lookup::{closure#1}}, fn(u32) -> GlobalId {GlobalId::from_u32}>::{closure#1}}>(copy _1, move _295, move _298) -> return",
        "let r291 := ExportSource.batch"),
      (188,"_426 = const true","")] },
  ]

private def constants (dir : System.FilePath) : IO String := do
  let src ← IO.FS.readFile (dir / "reloc-scan.mir")
  let elf ← IO.FS.readFile (dir / "elf-types.mir")
  unless (elf.splitOn "\n").contains "const EM_X86_64: u16 = const 62_u16;" do
    throw (IO.userError "EM_X86_64 changed")
  let mut defs := ""
  for (name,n) in [("GF_INTERPOSABLE",0),("GF_RELAXABLE",1),("GF_BASE_REL",2),
      ("GF_DYNAMIC",3),("GF_UNDEFINED_WEAK",5)] do
    let rows ← body src s!"const {name}: u8 ="
    unless rows == [[s!"_1 = const {n}_i32 as u32 (IntToInt)", "_2 = Lt(move _1, const 8_u32)",
        "assert(move _2, \"attempt to shift left by `{}`, which would overflow\", const " ++
          toString n ++ "_i32) -> [success: bb1, unwind continue]"],
        [s!"_0 = Shl(const 1_u8, const {n}_i32)", "return"]] do
      throw (IO.userError s!"unexpected {name}")
    defs := defs ++ s!"def {name} : UInt8 := (1 : UInt8) <<< ({n} : UInt8)\n"
  let dyn ← IO.FS.readFile (dir / "layout-dyn-scan.mir")
  for (sig,value) in [("scan_prepare::promoted[1]", "Option::<bool>::Some(const true)"),
      ("scan_pre::promoted[3]", "Option::<bool>::Some(const true)"),
      ("scan_prepare::promoted[0]", "Option::<u16>::Some(const bald_elf_types::EM_X86_64)"),
      ("refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan::promoted[0]", "X86"),
      ("scan_pre::promoted[4]", "Ppc32"),
      ("scan_pre::promoted[6]", "Ppc32")] do
    unless (← body dyn ("const " ++ sig ++ ":")) == [["_1 = " ++ value,"_0 = &_1","return"]] do
      throw (IO.userError s!"unexpected {sig}")
  return defs

/-- Perturb operands in the fresh MIR, before dictionary lookup. A
register typo in the control itself must not count as a rejection. -/
private def edits : List (String × Nat × String × String) := [
  ("fn scan_prepare(",170,"copy _3","copy _2"),
  ("fn scan_prepare(",238,"0_u8","1_u8"),
  ("fn scan_prepare(",263,"move _364, move _368","move _368, move _364"),
  ("fn scan_prepare(",263,"copy _4, copy _359","copy _2, copy _359"),
  ("fn scan_prepare(",282,"move _392","const true"),
  ("fn scan_prepare::{closure#23}(",0,"GF_INTERPOSABLE","GF_UNDEFINED_WEAK"),
  ("fn scan_prepare(",293,"gflags: move _416","gflags: move _411"),
  ("fn scan_pre(",47,"_79 = copy","_79 = move"),
  ("fn scan_pre(",63,"&(_7.2: bool)","&(_7.0: bool)"),
  ("fn scan_pre::{closure#4}(",0,"copy (*_3)","const false"),
  ("fn scan_pre(",64,"&_22","&_16"),
  ("fn scan_pre(",66,"has_interposable: copy _23","has_interposable: copy _24"),
  ("fn scan_pre(",72,"has_interposable: copy _23","has_interposable: copy _25"),
  ("fn scan_pre(",76,"_137 = &_74","_137 = &_128"),
  ("fn scan_pre(",77,"par_collect_ok","par_collect"),
  ("fn scan_pre(",78,"Warnings::report","Warnings::drop"),
  ("fn scan_pre::{closure#6}(",1,"Warnings::scan","scan_file"),
  ("fn scan_pre::{closure#6}(",1,"copy _39","copy _38"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan(",0,"Option::<&Diagnostics>::is_some","Option::<&Diagnostics>::is_none"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan(",6,"const true","const false"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan(",8,"copy _3","copy _1"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan_held(",1,"copy (*_3)","copy (*_1)"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan_held(",4,"::and","::or"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan_held(",7,"copy _18","copy _3"),
  ("fn refused::<impl at crates/bald-layout-dyn-scan/src/refused.rs:17:1: 17:14>::scan_held(",13,"move _17","move _20"),
  ("fn scan_prepare(_1:",170,"copy _3","copy _2"),
  ("fn scan_prepare(_1:",179,"(*_4).22","(*_4).4"),
  ("fn scan_prepare(_1:",183,"(*_16).0","(*_4).0"),
  ("fn scan_prepare(_1:",184,"(*_4).22","(*_4).4"),
  ("fn scan_prepare(_1:",186,"batch_lookup","lookup_idx"),
  ("fn scan_prepare(_1:",186,"copy _4","copy _2"),
  ("fn scan_prepare(_1:",186,"copy _3, copy _296","copy _296, copy _3"),
  ("fn scan_prepare(_1:",187,"map_export_names","export_candidate_names"),
  ("fn scan_prepare(_1:",187,"move _295, move _298","move _298, move _295"),
  ("fn scan_prepare(_1:",187,"copy _1","copy _2"),
  ("fn scan_file_in(",15,"move _28","move _30"),
  ("fn scan_file_in::{closure#1}(",2,"filter_imports","finish")]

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
  let mut defs := "import DriverScanPrepareExtractTypes\nnamespace LinkReference.Equivalence.DriverScanPrepareExtract\n"
  defs := defs ++ (← constants dir)
  let mut count := 0
  for p in catalog do
    let rows ← body (← IO.FS.readFile (dir / (p.file ++ ".mir"))) p.name
    for (a,b) in p.cuts ++ p.audit do frame p rows a b
    let term ← compile p rows 128 p.start
    for (name,pc,before,after) in edits do
      if name == p.name then
        reject p rows pc before after
        count := count + 1
    defs := defs ++ s!"\ndef {p.header} :=\n  " ++ term.replace "\n" "\n  " ++ "\n"
  unless count == edits.length do throw (IO.userError "missing mutation")
  IO.println s!"{catalog.length} MIR slices, rejected {count} operand mutations"
  IO.FS.writeFile (dir / "DriverScanPrepareExtractMir.lean") defs

end ScanExtract

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected MIR directory")
  ScanExtract.generate dir
