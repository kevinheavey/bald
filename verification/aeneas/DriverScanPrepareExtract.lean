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
  stop : List (Nat × String) := []
  cuts : List (Nat × Nat) := []
  numeric : List Nat := []
  total : Bool := false
  result : String := "r0"

def body (src name : String) : IO (List (List String)) := do
  let src := if name.endsWith "is_ppc64(" then src.replace ("// MIR FOR CTFE\n" ++ name) ("// MIR FOR CTFE\nctfe " ++ name) else src
  let [sig] := (src.splitOn "\n").filter (·.startsWith name)
    | throw (IO.userError s!"missing or ambiguous {name}")
  let some rows := extract src (sig.dropEnd 2).toString
    | throw (IO.userError s!"cannot decode {sig}")
  return rows

def block (row : List String) : Option (String × Edge) := do
  let last::rev := row.reverse | none
  -- DynRust.switch? expects a register. Retain the Some payload separately
  -- from the discriminant in the one switch on a projected place.
  let term := last.replace "switchInt(copy ((_357 as Some).0: u16))" "switchInt(copy _357)"
  let (call,edge) ← exit? term
  return (String.intercalate "; " (rev.reverse ++ call.toList),edge)

/-- Audit even the skipped regions. Walk *all* normal successors up to
the next entry, including loops and early returns. Check for a direct
write, move, or mutable borrow of each live register. This syntactic
guard does not prove normal completion, memory safety or aliasing. -/
private def frame (p : Slice) (rows : List (List String)) (first last : Nat) : IO Unit := do
  let live := if p.name == "fn scan_pre(" then [1,2,3,4,5,6,7,9,10,11,21,22,23,24,25]
    else [1,2,3,4,6,7,11,12,14,18,23,44,52]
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

/- x86-64 is Arch tag 0, Ppc32 tag 19. The two dispatches use this
specialization. The boolean input empty is dsos.is_empty(). The cuts
in scan_prepare skip the rejected-symbol walk, export selection setup
and the export walk, respectively. In scan_pre the cut skips EH, TLS,
GOT candidates and ifunc DSO setup between the PowerPC writes and the
common record. The per-file projection follows successful indexing.
View these as slices conditional on reaching each next region normally.
References and iterators are projected to their underlying contents.
The last closure observes only whether filter_imports is called. -/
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
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#20}("
    header := "nonzero (r2 : File) : Bool"
    total := true
    dict := [
      (0,"_4 = no_retag copy (*_2); _5 = no_retag copy (*_4); _3 = copy ((*_5).3: u16); _0 = Ne(move _3, const 0_u16)",
        "let r3 := r2.machine; let r0 := r3 != 0")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#21}("
    header := "machine (r2 : File) : Nat"
    total := true
    dict := [
      (0,"_3 = no_retag copy (*_2); _0 = copy ((*_3).3: u16)","let r0 := r2.machine")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#24}("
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
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#25}::{closure#0}("
    header := "step (pic r2 : Bool) (r3 : UInt8) : Bool"
    total := true
    dict := [
      (0,"_4 = copy (*_3); _6 = absolute_global(copy _4) -> return","let r4 := r3; let r6 := absoluteGlobal r4"),
      (1,"_5 = BitOr(copy _2, move _6); _9 = no_retag copy ((*_1).0: &bool); _8 = copy (*_9)",
        "let r5 := r2 || r6; let r8 := pic"),
      (2,"_7 = local_zero_weak(copy _4) -> return","let r7 := zeroWeak r4"),
      (3,"_7 = const false","let r7 := false"),
      (4,"_0 = BitOr(move _5, move _7)","let r0 := r5 || r7")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare::{closure#25}("
    header := "chunk (pic : Bool) (r2 : List UInt8) : Bool"
    total := true
    dict := [
      (0,"_3 = core::slice::<impl [u8]>::iter(copy _2) -> return","let r3 := r2"),
      (1,"_5 = no_retag copy ((*_1).0: &bool); _4 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:563:34: 563:45} { pic: copy _5 }; _0 = <std::slice::Iter<'_, u8> as Iterator>::fold::<bool, {closure@crates/bald-layout-dyn-scan/src/lib.rs:563:34: 563:45}>(move _3, const false, move _4) -> return",
        "let r5 := pic; let r0 := r3.foldl (step r5) false"),
      (2,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_prepare("
    numeric := [357]
    header := "scanPrepare (build : Call → List UInt8) (r2 : List File) (empty : Bool) (r5 : Args) : Option Prepared"
    cuts := [(1, 10), (24, 27), (26, 27), (29, 203)]
    dict := [
      (0,"_440 = const false; _439 = const false; _438 = const false; _437 = const false; _436 = const false; _435 = const false; _434 = const false; _433 = const false; _427 = const false; _431 = const false; _429 = const false; _430 = const false; _428 = const false; _432 = const false; _6 = copy (_5.0: bald_layout_dyn_common::binding::BindingPolicy<'_>); _7 = copy (_5.1: bool); _8 = copy (_5.2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _9 = copy (_5.3: bool); _10 = copy (_5.4: bool); _11 = copy (_5.5: std::option::Option<bool>); _12 = copy (_5.6: bool); _13 = copy (_5.7: bool); _14 = copy (_5.8: bool); _15 = copy (_5.9: std::option::Option<&bald_script_sections::Sections>); _16 = copy (_5.12: &bald_layout_dyn_common::needed::NeededLibraries<'_>); _17 = copy (_5.13: bool); _18 = copy (_6.0: bool); _19 = copy (_6.2: std::option::Option<&bald_version_script::DynamicList>); _20 = copy (_6.5: std::option::Option<&bald_version_script::VersionScript>); _21 = copy (_6.6: &[std::string::String]); _22 = copy (_6.8: &std::collections::HashSet<std::vec::Vec<u8>, rustc_hash::FxBuildHasher>); _23 = copy (_6.7: bool); _25 = Option::<&Sections>::map::<HashSet<&[u8], FxBuildHasher>, {closure@crates/bald-layout-dyn-scan/src/lib.rs:135:20: 135:24}>(copy _15, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:135:20: 135:24}) -> return",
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
      (28,"_52 = <rayon::slice::Iter<'_, &ObjectFile<'_>> as rayon::iter::ParallelIterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:144:42: 144:47}>(move _53, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:144:42: 144:47}) -> return",
        "let r52 := r53.any ifunc"),
      (203,"_320 = &_6; _319 = BindingPolicy::<'_>::may_preempt_any(move _320, copy _2) -> return",
        "(mayAny r6.shared).bind fun r319 =>"),
      (204,"",""),
      (205,"",""),
      (221,"_321 = <GlobalSet as std::default::Default>::default() -> return",
        "let r321 := Preemption.defaultSet"),
      (319,"_429 = const true",""),
      (222,"",""),
      (223,"_344 = core::slice::<impl [SharedObject<'_>]>::is_empty(copy _3) -> return","let r344 := empty"),
      (224,"",""),
      (225,"",""),
      (230,"",""),
      (233,"_343 = const false","let r343 := false"),
      (234,"_351 = copy _343","let r351 := r343"),
      (240,"_350 = const 0_u8","let r350 := (0 : UInt8)"),
      (246,"_360 = core::slice::<impl [&ObjectFile<'_>]>::iter(copy _2) -> return","let r360 := r2"),
      (247,"_359 = &mut _360; _358 = <std::slice::Iter<'_, &ObjectFile<'_>> as Iterator>::find::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:524:37: 524:43}>(move _359, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:524:37: 524:43}) -> return",
        "let r358 := r360.find? nonzero"),
      (248,"_357 = Option::<&&ObjectFile<'_>>::map::<u16, {closure@crates/bald-layout-dyn-scan/src/lib.rs:524:69: 524:75}>(move _358, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:524:69: 524:75}) -> return",
        "let found := r358.map machine"),
      (249,"_362 = discriminant(_357)","let r362 := found.isSome"),
      (251,"","let r357 := found.getD 0"),
      (252,"_361 = const true","let r361 := true"),
      (253,"_364 = &_321; _365 = copy _350; _367 = copy _343; _366 = imports_ignored_strong(copy _18, copy _23, move _367) -> return",
        "let r364 := r321; let r365 := r350; let r367 := r343; let r366 := ignored r18 r23 r367"),
      (254,"",""),
      (255,"",""),
      (256,"_371 = &_11; _372 = const scan_prepare::promoted[1]; _370 = <Option<bool> as PartialEq>::ne(move _371, move _372) -> return",
        "let r370 := r11 != some true"),
      (257,"",""),
      (258,"_369 = copy _361","let r369 := r361"),
      (259,"_369 = const false","let r369 := false"),
      (260,"",""),
      (261,"",""),
      (262,"",""),
      (263,"_374 = &_357; _375 = const scan_prepare::promoted[0]; _373 = <Option<u16> as PartialEq>::eq(move _374, move _375) -> return",
        "let r373 := found == some 62"),
      (363,"",""),
      (265,"_368 = (move _369, move _373); _363 = build_global_flags(copy _1, copy _2, copy _4, copy _364, move _365, move _366, move _368) -> return",
        "let r368 := (r369,r373); let r363 := build ⟨r364,r365,r366,r368⟩"),
      (266,"_428 = const true",""),
      (279,"_395 = &mut _363; _394 = <Vec<u8> as DerefMut>::deref_mut(copy _395) -> return","let r394 := r363"),
      (280,"_396 = (copy _2, copy _3); _398 = copy _343","let r398 := r343"),
      (283,"_397 = const false","let r397 := false"),
      (284,"_393 = bald_layout_gnu_got_exports::waived::mark(copy _4, copy _394, move _396, move _397, copy _9, copy _19) -> return",
        "(mark r394 r397).bind fun marked =>"),
      (285,"_403 = &_363; _402 = <Vec<u8> as Deref>::deref(move _403) -> return","let r402 := marked"),
      (286,"_401 = core::slice::<impl [u8]>::iter(copy _402) -> return","let r401 := r402"),
      (287,"_400 = &mut _401; _405 = &_23; _406 = &_14; _404 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:556:46: 556:50} { lld_exports: move _405, pie: move _406 }; _399 = <std::slice::Iter<'_, u8> as Iterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:556:46: 556:50}>(move _400, move _404) -> return",
        "let r399 := r401.any (interposes r23 r14)"),
      (288,"",""),
      (290,"_407 = copy _18","let r407 := r18"),
      (291,"_412 = &_363; _411 = <Vec<u8> as Deref>::deref(move _412) -> return","let r411 := marked"),
      (292,"_410 = core::slice::<impl [u8]>::chunks(copy _411, const 256_usize) -> return",
        "let r410 := chunks r411"),
      (293,"_409 = &mut _410; _414 = &_407; _413 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:562:47: 562:54} { pic: move _414 }; _408 = <std::slice::Chunks<'_, u8> as Iterator>::any::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:562:47: 562:54}>(move _409, move _413) -> return",
        "let r408 := r410.any (chunk r407)"),
      (294,"_439 = const false; _416 = move _68; _438 = const false; _417 = move _69; _437 = const false; _418 = move _70; _436 = const false; _419 = move _71; _429 = const false; _420 = move _321; _428 = const false; _421 = move _363; _440 = const false; _423 = move _56; _422 = bald_par::Mutex::<Vec<InputSymbolId>>::into_inner(move _423) -> return",
        "let r420 := r321; let r421 := marked"),
      (295,"_415 = ScanPrepare { exports: move _416, dso_name_globals: move _417, library_exports: copy _261, export_node: move _418, explicit_ver: move _419, preemptible: move _420, gflags: move _421, has_interposable: copy _399, has_absolute: copy _408, has_ifuncs: copy _52, ifunc_exports: move _422 }; _0 = Result::<ScanPrepare, anyhow::Error>::Ok(move _415); _428 = const false; _429 = const false; _427 = const false; _436 = const false; _437 = const false; _438 = const false; _439 = const false; _440 = const false; drop(_24) -> return",
        "let r0 := Prepared.mk r420 r421 r399 r408 r52"),
      (305,"","")] },
  { file := "layout-dyn-scan", name := "fn scan_pre("
    header := "scanPre (build : Call → List UInt8) (files : List File) (empty : Bool) (a : Args) (pie emit relax noOverflow : Bool) (r8 : Option Prepared) : Option (Common × X86)"
    stop := [(76,"some r138")]
    cuts := [(24, 57)]
    dict := [
      (0,"_305 = const false; _304 = const false; _303 = const false; _302 = const false; _308 = const false; _301 = const false; _300 = const false; _307 = const false; _306 = const false; _9 = copy ((_7.15: ScanPrepareOptions<'_>).0: bald_layout_dyn_common::binding::BindingPolicy<'_>); _14 = copy (_7.5: bool)",
        "let r9 := a; let r14 := pie"),
      (1,"_13 = const true","let r13 := true"),
      (2,"_13 = copy (_9.0: bool)","let r13 := r9.shared"),
      (3,"_15 = copy (_9.7: bool); _12 = (move _13, move _15); _10 = copy (_12.0: bool); _11 = copy (_12.1: bool); _28 = discriminant(_8)",
        "let r15 := r9.lld; let r12 := (r13,r15); let r10 := r12.1; let r11 := r12.2; let r28 := r8.isSome"),
      (5,"_32 = copy (_7.15: ScanPrepareOptions<'_>); _31 = scan_prepare(copy _1, copy _2, copy _3, copy _4, move _32) -> return",
        "let r32 := a; let r31 := scanPrepare build files empty r32"),
      (7,"_30 = <Result<ScanPrepare, anyhow::Error> as Try>::branch(move _31) -> return","let r30 := r31"),
      (8,"_33 = discriminant(_30)","let r33 := r30.isNone"),
      (9,"_35 = move ((_30 as Continue).0: ScanPrepare); _27 = move _35",
        "r30.bind fun r27 =>"),
      (11,"_305 = const true; _16 = move (_27.0: std::vec::Vec<bald_input_types::GlobalId>); _304 = const true; _17 = move (_27.1: std::vec::Vec<std::option::Option<bald_input_types::GlobalId>>); _18 = copy (_27.2: usize); _303 = const true; _19 = move (_27.3: bald_version_script::ExportNodes); _302 = const true; _20 = move (_27.4: std::collections::HashMap<bald_input_types::GlobalId, (std::vec::Vec<u8>, bool), rustc_hash::FxBuildHasher>); _308 = const true; _21 = move (_27.5: bald_layout_types::GlobalSet); _301 = const true; _22 = move (_27.6: std::vec::Vec<u8>); _23 = copy (_27.7: bool); _24 = copy (_27.8: bool); _25 = copy (_27.9: bool); _300 = const true; _26 = move (_27.10: std::vec::Vec<bald_input_types::InputSymbolId>); _37 = copy (_7.4: bald_elf_types::Arch); _36 = Arch::is_ppc64(move _37) -> return",
        "let r21 := r27.preemptible; let r22 := r27.gflags; let r23 := r27.interposable; let r24 := r27.absolute; let r25 := r27.ifuncs; let r36 := isPpc64 0"),
      (12,"",""),
      (18,"_44 = &(_7.4: bald_elf_types::Arch); _45 = const scan_pre::promoted[6]; _43 = <Arch as PartialEq>::eq(move _44, move _45) -> return",
        "let r43 := (0 : Nat) == 19"),
      (19,"",""),
      (57,"_94 = copy (_7.0: bool)","let r94 := emit"),
      (58,"",""),
      (59,"_95 = copy (_7.5: bool)","let r95 := pie"),
      (60,"_96 = copy (_9.0: bool); _93 = Not(move _96)","let r96 := r9.shared; let r93 := !r96"),
      (61,"_93 = const false","let r93 := false"),
      (62,"_98 = &((_7.15: ScanPrepareOptions<'_>).9: std::option::Option<&bald_script_sections::Sections>); _97 = Option::<&Sections>::is_some(move _98) -> return",""),
      (63,"_100 = &_49; _99 = Option::<&EhInputs<'_>>::Some(copy _100); _102 = copy ((_7.15: ScanPrepareOptions<'_>).2: std::option::Option<&bald_args_diagnostics::Diagnostics>); _104 = &(_7.2: bool); _103 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:643:64: 643:67} { opts__noinhibit_exec: move _104 }; _101 = Option::<&Diagnostics>::filter::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:643:64: 643:67}>(move _102, move _103) -> return",""),
      (64,"_106 = &_22; _105 = <Vec<u8> as Deref>::deref(copy _106) -> return","let r105 := r22"),
      (65,"_108 = &_69; _107 = Option::<GlobalSet>::as_ref(move _108) -> return",""),
      (66,"_109 = &_21; _110 = copy (_9.0: bool); _111 = copy (_7.11: bool); _112 = copy (_7.9: bool); _113 = copy (_7.10: bool); _92 = ScanCommonInputs::<'_> { gnu_hidden_calls: move _93, defer_global_got: const true, eh: move _99, report_errors: move _101, all_errors: const false, resolution: copy _4, section_flags: copy _6, global_flags: copy _105, gnu_got_exports: move _107, preemptible: copy _109, shared: move _110, pic: copy _10, has_ifuncs: copy _25, has_interposable: copy _23, lld: copy _11, scripted: move _97, no_copy_reloc: move _111, notext_words: move _112, notext_protected: move _113 }; _82 = ScanInputs::<'_> { files: copy _2, ifunc_dsos: move _83, common: move _92 }; _116 = &_50; _115 = Option::<HashSet<GlobalId, FxBuildHasher>>::as_ref(move _116) -> return",
        "let r109 := r21; let r110 := r9.shared; let r92 := Common.mk r93 true false r105 r109 r110 r10 r25 r23 r11; let r82 := r92"),
      (67,"_118 = &((_7.15: ScanPrepareOptions<'_>).5: std::option::Option<bool>); _119 = const scan_pre::promoted[3]; _117 = <Option<bool> as PartialEq>::eq(move _118, move _119) -> return",
        "let r117 := a.dynamicWeak == some true"),
      (68,"_120 = copy (_7.8: bool); _121 = copy (_7.12: bool); _122 = copy (_7.13: std::option::Option<&std::collections::HashSet<bald_got_key::GotTarget, rustc_hash::FxBuildHasher>>); _123 = Option::<&HashSet<GotTarget, FxBuildHasher>>::None; _125 = copy (_7.12: bool)",
        "let r120 := noOverflow; let r125 := relax"),
      (69,"",""),
      (70,"_124 = const true","let r124 := true"),
      (72,"_114 = X86ScanOptions::<'_> { symbolic_ifuncs: move _115, files: copy _2, has_interposable: copy _23, publish_weak: move _117, has_absolute: copy _24, pie: copy _10, no_reloc_overflow: move _120, relax: move _121, keep_slots: move _124, far_got: move _122, initial_exec: move _123 }; _127 = copy (_7.7: bald_args_elf::ArmOptions); _74 = ScanContext::<'_> { tls_ie: move _75, memtag: move _78, diagnostics: move _79, arch: move _80, inputs: move _82, x86: move _114, arm: move _127, lld: copy _11, no_dynamic_linker: move _81 }; _129 = copy ((_7.15: ScanPrepareOptions<'_>).9: std::option::Option<&bald_script_sections::Sections>); _128 = Option::<&Sections>::filter::<{closure@crates/bald-layout-dyn-scan/src/lib.rs:675:45: 675:53}>(move _129, const ZeroSized: {closure@crates/bald-layout-dyn-scan/src/lib.rs:675:45: 675:53}) -> return",
        "let r114 := X86.mk r23 r117 r24 r10 r120 r124; let r74 := (r82,r114)"),
      (73,"_136 = Par::iter::<'_, [&ObjectFile<'_>]>(copy _1, copy _2) -> return",""),
      (74,"_135 = <rayon::slice::Iter<'_, &ObjectFile<'_>> as rayon::iter::IndexedParallelIterator>::enumerate(move _136) -> return",""),
      (75,"_138 = &_74; _139 = &_128; _140 = &_22; _141 = &_26; _142 = &(_7.4: bald_elf_types::Arch); _143 = &(_7.6: bool); _137 = {closure@crates/bald-layout-dyn-scan/src/lib.rs:678:45: 678:67} { scan_context: move _138, placements: copy _5, noload: move _139, files: copy _2, resolution: copy _4, gflags: move _140, ifunc_exports: move _141, opts__arch: move _142, opts__pack_relative_relocs: move _143 }; _134 = <rayon::iter::Enumerate<rayon::slice::Iter<'_, &ObjectFile<'_>>> as ParIteratorExt>::map_par::<Result<ScanResult, anyhow::Error>, {closure@crates/bald-layout-dyn-scan/src/lib.rs:678:45: 678:67}>(move _135, move _137) -> return",
        "let r138 := r74")] },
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
  { file := "layout-dyn-scan", name := "fn scan_pre::{closure#6}("
    header := "perFile (capture : Common × X86) (elf32 : Bool) : Option (Bool × List Bool × Bool)"
    stop := [(3,"r8")]
    dict := [
      (0,"_4 = copy (_3.0: usize); _5 = copy (_3.1: &&bald_input_types::ObjectFile<'_>); _39 = no_retag copy ((*_1).0: &bald_reloc_scan::ScanContext<'_>); _9 = FileId::from_usize_unchecked(copy _4) -> return",
        "let r39 := capture"),
      (1,"_40 = no_retag copy (*_5); _41 = no_retag copy ((*_1).1: &[bald_layout_placement::ScanTargets<'_>]); _11 = &raw const (fake) (*_41); _12 = PtrMetadata(move _11); _13 = Lt(copy _4, copy _12); assert(move _13, \"index out of bounds: the length is {} but the index is {}\", move _12, copy _4) -> success",""),
      (2,"_42 = no_retag copy ((*_1).1: &[bald_layout_placement::ScanTargets<'_>]); _10 = copy (*_42)[_4]; _8 = scan_file(copy _2, copy _39, move _9, copy _40, move _10) -> return",
        "let r8 := dispatch r39 elf32")] },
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
      ("scan_pre::promoted[6]", "Ppc32")] do
    unless (← body dyn ("const " ++ sig ++ ":")) == [["_1 = " ++ value,"_0 = &_1","return"]] do
      throw (IO.userError s!"unexpected {sig}")
  return defs

/-- Perturb operands in the fresh MIR, before dictionary lookup. A
register typo in the control itself must not count as a rejection. -/
private def edits : List (String × Nat × String × String) := [
  ("fn scan_prepare(",240,"0_u8","1_u8"),
  ("fn scan_prepare(",265,"move _369, move _373","move _373, move _369"),
  ("fn scan_prepare(",265,"copy _4, copy _364","copy _2, copy _364"),
  ("fn scan_prepare(",284,"move _397","const true"),
  ("fn scan_prepare::{closure#24}(",0,"GF_INTERPOSABLE","GF_UNDEFINED_WEAK"),
  ("fn scan_prepare(",295,"gflags: move _421","gflags: move _416"),
  ("fn scan_pre(",64,"&_22","&_16"),
  ("fn scan_pre(",66,"has_interposable: copy _23","has_interposable: copy _24"),
  ("fn scan_pre(",72,"has_interposable: copy _23","has_interposable: copy _25"),
  ("fn scan_file_in(",15,"move _28","move _30"),
  ("fn scan_file_in::{closure#1}(",2,"filter_imports","finish")]

private def reject (p : Slice) (rows : List (List String)) (pc : Nat)
    (before after : String) : IO Unit := do
  let some row := rows[pc]? | throw (IO.userError "missing mutation site")
  let changed := row.map (·.replace before after)
  unless changed != row do throw (IO.userError s!"missing operand {before}")
  try
    let _ ← compile p (rows.set pc changed) 128 0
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
    for (a,b) in p.cuts do frame p rows a b
    let term ← compile p rows 128 0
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
