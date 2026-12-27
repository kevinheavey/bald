import IncrementalElfApplyMir

/-! Focused rustc 1.100 MIR reader. Run with --run and the overflow mode
(checked or unchecked), followed by the MIR files for replace, arch and
own, then the ELF MIR for offset_of. Check complete basic blocks,
including normal successors and Result
errors. Unwinding, allocation failure and the iterator implementations
are outside the slice. The numbering below is that of the checked build.

Entry is the construction of the offset and put closures. Plan field
9 is freed. Follow the ordinary section path through the empty
relocation iterator, the empty auxiliary lists and the finish call.
The projection to eligible sections in iteration order remains an input. -/
namespace IncrementalElf.Apply.Mir
namespace Check

abbrev Read := Except String

private def functionBody (text signature : String) : Read String := do
  let [_,rest] := text.splitOn ("\nfn " ++ signature) | throw ("missing or ambiguous " ++ signature)
  let body :: _ :: _ := rest.splitOn "\n}" | throw "unterminated function"
  return body

private def block (body : String) (n : Nat) : Read String := do
  let [_,rest] := body.splitOn ("\n    bb" ++ toString n ++ ": {\n") | throw s!"missing or ambiguous bb{n}"
  let code :: _ :: _ := rest.splitOn "\n    }" | throw s!"unterminated bb{n}"
  let lines := (code.splitOn "\n").map fun line => line.trimAscii.toString
  let some last := lines.getLast? | throw "empty block"
  let normal := (last.splitOn ", unwind").head!
  return String.intercalate " " (lines.dropLast ++ [normal])

private def number (checked : Bool) (n : Nat) :=
  if checked || n < 40 then n else if n < 200 then n - 2 else if n < 370 then n - 5 else n - 7

private def renumber (marker : String) (f : Nat → Nat) (s : String) : String :=
  match s.splitOn marker with
  | [] => s
  | head :: rest =>
    let one (part : String) :=
      let digits := part.takeWhile Char.isDigit
      match digits.toString.toNat? with
      | none => part
      | some n => toString (f n) ++ (part.dropWhile Char.isDigit).toString
    String.intercalate marker (head :: rest.map one)

/-- Substitute into the expected instructions only. Each skipped
overflow calculation removes locals and basic blocks. The first local
to shift in this slice is _56, then _73 onwards. X86_64 is a name. -/
private def rename (checked : Bool) (s : String) : String :=
  if checked then s else
    let localId := fun n => if n == 56 || n ≥ 73 then n - (if n < 321 then 2 else 5) else n
    renumber "bb" (number false) (renumber "_" localId s)

private def expect (body : String) (checked : Bool) (n : Nat) (code : String) : Read Unit := do
  let actual ← block body (number checked n)
  let wanted := rename checked code
  unless actual == wanted do throw s!"bb{n} expected {wanted}\nfound {actual}"

private def call (code : String) (ret : Nat) := code ++ " -> [return: bb" ++ toString ret

private def offset := "{closure@crates/bald-elf-replace/src/apply.rs:85:21: 85:35}"
private def put := "{closure@crates/bald-elf-replace/src/apply.rs:91:19: 91:68}"
private def invoke := "<" ++ put ++ " as FnMut<(&mut Writes, u64, &[u8])>>::call_mut"
private def image := "<Image<'_> as Deref>::deref"
private def elf := "bald_elf_replace_elf::Elf<'_>"
private def tryUnit := "<Result<(), String> as Try>::branch"
private def residual := "<Result<Applied, String> as FromResidual<Result<!, String>>>::from_residual"
private def error := "std::result::Result<!, std::string::String>"
private def vec := "<Vec<u8> as Deref>::deref"

private def helpers (lib arch own : String) : Read Unit := do
  let m ← functionBody arch "<impl at crates/bald-elf-replace-arch/src/lib.rs:43:1: 43:13>::trap(_1: Machine) -> u8 {"
  let mt := expect m true
  mt 0 "_2 = discriminant(_1); switchInt(move _2) -> [0: bb3, 1: bb2, 2: bb2, otherwise: bb1];"
  mt 1 "unreachable;"
  for (n,machine) in [(3,Machine.x86),(2,.arm),(2,.riscv)] do
    mt n ("_0 = const " ++ toString (trap machine) ++ "_u8; goto -> bb4;")
  mt 4 "return;"
  let k ← functionBody own "clears(_1: &Elf<'_>, _2: u64, _3: u64) -> bool {"
  let ck := expect k true
  ck 0 (call "_4 = kind(copy _1, copy _2, copy _3)" 1)
  ck 1 "_5 = discriminant(_4); switchInt(move _5) -> [1: bb3, 0: bb2, otherwise: bb6];"
  ck 2 "_0 = const false; goto -> bb5;"
  let allowed := (List.range 6).filter fun i => clears (some i)
  ck 3 ("switchInt(copy ((_4 as Some).0: usize)) -> [" ++
    String.join (allowed.map fun i => toString i ++ ": bb4, ") ++ "otherwise: bb2];")
  ck 4 "_0 = const true; goto -> bb5;"
  ck 5 "return;"
  ck 6 "unreachable;"
  let f ← functionBody lib "apply::apply::{closure#4}("
  let cf := expect f true
  cf 0 (call ("_8 = no_retag copy ((*_1).0: &bald_elf_replace_image::Image<'_>); _5 = " ++ image ++ "(copy _8)") 1)
  cf 1 (call ("_4 = &((*_5).0: " ++ elf ++ "); _3 = Elf::<'_>::offset_of(move _4, copy _2)") 2)
  let msg := "{closure@crates/bald-elf-replace/src/apply.rs:89:25: 89:27}"
  cf 2 (call ("_7 = &_2; _6 = " ++ msg ++ " { address: move _7 }; _0 = Option::<u64>::ok_or_else::<String, " ++ msg ++ ">(move _3, move _6)") 3)
  cf 3 "return;"
  let p ← functionBody lib "apply::apply::{closure#5}("
  let cp := expect p true
  let room := "bald_elf_replace_placed::Room"
  cp 0 (call ("_7 = no_retag copy ((*_1).0: &mut std::vec::Vec<" ++ room ++ ">); _5 = <Vec<" ++ room ++ "> as DerefMut>::deref_mut(copy _7)") 1)
  cp 1 (call ("_8 = no_retag copy ((*_1).1: &" ++ offset ++ "); _6 = copy (*_8); _0 = put::<" ++ offset ++ ">(copy _5, move _6, copy _2, copy _3, copy _4)") 2)
  cp 2 "return;"

/-- Decode each boolean edge. In particular an inverted branch produces
a different tree even when both destination blocks still exist. -/
private def branch (b : String) (checked : Bool) (n : Nat) (before : String)
    (test : Test) (yes no : Nat × Tree) : Read Tree := do
  let cond := match test with
    | .executable => "copy _85"
    | .clears => "move _86"
  let code (y z : Nat) := before ++ "switchInt(" ++ cond ++ ") -> [0: bb" ++ toString z ++ ", otherwise: bb" ++ toString y ++ "];"
  let actual ← block b (number checked n)
  if actual == rename checked (code yes.1 no.1) then return .branch test yes.2 no.2
  if actual == rename checked (code no.1 yes.1) then return .branch test no.2 yes.2
  throw s!"unexpected switch or operands at bb{n}"

private def freed (b : String) (checked : Bool) : Read Tree := do
  let e := expect b checked
  e 4 "unreachable;"
  e 40 (call ("_73 = " ++ offset ++ " { image: copy _2 }; _75 = &mut _26; _76 = &_73; _74 = " ++ put ++
    " { rooms: move _75, offset_of: move _76 }; _78 = &((*_5).9: std::vec::Vec<(u64, u64, bool)>); " ++
    "_77 = <&Vec<(u64, u64, bool)> as IntoIterator>::into_iter(move _78)") 41)
  e 41 "_79 = move _77; goto -> bb42;"
  e 42 (call "_81 = &mut _79; _80 = <std::slice::Iter<'_, (u64, u64, bool)> as Iterator>::next(copy _81)" 43)
  e 43 "_82 = discriminant(_80); switchInt(move _82) -> [0: bb45, 1: bb44, otherwise: bb4];"
  e 45 (call "_102 = Vec::<bald_elf_replace_elf::Rela>::new()" 62)
  e 46 (call ("_88 = " ++ image ++ "(copy _2)") 47)
  e 47 (call ("_87 = &((*_88).0: " ++ elf ++ "); _86 = clears(copy _87, copy _83, copy _84)") 48)
  e 50 (call "_89 = Machine::trap(copy _11)" 370)
  e 370 "goto -> bb52;"
  e 51 "_89 = const 0_u8; goto -> bb52;"
  e 52 (call "_92 = &mut _74; _97 = copy _89; _99 = <usize as TryFrom<u64>>::try_from(copy _84)" 53)
  e 53 (call "_98 = Result::<usize, TryFromIntError>::unwrap_or(move _99, const 0_usize)" 54)
  e 54 (call "_96 = std::vec::from_elem::<u8>(move _97, move _98)" 55)
  e 55 (call ("_95 = &_96; _94 = " ++ vec ++ "(copy _95)") 56)
  e 56 (call ("_93 = (copy _10, copy _83, copy _94); _91 = " ++ invoke ++ "(move _92, move _93)") 57)
  e 57 (call ("_90 = " ++ tryUnit ++ "(move _91)") 58)
  e 58 "_100 = discriminant(_90); switchInt(move _100) -> [0: bb59, 1: bb60, otherwise: bb4];"
  e 59 (call "drop(_96)" 42)
  e 60 (call ("_101 = move ((_90 as Break).0: " ++ error ++ "); _0 = " ++ residual ++ "(copy _101)") 61)
  e 61 (call "drop(_96)" 336)
  e 336 (call "drop(_56)" 337)
  e 337 (call "drop(_26)" 341)
  e 341 "_543 = const false; goto -> bb342;"
  e 342 "return;"
  let choose ← branch b checked 49 "" .executable (50,.put .trap) (51,.put (.literal 0))
  let data ← branch b checked 48 "" .clears (49,choose) (42,.skip)
  let unpack (i : Nat) (ty : String) :=
    let r := "_" ++ toString (524+i)
    r ++ " = no_retag copy ((_80 as Some).0: &(u64, u64, bool)); _" ++ toString (83+i) ++
      " = copy ((*" ++ r ++ ")." ++ toString i ++ ": " ++ ty ++ "); "
  branch b checked 44 (unpack 0 "u64" ++ unpack 1 "u64" ++ unpack 2 "bool") .executable (49,choose) (46,data)

/-- The None edges of the unused output lists. Each iterator must be
built from the indicated field, with no intervening stores. -/
private def emptyLoop (e : Nat → String → Read Unit) (start first field localId exit : Nat)
    (ty : String) : Read Unit := do
  let v := fun i => "_" ++ toString (localId + i)
  e start (call (v 1 ++ " = &((*_5)." ++ toString field ++ ": std::vec::Vec<" ++ ty ++ ">); " ++
    v 0 ++ " = <&Vec<" ++ ty ++ "> as IntoIterator>::into_iter(move " ++ v 1 ++ ")") first)
  e first (v 2 ++ " = move " ++ v 0 ++ "; goto -> bb" ++ toString (first+1) ++ ";")
  e (first+1) (call (v 4 ++ " = &mut " ++ v 2 ++ "; " ++ v 3 ++ " = <std::slice::Iter<'_, " ++
    ty ++ "> as Iterator>::next(copy " ++ v 4 ++ ")") (first+2))
  e (first+2) (v 5 ++ " = discriminant(" ++ v 3 ++ "); switchInt(move " ++ v 5 ++ ") -> [0: bb" ++
    toString exit ++ ", 1: bb" ++ toString (first+3) ++ ", otherwise: bb4];")

private def plain (lib b : String) (checked : Bool) : Read Unit := do
  let e := expect b checked
  let c := fun n s ret => e n (call s ret)
  let obj := "bald_elf_replace_object::Object<'_>"
  let pair := "(&" ++ obj ++ ", &Old)"
  let it := fun t => "std::slice::Iter<'_, " ++ t ++ ">"
  let enum := fun t => "std::iter::Enumerate<" ++ it t ++ ">"
  let rela := "bald_elf_replace_elf::Rela"
  let enumerate := fun t => "<" ++ it t ++ " as Iterator>::enumerate"
  let into := fun t => "<" ++ enum t ++ " as IntoIterator>::into_iter"
  let next := fun t => "<" ++ enum t ++ " as Iterator>::next"
  let someRow := "((_109 as Some).0: (usize, &(&" ++ obj ++ ", &bald_elf_replace_plan::Old)))"
  c 62 "_103 = Vec::<(usize, usize)>::new()" 63
  c 63 "_104 = Vec::<u64>::new()" 64
  c 64 ("_541 = const true; _107 = core::slice::<impl [" ++ pair ++ "]>::iter(copy _4)") 65
  c 65 ("_106 = " ++ enumerate pair ++ "(move _107)") 66
  c 66 ("_105 = " ++ into pair ++ "(move _106)") 67
  e 67 "_108 = move _105; goto -> bb68;"
  c 68 ("_110 = &mut _108; _109 = " ++ next pair ++ "(copy _110)") 69
  e 69 "_111 = discriminant(_109); switchInt(move _111) -> [0: bb71, 1: bb70, otherwise: bb4];"
  c 70 ("_112 = copy (" ++ someRow ++ ".0: usize); _527 = no_retag copy (" ++ someRow ++ ".1: &(&" ++
    obj ++ ", &bald_elf_replace_plan::Old)); _113 = &((*_527).0: &" ++ obj ++
    "); _115 = &((*_5).3: std::vec::Vec<bald_elf_replace_plan::Laid>); _114 = <Vec<Laid> as Index<usize>>::index(move _115, copy _112)") 72
  c 72 "_120 = &((*_114).0: std::vec::Vec<bool>); _119 = <Vec<bool> as Deref>::deref(move _120)" 73
  c 73 "_118 = core::slice::<impl [bool]>::iter(copy _119)" 74
  c 74 ("_117 = " ++ enumerate "bool" ++ "(move _118)") 75
  c 75 ("_116 = " ++ into "bool" ++ "(move _117)") 76
  e 76 "_121 = move _116; goto -> bb77;"
  c 77 ("_123 = &mut _121; _122 = " ++ next "bool" ++ "(copy _123)") 78
  e 78 "_124 = discriminant(_122); switchInt(move _124) -> [0: bb68, 1: bb79, otherwise: bb4];"
  c 79 ("_125 = copy (((_122 as Some).0: (usize, &bool)).0: usize); " ++
    "_528 = no_retag copy (((_122 as Some).0: (usize, &bool)).1: &bool); _126 = copy (*_528); " ++
    "_131 = &((*_114).1: std::vec::Vec<std::option::Option<u64>>); _130 = <Vec<Option<u64>> as Index<usize>>::index(move _131, copy _125)") 80
  let live := "{closure@crates/bald-elf-replace/src/apply.rs:109:56: 109:59}"
  c 80 ("_129 = copy (*_130); _133 = &_126; _132 = " ++ live ++ " { live: move _133 }; _128 = Option::<u64>::filter::<" ++ live ++ ">(move _129, move _132)") 81
  expect (← functionBody lib "apply::apply::{closure#6}(") true 0 "_3 = no_retag copy (_1.0: &bool); _0 = copy (*_3); return;"
  e 81 "_134 = discriminant(_128); switchInt(move _134) -> [1: bb82, 0: bb77, otherwise: bb4];"
  c 82 ("_127 = copy ((_128 as Some).0: u64); _529 = no_retag copy (*_113); _137 = &(((*_529).0: " ++ elf ++
    ").3: std::vec::Vec<bald_elf_replace_elf::Section>); _136 = <Vec<Section> as Index<usize>>::index(move _137, copy _125)") 83
  e 83 ("_135 = copy (*_136); _140 = copy (_135.2: u64); _139 = BitAnd(move _140, const bald_elf_types::SHF_ALLOC); " ++
    "_138 = Eq(move _139, const 0_u64); switchInt(move _138) -> [0: bb84, otherwise: bb77];")
  e 84 "_142 = copy (_135.1: u32); _141 = Eq(move _142, const bald_elf_types::SHT_NOBITS); switchInt(move _141) -> [0: bb86, otherwise: bb85];"
  e 86 "_147 = copy (_135.1: u32); _146 = Eq(move _147, const bald_elf_types::SHT_NOBITS); switchInt(move _146) -> [0: bb88, otherwise: bb87];"
  c 88 ("_531 = no_retag copy (*_113); _183 = &((*_531).0: " ++ elf ++ "); _182 = Elf::<'_>::bytes(move _183, copy _125)") 113
  c 113 "_181 = Option::<&[u8]>::ok_or::<&str>(move _182, const \"a section is malformed\")" 114
  c 114 "_180 = <Result<&[u8], &str> as Try>::branch(move _181)" 115
  e 115 "_184 = discriminant(_180); switchInt(move _184) -> [0: bb116, 1: bb117, otherwise: bb4];"
  c 116 "_186 = copy ((_180 as Continue).0: &[u8]); _187 = std::slice::<impl [u8]>::to_vec(copy _186)" 118
  c 117 ("_185 = copy ((_180 as Break).0: std::result::Result<!, &str>); " ++
    "_0 = <Result<Applied, String> as FromResidual<Result<!, &str>>>::from_residual(copy _185)") 372
  c 118 ("_190 = copy (_135.2: u64); _189 = BitAnd(move _190, const bald_elf_types::SHF_EXECINSTR); " ++
    "_188 = Ne(move _189, const 0_u64); _192 = &mut _56; _194 = copy (_135.5: u64); _193 = (copy _127, move _194); " ++
    "_191 = Vec::<(u64, u64)>::push(move _192, move _193)") 119
  c 119 ("_196 = &_102; _195 = Vec::<" ++ rela ++ ">::len(move _196)") 120
  c 120 ("_532 = no_retag copy (*_113); _199 = " ++ image ++ "(copy _2)") 121
  c 121 ("_198 = copy ((*_199).8: bald_elf_replace_elf::TlsCalls); _197 = " ++
    "bald_elf_replace_object::Object::<'_>::applied_relocations_of(copy _532, copy _1, copy _125, move _198)") 122
  let resolve := "{closure@crates/bald-elf-replace/src/apply.rs:149:27: 149:40}"
  e 122 ("_201 = &_11; _202 = &_188; _200 = " ++ resolve ++
    " { laid: copy _114, machine: move _201, executable: move _202, original: copy _186 }; " ++
    "_204 = discriminant(_11); switchInt(move _204) -> [0: bb125, 1: bb124, 2: bb123, otherwise: bb4];")
  for (n,name) in [(123,"Riscv64"),(124,"Aarch64"),(125,"X86_64")] do
    e n ("_203 = bald_elf_types::Arch::" ++ name ++ "; goto -> bb126;")
  let iter := "core::slice::<impl [" ++ rela ++ "]>::iter"
  let deref := "<Vec<" ++ rela ++ "> as Deref>::deref"
  let target := "((u32, u64, i64), bald_elf_replace_reloc::Target)"
  c 126 ("_213 = &_197; _212 = " ++ deref ++ "(move _213)") 127
  c 127 ("_211 = " ++ iter ++ "(copy _212)") 128
  c 128 ("_210 = <" ++ it rela ++ " as Iterator>::map::<Result<((u32, u64, i64), Target), String>, " ++ resolve ++ ">(move _211, copy _200)") 129
  c 129 ("_209 = &mut _210; _208 = copy _209 as &mut dyn std::iter::Iterator<Item = std::result::Result<" ++ target ++
    ", std::string::String>> (PointerCoercion(Unsize, Implicit)); _207 = Machine::paired(copy _11, copy _127, move _208, copy _7)") 130
  c 130 "_206 = <Result<Paired, String> as Try>::branch(move _207)" 131
  e 131 "_214 = discriminant(_206); switchInt(move _214) -> [0: bb132, 1: bb133, otherwise: bb4];"
  c 132 ("_216 = move ((_206 as Continue).0: bald_elf_replace_reloc::Paired); _205 = move _216; _221 = &_197; _220 = " ++ deref ++ "(move _221)") 134
  c 133 ("_215 = move ((_206 as Break).0: " ++ error ++ "); _0 = " ++ residual ++ "(copy _215)") 373
  c 134 ("_219 = " ++ iter ++ "(copy _220)") 135
  c 135 ("_218 = " ++ enumerate rela ++ "(move _219)") 136
  c 136 ("_217 = " ++ into rela ++ "(move _218)") 137
  e 137 "_222 = move _217; goto -> bb138;"
  c 138 ("_224 = &mut _222; _223 = " ++ next rela ++ "(copy _224)") 139
  e 139 "_225 = discriminant(_223); switchInt(move _225) -> [0: bb141, 1: bb140, otherwise: bb4];"
  c 141 "_323 = &((*_114).4: std::vec::Vec<usize>); _322 = <Vec<usize> as Deref>::deref(move _323)" 200
  c 200 "_324 = &_125; _321 = core::slice::<impl [usize]>::contains(copy _322, copy _324)" 201
  e 201 "switchInt(move _321) -> [0: bb209, otherwise: bb202];"
  e 209 "switchInt(copy _188) -> [0: bb215, otherwise: bb210];"
  c 210 ("_344 = &_187; _343 = " ++ vec ++ "(copy _344)") 211
  c 211 "_342 = Machine::check_code(copy _11, copy _343, copy _127)" 212
  c 212 ("_341 = " ++ tryUnit ++ "(move _342)") 213
  e 213 "_345 = discriminant(_341); switchInt(move _345) -> [0: bb215, 1: bb214, otherwise: bb4];"
  c 214 ("_346 = move ((_341 as Break).0: " ++ error ++ "); _0 = " ++ residual ++ "(copy _346)") 381
  c 215 ("_349 = &mut _74; _352 = &_187; _351 = " ++ vec ++ "(copy _352)") 216
  c 216 ("_350 = (copy _10, copy _127, copy _351); _348 = " ++ invoke ++ "(move _349, move _350)") 217
  c 217 ("_347 = " ++ tryUnit ++ "(move _348)") 218
  e 218 "_353 = discriminant(_347); switchInt(move _353) -> [0: bb219, 1: bb220, otherwise: bb4];"
  c 219 "drop(_205)" 221
  c 220 ("_354 = move ((_347 as Break).0: " ++ error ++ "); _0 = " ++ residual ++ "(copy _354)") 382
  c 221 "drop(_197)" 222
  c 222 "drop(_187)" 77
  e 372 "goto -> bb361;"
  e 373 "goto -> bb332;"
  e 381 "goto -> bb331;"
  e 382 "goto -> bb331;"
  c 331 "drop(_205)" 332
  c 332 "drop(_197)" 333
  c 333 "drop(_187)" 361
  e 361 "switchInt(copy _541) -> [0: bb334, otherwise: bb360];"
  c 360 "drop(_104)" 334
  c 334 "_541 = const false; drop(_103)" 335
  c 335 "drop(_102)" 336
  emptyLoop e 71 225 7 355 229 "(u64, bald_elf_replace_plan::Slot)"
  emptyLoop e 229 258 16 416 262 "bald_elf_replace_tls::Own"
  emptyLoop e 262 283 6 452 287 "(u64, u64)"
  emptyLoop e 287 298 5 474 302 "(u64, u64)"
  c 302 ("_541 = const false; _542 = const true; _501 = move _104; _503 = &_56; " ++
    "_502 = <Vec<(u64, u64)> as Deref>::deref(copy _503)") 315
  c 315 "_542 = const false; _500 = pads(copy _2, copy _11, move _501, copy _502)" 316
  c 316 "_542 = const false; _499 = <Vec<u64> as IntoIterator>::into_iter(move _500)" 317
  e 317 "_504 = move _499; goto -> bb318;"
  c 318 "_506 = &mut _504; _505 = <std::vec::IntoIter<u64> as Iterator>::next(copy _506)" 319
  e 319 "_507 = discriminant(_505); switchInt(move _507) -> [0: bb321, 1: bb320, otherwise: bb4];"
  c 321 "drop(_504)" 328
  c 328 "_543 = const false; _520 = move _26; _519 = bald_elf_replace_placed::finish(move _520, copy _10)" 329

/-- File-backed PT_LOAD selection and address arithmetic of the callback. -/
private def mapping (checked : Bool) (text : String) : Read Unit := do
  let name := "<impl at crates/bald-elf-replace-elf/src/lib.rs:615:1: 615:17>::offset_of"
  let f := expect (← functionBody text (name ++ "(")) true
  let pred := "{closure@crates/bald-elf-replace-elf/src/lib.rs:801:19: 801:22}"
  let addr := "{closure@crates/bald-elf-replace-elf/src/lib.rs:802:18: 802:21}"
  f 0 (call "_7 = &((*_1).2: std::vec::Vec<Segment>); _6 = <Vec<Segment> as Deref>::deref(move _7)" 1)
  f 1 (call "_5 = core::slice::<impl [Segment]>::iter(copy _6)" 2)
  f 2 (call ("_4 = &mut _5; _9 = &_2; _8 = " ++ pred ++ " { vaddr: move _9 }; " ++
    "_3 = <std::slice::Iter<'_, Segment> as Iterator>::find::<" ++ pred ++ ">(move _4, move _8)") 3)
  f 3 (call ("_11 = &_2; _10 = " ++ addr ++ " { vaddr: move _11 }; _0 = Option::<&Segment>::map::<u64, " ++ addr ++ ">(move _3, move _10)") 4)
  f 4 "return;"
  let p := expect (← functionBody text (name ++ "::{closure#0}(")) true
  p 0 ("_12 = no_retag copy (*_2); _4 = copy ((*_12).0: u32); _3 = Eq(move _4, const bald_elf_types::PT_LOAD); " ++
    "switchInt(move _3) -> [0: bb3, otherwise: bb1];")
  p 1 ("_13 = no_retag copy (*_2); _6 = copy ((*_13).3: u64); _14 = no_retag copy ((*_1).0: &u64); " ++
    "_7 = copy (*_14); _5 = Le(move _6, move _7); switchInt(move _5) -> [0: bb3, otherwise: bb2];")
  p 2 (call ("_15 = no_retag copy ((*_1).0: &u64); _8 = copy (*_15); _16 = no_retag copy (*_2); " ++
    "_10 = copy ((*_16).3: u64); _17 = no_retag copy (*_2); _11 = copy ((*_17).4: u64); " ++
    "_9 = core::num::<impl u64>::saturating_add(move _10, move _11)") 4)
  p 3 "_0 = const false; goto -> bb5;"
  p 4 "_0 = Lt(move _8, move _9); goto -> bb5;"
  p 5 "return;"
  let m := expect (← functionBody text (name ++ "::{closure#1}(")) true
  let r := if checked then "_9" else "_7"
  let inputs := "_3 = copy ((*_2).2: u64); " ++ r ++ " = no_retag copy (_1.0: &u64); _5 = copy (*" ++ r ++ "); _6 = copy ((*_2).3: u64); "
  if checked then
    m 0 (inputs ++ "_7 = SubWithOverflow(copy _5, copy _6); assert(!move (_7.1: bool), \"attempt to compute `{} - {}`, which would overflow\", move _5, move _6) -> [success: bb1")
    m 1 ("_4 = move (_7.0: u64); _8 = AddWithOverflow(copy _3, copy _4); " ++
      "assert(!move (_8.1: bool), \"attempt to compute `{} + {}`, which would overflow\", move _3, move _4) -> [success: bb2")
    m 2 "_0 = move (_8.0: u64); return;"
  else
    m 0 (inputs ++ "_4 = Sub(move _5, move _6); _0 = Add(move _3, move _4); return;")

private def candidate (checked : Bool) (lib arch own loads : String) : Read Tree := do
  mapping checked loads
  helpers lib arch own
  let b ← functionBody lib "apply::apply("
  for binding in ["image => _2","plan => _5","writes => _10","machine => _11","rooms => _26",
      "put => _74","start => _83","size => _84","executable => _85","fill => _89"] do
    unless b.contains (rename checked ("debug " ++ binding ++ ";")) do throw ("missing " ++ binding)
  plain lib b checked
  freed b checked

def read (checked : Bool) (lib arch own loads : String) : Read Tree :=
  match candidate checked lib arch own loads with
  | .error msg => .error msg
  | .ok tree => if tree = body then .ok tree else .error "freed decisions changed"

theorem accepted {checked lib arch own loads tree} (h : read checked lib arch own loads = .ok tree) :
    tree = body := by
  unfold read at h
  split at h
  · contradiction
  split at h
  · cases h; assumption
  · contradiction

#print axioms accepted

/-- Local negative controls on the compiler output. Require that the
intended edit was made and that the changed program no longer passes. -/
def controls (checked : Bool) (lib arch own loads : String) : Read Unit := do
  for (before,after) in [
      ("switchInt(move _86) -> [0: bb42, otherwise: bb49]", "switchInt(move _86) -> [0: bb49, otherwise: bb42]"),
      ("_89 = const 0_u8", "_89 = const 1_u8"),
      ("_93 = (copy _10, copy _83, copy _94)", "_93 = (copy _10, copy _84, copy _94)"),
      ("[0: bb59, 1: bb60, otherwise: bb4]", "[0: bb59, 1: bb59, otherwise: bb4]"),
      ("_352 = &_187;", "_352 = &_96;")] do
    let changed := lib.replace (rename checked before) (rename checked after)
    if changed == lib then throw ("missing control site " ++ before)
    if let .ok _ := read checked changed arch own loads then throw ("accepted mutation at " ++ before)

end Check
end IncrementalElf.Apply.Mir

def main (args : List String) : IO Unit := do
  let [mode,lib,arch,own,loads] := args | throw (IO.userError "expected mode, replace, arch, own and ELF MIR")
  unless mode == "checked" || mode == "unchecked" do throw (IO.userError "unknown mode")
  let program ← IO.FS.readFile lib
  let machine ← IO.FS.readFile arch
  let kinds ← IO.FS.readFile own
  let segments ← IO.FS.readFile loads
  let checked := mode == "checked"
  match IncrementalElf.Apply.Mir.Check.read checked program machine kinds segments with
  | .error msg => throw (IO.userError msg)
  | .ok _ =>
    match IncrementalElf.Apply.Mir.Check.controls checked program machine kinds segments with
    | .error msg => throw (IO.userError msg)
    | .ok _ => IO.println s!"{mode} producer matched, five mutations rejected"
