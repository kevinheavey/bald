import GlobalEffects

/-! The address and result writes of resolve_general. Numbers are
representative compiler blocks. Each interval gives the inclusive
end of a block range and its representative, including shared
success and error continuations. The kernel checks every block. -/
open Aeneas.Control Aeneas.Control.Data Observe.Contract
namespace GlobalEffects
set_option maxRecDepth 8192

private def through (pc : Nat) : List (Nat × Nat) → Nat
  | [] => pc
  | (last,k) :: rest => if pc ≤ last then k else through pc rest

def tag (pc : Nat) : Nat :=
  if pc < 53 then through pc [
    (0,0), (9,9), (10,525), (11,11), (13,13), (15,15), (18,18), (20,46), (21,393), (24,612),
    (36,36), (39,39), (46,46), (47,47), (49,49), (50,50), (52,52)]
  else if pc < 130 then through pc [
    (55,55), (56,56), (59,59), (61,126), (62,393), (65,612), (75,75), (76,126), (77,77),
    (79,79), (80,611), (82,82), (88,126), (90,90), (93,93), (97,126), (98,393), (102,612),
    (126,126), (129,129)]
  else if pc < 194 then through pc [
    (131,611), (132,393), (135,612), (150,611), (153,393), (157,612), (159,611), (160,393),
    (166,612), (186,186), (193,611)]
  else if pc < 270 then through pc [
    (196,196), (198,198), (200,200), (203,203), (204,211), (205,525), (211,211), (214,214),
    (215,220), (216,525), (220,220), (221,525), (225,225), (226,226), (227,227), (230,230),
    (241,393), (242,612), (267,267), (269,269)]
  else if pc < 417 then through pc [
    (375,375), (392,611), (393,393), (397,612), (407,407), (416,611)]
  else if pc < 520 then through pc [
    (420,420), (421,525), (422,422), (425,425), (427,525), (431,431), (432,525), (435,435),
    (437,437), (439,439), (440,440), (441,612), (445,610), (483,611), (484,612), (504,611),
    (505,610), (519,611)]
  else if pc < 559 then through pc [
    (522,522), (524,524), (525,525), (526,612), (529,529), (547,547), (548,548), (553,553),
    (554,554), (555,555), (557,557), (558,577)]
  else through pc [
    (560,560), (561,565), (563,563), (565,565), (577,577), (580,611), (584,584), (586,586),
    (608,611), (610,610), (611,611), (612,612)]

def dispatch : Exit :=
  .switch (.variant "(*_4).3")
    [("bald_resolve_types::Definition::Section",9),
     ("bald_resolve_types::Definition::Common",186),
     ("bald_resolve_types::Definition::LinkerDefined",196),
     ("bald_resolve_types::Definition::Absolute",407),
     ("bald_resolve_types::Definition::WeakUndef",420),
     ("bald_resolve_types::Definition::DeferredUndef",610),
     ("bald_resolve_types::Definition::Dynamic",522),
     ("bald_resolve_types::Definition::DiscardedCommon",610)] none

def flag (place : String) (yes no : Nat) : Exit :=
  .switch (.value ("move " ++ place)) [("true",yes),("false",no)] none

def present (place : String) (yes no : Nat) : Exit :=
  .switch (.variant place) [("core::option::Option::Some",yes)] (some no)

def attempt (place : String) (yes no : Nat) : Exit :=
  .switch (.variant place)
    [("core::ops::control_flow::ControlFlow::Continue",yes),("core::ops::control_flow::ControlFlow::Break",no)] none

def graph : Machine Event
  | 0 => some ([], dispatch)
  -- Section and its optional output record.
  | 9 => some ([], flag "_32" 525 11)
  | 11 => some ([], present "_18" 13 36)
  | 13 => some ([], flag "_39" 15 36)
  | 15 => some ([.read .frame], .jump 18)
  | 18 => some ([], attempt "_42" 46 393)
  | 36 => some ([.read .section], .jump 39)
  | 39 => some ([], attempt "_53" 46 393)
  | 46 => some ([.set .computed], .jump 47)
  | 47 => some ([], flag "_82" 49 55)
  | 49 => some ([], present "_85" 50 55)
  | 50 => some ([.read .stub], .jump 52)
  | 52 => some ([.set .stub], .jump 55)
  | 55 => some ([], flag "_96" 56 611)
  | 56 => some ([], flag "_100" 59 75)
  | 59 => some ([], attempt "_101" 126 393)
  | 75 => some ([], flag "_108" 126 77)
  | 77 => some ([], present "_18" 79 393)
  | 79 => some ([], flag "_115" 611 82)
  | 82 => some ([], flag "_120" 126 90)
  | 90 => some ([], flag "_133" 93 126)
  | 93 => some ([], attempt "_140" 126 393)
  | 126 => some ([], .switch (.value "copy _173") [("6u8",129)] (some 611))
  | 129 => some ([], attempt "_176" 611 393)
  -- COMMON reads the existing value.
  | 186 => some ([.read .common], .jump 611)
  -- Linker-defined names and header symbols.
  | 196 => some ([], flag "_524" 198 211)
  | 198 => some ([], flag "_529" 200 211)
  | 200 => some ([], flag "_531" 203 211)
  | 203 => some ([], flag "_533" 211 525)
  | 211 => some ([], flag "_540" 214 220)
  | 214 => some ([], flag "_545" 220 525)
  | 220 => some ([], flag "_552" 525 225)
  | 225 => some ([], present "_563.0" 226 267)
  | 226 => some ([], .switch (.value "copy _563.1") [("true",267),("false",227)] none)
  | 227 => some ([], .switch (.variant "(_563.0 as variant core::option::Option::Some)._0")
      [("bald_resolve_types::StrongReference::File",230)] (some 267))
  | 230 => some ([], flag "_568" 393 267)
  | 267 => some ([.read .linker], .jump 269)
  | 269 => some ([], attempt "_623" 375 393)
  | 375 => some ([.set .linker], .jump 611)
  | 393 => some ([.error], .jump 612)
  -- Absolute definition.
  | 407 => some ([.set .absolute], .jump 611)
  -- Weak undefined, including the recursive _DYNAMIC case.
  | 420 => some ([], flag "_264" 525 422)
  | 422 => some ([], flag "_269" 425 431)
  | 425 => some ([], flag "_270" 525 431)
  | 431 => some ([], flag "_277" 525 435)
  | 435 => some ([], flag "_283" 437 610)
  | 437 => some ([], flag "_288" 439 610)
  | 439 => some ([], flag "_290" 440 610)
  | 440 => some ([.redirect, .recur], .jump 612)
  -- Dynamic symbols, PLT and copy storage.
  | 522 => some ([], flag "_402" 524 529)
  | 524 => some ([], flag "_406" 525 529)
  | 525 => some ([.set .zero, .success], .jump 612)
  | 529 => some ([.set .zero], present "(*_420)" 547 611)
  | 547 => some ([.read .plt], .jump 548)
  | 548 => some ([], present "_442" 553 584)
  | 553 => some ([], flag "_454" 577 554)
  | 554 => some ([], flag "_455" 611 555)
  | 555 => some ([], flag "_456" 611 557)
  | 557 => some ([], flag "_457" 577 560)
  | 560 => some ([], flag "_460" 565 563)
  | 563 => some ([], flag "_463" 565 611)
  | 565 => some ([], flag "_465" 577 611)
  | 577 => some ([.set .plt], .jump 611)
  | 584 => some ([], present "_479" 586 611)
  | 586 => some ([.set .copy], .jump 611)
  -- Deferred undefined, discarded COMMON and other zero assignments.
  | 610 => some ([.set .zero], .jump 611)
  -- Normal completion.
  | 611 => some ([.success], .jump 612)
  | 612 => some ([], .ret)
  | _ => none

end GlobalEffects
