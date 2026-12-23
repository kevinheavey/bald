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
    (0,0), (9,9), (10,530), (11,11), (13,13), (15,15), (18,18), (20,46), (21,398), (24,617),
    (36,36), (39,39), (46,46), (47,47), (49,49), (50,50), (52,52)]
  else if pc < 130 then through pc [
    (55,55), (56,56), (59,59), (61,126), (62,398), (65,617), (75,75), (76,126), (77,77),
    (79,79), (80,616), (82,82), (88,126), (90,90), (93,93), (97,126), (98,398), (102,617),
    (126,126), (129,129)]
  else if pc < 194 then through pc [
    (131,616), (132,398), (135,617), (150,616), (153,398), (157,617), (159,616), (160,398),
    (166,617), (186,186), (193,616)]
  else if pc < 270 then through pc [
    (196,196), (198,198), (200,200), (203,203), (204,211), (205,530), (211,211), (214,214),
    (215,220), (216,530), (220,220), (221,530), (225,225), (226,226), (227,227), (230,230),
    (241,398), (242,617), (267,267), (269,269)]
  else if pc < 422 then through pc [
    (380,380), (397,616), (398,398), (402,617), (412,412), (421,616)]
  else if pc < 525 then through pc [
    (425,425), (426,530), (427,427), (430,430), (432,530), (436,436), (437,530), (440,440),
    (442,442), (444,444), (445,445), (446,617), (450,615), (488,616), (489,617), (509,616),
    (510,615), (524,616)]
  else if pc < 564 then through pc [
    (527,527), (529,529), (530,530), (531,617), (534,534), (552,552), (553,553), (558,558),
    (559,559), (560,560), (562,562), (563,582)]
  else through pc [
    (565,565), (566,570), (568,568), (570,570), (582,582), (585,616), (589,589), (591,591),
    (613,616), (615,615), (616,616), (617,617)]

def dispatch : Exit :=
  .switch (.variant "(*_4).2")
    [("bald_resolve_types::Definition::Section",9),
     ("bald_resolve_types::Definition::Common",186),
     ("bald_resolve_types::Definition::LinkerDefined",196),
     ("bald_resolve_types::Definition::Absolute",412),
     ("bald_resolve_types::Definition::WeakUndef",425),
     ("bald_resolve_types::Definition::DeferredUndef",615),
     ("bald_resolve_types::Definition::Dynamic",527),
     ("bald_resolve_types::Definition::DiscardedCommon",615)] none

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
  | 9 => some ([], flag "_32" 530 11)
  | 11 => some ([], present "_18" 13 36)
  | 13 => some ([], flag "_39" 15 36)
  | 15 => some ([.read .frame], .jump 18)
  | 18 => some ([], attempt "_42" 46 398)
  | 36 => some ([.read .section], .jump 39)
  | 39 => some ([], attempt "_53" 46 398)
  | 46 => some ([.set .computed], .jump 47)
  | 47 => some ([], flag "_82" 49 55)
  | 49 => some ([], present "_85" 50 55)
  | 50 => some ([.read .stub], .jump 52)
  | 52 => some ([.set .stub], .jump 55)
  | 55 => some ([], flag "_96" 56 616)
  | 56 => some ([], flag "_100" 59 75)
  | 59 => some ([], attempt "_101" 126 398)
  | 75 => some ([], flag "_108" 126 77)
  | 77 => some ([], present "_18" 79 398)
  | 79 => some ([], flag "_115" 616 82)
  | 82 => some ([], flag "_120" 126 90)
  | 90 => some ([], flag "_133" 93 126)
  | 93 => some ([], attempt "_140" 126 398)
  | 126 => some ([], .switch (.value "copy _173") [("6u8",129)] (some 616))
  | 129 => some ([], attempt "_176" 616 398)
  -- COMMON reads the existing value.
  | 186 => some ([.read .common], .jump 616)
  -- Linker-defined names and header symbols.
  | 196 => some ([], flag "_524" 198 211)
  | 198 => some ([], flag "_529" 200 211)
  | 200 => some ([], flag "_531" 203 211)
  | 203 => some ([], flag "_533" 211 530)
  | 211 => some ([], flag "_540" 214 220)
  | 214 => some ([], flag "_545" 220 530)
  | 220 => some ([], flag "_552" 530 225)
  | 225 => some ([], present "_563.0" 226 267)
  | 226 => some ([], .switch (.value "copy _563.1") [("true",267),("false",227)] none)
  | 227 => some ([], .switch (.variant "(_563.0 as variant core::option::Option::Some)._0")
      [("bald_resolve_types::StrongReference::File",230)] (some 267))
  | 230 => some ([], flag "_568" 398 267)
  | 267 => some ([.read .linker], .jump 269)
  | 269 => some ([], attempt "_623" 380 398)
  | 380 => some ([.set .linker], .jump 616)
  | 398 => some ([.error], .jump 617)
  -- Absolute definition.
  | 412 => some ([.set .absolute], .jump 616)
  -- Weak undefined, including the recursive _DYNAMIC case.
  | 425 => some ([], flag "_264" 530 427)
  | 427 => some ([], flag "_269" 430 436)
  | 430 => some ([], flag "_270" 530 436)
  | 436 => some ([], flag "_277" 530 440)
  | 440 => some ([], flag "_283" 442 615)
  | 442 => some ([], flag "_288" 444 615)
  | 444 => some ([], flag "_290" 445 615)
  | 445 => some ([.redirect, .recur], .jump 617)
  -- Dynamic symbols, PLT and copy storage.
  | 527 => some ([], flag "_402" 529 534)
  | 529 => some ([], flag "_406" 530 534)
  | 530 => some ([.set .zero, .success], .jump 617)
  | 534 => some ([.set .zero], present "(*_420)" 552 616)
  | 552 => some ([.read .plt], .jump 553)
  | 553 => some ([], present "_442" 558 589)
  | 558 => some ([], flag "_454" 582 559)
  | 559 => some ([], flag "_455" 616 560)
  | 560 => some ([], flag "_456" 616 562)
  | 562 => some ([], flag "_457" 582 565)
  | 565 => some ([], flag "_460" 570 568)
  | 568 => some ([], flag "_463" 570 616)
  | 570 => some ([], flag "_465" 582 616)
  | 582 => some ([.set .plt], .jump 616)
  | 589 => some ([], present "_479" 591 616)
  | 591 => some ([.set .copy], .jump 616)
  -- Deferred undefined, discarded COMMON and other zero assignments.
  | 615 => some ([.set .zero], .jump 616)
  -- Normal completion.
  | 616 => some ([.success], .jump 617)
  | 617 => some ([], .ret)
  | _ => none

end GlobalEffects
