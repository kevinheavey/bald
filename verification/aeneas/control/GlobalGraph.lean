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
    (0,0), (9,9), (10,529), (11,11), (13,13), (15,15), (18,18), (20,46), (21,398), (24,620),
    (36,36), (39,39), (46,46), (47,47), (49,49), (50,50), (52,52)]
  else if pc < 130 then through pc [
    (55,55), (56,56), (59,59), (61,126), (62,398), (65,620), (75,75), (76,126), (77,77),
    (79,79), (80,619), (82,82), (88,126), (90,90), (93,93), (97,126), (98,398), (102,620),
    (126,126), (129,129)]
  else if pc < 194 then through pc [
    (131,619), (132,398), (135,620), (150,619), (153,398), (157,620), (159,619), (160,398),
    (166,620), (186,186), (193,619)]
  else if pc < 270 then through pc [
    (196,196), (198,198), (200,200), (203,203), (204,211), (205,529), (211,211), (214,214),
    (215,220), (216,529), (220,220), (221,529), (225,225), (226,226), (227,227), (230,230),
    (241,398), (242,620), (267,267), (269,269)]
  else if pc < 422 then through pc [
    (380,380), (397,619), (398,398), (402,620), (412,412), (421,619)]
  else if pc < 525 then through pc [
    (425,425), (426,529), (427,427), (430,430), (432,529), (436,436), (437,529), (440,440),
    (442,442), (444,444), (445,445), (446,620), (450,618), (487,619), (488,620), (508,619),
    (509,618), (523,619), (524,526)]
  else if pc < 564 then through pc [
    (526,526), (528,528), (529,529), (530,620), (533,533), (555,555), (556,556), (561,561),
    (562,562), (563,563)]
  else through pc [
    (565,565), (566,585), (568,568), (569,573), (571,571), (573,573), (585,585), (588,619),
    (592,592), (594,594), (616,619), (618,618), (619,619), (620,620)]

def dispatch : Exit :=
  .switch (.variant "(*_4).2")
    [("bald_resolve_types::Definition::Section",9),
     ("bald_resolve_types::Definition::Common",186),
     ("bald_resolve_types::Definition::LinkerDefined",196),
     ("bald_resolve_types::Definition::Absolute",412),
     ("bald_resolve_types::Definition::WeakUndef",425),
     ("bald_resolve_types::Definition::DeferredUndef",618),
     ("bald_resolve_types::Definition::Dynamic",526),
     ("bald_resolve_types::Definition::DiscardedCommon",618)] none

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
  | 9 => some ([], flag "_32" 529 11)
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
  | 55 => some ([], flag "_96" 56 619)
  | 56 => some ([], flag "_100" 59 75)
  | 59 => some ([], attempt "_101" 126 398)
  | 75 => some ([], flag "_108" 126 77)
  | 77 => some ([], present "_18" 79 398)
  | 79 => some ([], flag "_115" 619 82)
  | 82 => some ([], flag "_120" 126 90)
  | 90 => some ([], flag "_133" 93 126)
  | 93 => some ([], attempt "_140" 126 398)
  | 126 => some ([], .switch (.value "copy _173") [("6u8",129)] (some 619))
  | 129 => some ([], attempt "_176" 619 398)
  -- COMMON reads the existing value.
  | 186 => some ([.read .common], .jump 619)
  -- Linker-defined names and header symbols.
  | 196 => some ([], flag "_531" 198 211)
  | 198 => some ([], flag "_536" 200 211)
  | 200 => some ([], flag "_538" 203 211)
  | 203 => some ([], flag "_540" 211 529)
  | 211 => some ([], flag "_547" 214 220)
  | 214 => some ([], flag "_552" 220 529)
  | 220 => some ([], flag "_559" 529 225)
  | 225 => some ([], present "_570.0" 226 267)
  | 226 => some ([], .switch (.value "copy _570.1") [("true",267),("false",227)] none)
  | 227 => some ([], .switch (.variant "(_570.0 as variant core::option::Option::Some)._0")
      [("bald_resolve_types::StrongReference::File",230)] (some 267))
  | 230 => some ([], flag "_575" 398 267)
  | 267 => some ([.read .linker], .jump 269)
  | 269 => some ([], attempt "_630" 380 398)
  | 380 => some ([.set .linker], .jump 619)
  | 398 => some ([.error], .jump 620)
  -- Absolute definition.
  | 412 => some ([.set .absolute], .jump 619)
  -- Weak undefined, including the recursive _DYNAMIC case.
  | 425 => some ([], flag "_264" 529 427)
  | 427 => some ([], flag "_269" 430 436)
  | 430 => some ([], flag "_270" 529 436)
  | 436 => some ([], flag "_277" 529 440)
  | 440 => some ([], flag "_283" 442 618)
  | 442 => some ([], flag "_288" 444 618)
  | 444 => some ([], flag "_290" 445 618)
  | 445 => some ([.redirect, .recur], .jump 620)
  -- Dynamic symbols, PLT and copy storage.
  | 526 => some ([], flag "_406" 528 533)
  | 528 => some ([], flag "_410" 529 533)
  | 529 => some ([.set .zero, .success], .jump 620)
  | 533 => some ([.set .zero], present "(*_424)" 555 619)
  | 555 => some ([.read .plt], .jump 556)
  | 556 => some ([], present "_449" 561 592)
  | 561 => some ([], flag "_461" 585 562)
  | 562 => some ([], flag "_462" 619 563)
  | 563 => some ([], flag "_463" 619 565)
  | 565 => some ([], flag "_464" 585 568)
  | 568 => some ([], flag "_467" 573 571)
  | 571 => some ([], flag "_470" 573 619)
  | 573 => some ([], flag "_472" 585 619)
  | 585 => some ([.set .plt], .jump 619)
  | 592 => some ([], present "_486" 594 619)
  | 594 => some ([.set .copy], .jump 619)
  -- Deferred undefined, discarded COMMON and other zero assignments.
  | 618 => some ([.set .zero], .jump 619)
  -- Normal completion.
  | 619 => some ([.success], .jump 620)
  | 620 => some ([], .ret)
  | _ => none

end GlobalEffects
