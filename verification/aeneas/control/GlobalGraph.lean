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
  if pc < 90 then through pc [
    (0,0), (8,8), (9,9), (11,11), (13,13), (16,16), (18,43), (19,50), (30,195), (33,33), (36,36),
    (43,43), (47,47), (49,49), (50,50), (61,195), (62,49), (63,195), (64,50), (79,195), (80,80),
    (81,81), (84,49), (87,87), (88,9), (89,90)]
  else if pc < 158 then through pc [
    (90,90), (101,50), (108,195), (110,110), (112,112), (117,117), (120,49), (121,50), (133,195), (135,135),
    (138,49), (142,142), (143,9), (144,144), (147,147), (149,9), (153,153), (154,9), (157,157)]
  else through pc [
    (159,159), (161,161), (162,162), (163,195), (167,167), (170,49), (171,195), (172,172), (175,49),
    (178,178), (180,180), (181,9), (184,184), (185,185), (186,186), (189,49), (192,195), (193,9),
    (195,195)]

def dispatch : Exit :=
  .switch (.variant "(*_4).2")
    [("bald_resolve_types::Definition::Section",8),
     ("bald_resolve_types::Definition::Common",80),
     ("bald_resolve_types::Definition::LinkerDefined",87),
     ("bald_resolve_types::Definition::Absolute",135),
     ("bald_resolve_types::Definition::WeakUndef",142),
     ("bald_resolve_types::Definition::DeferredUndef",172),
     ("bald_resolve_types::Definition::Dynamic",178),
     ("bald_resolve_types::Definition::DiscardedCommon",9)] none

def flag (place : String) (yes no : Nat) : Exit :=
  .switch (.value ("move " ++ place)) [("true",yes),("false",no)] none

def present (place : String) (yes no : Nat) : Exit :=
  .switch (.variant place) [("core::option::Option::Some",yes)] (some no)

def attempt (place : String) (yes no : Nat) : Exit :=
  .switch (.variant place)
    [("core::ops::control_flow::ControlFlow::Continue",yes),("core::ops::control_flow::ControlFlow::Break",no)] none

/-- Whether a symbol table row is wanted does not change the outcome, except
that the row of an input section can fail. -/
def graph : Machine Event
  | 0 => some ([], dispatch)
  -- Section and its optional output record.
  | 8 => some ([], flag "_29" 9 11)
  | 11 => some ([], present "_34" 13 33)
  | 13 => some ([.read .frame], .jump 16)
  | 16 => some ([], attempt "_37" 43 50)
  | 33 => some ([.read .section], .jump 36)
  | 36 => some ([], attempt "_48" 43 50)
  | 43 => some ([.set .computed], flag "_80" 47 49)
  | 47 => some ([], attempt "_86" 49 50)
  -- COMMON reads the existing value.
  | 80 => some ([.read .common], .jump 81)
  | 81 => some ([], flag "_104" 49 49)
  -- Linker-defined names.
  | 87 => some ([], flag "_207" 9 90)
  | 90 => some ([], present "_213" 50 110)
  | 110 => some ([.read .linker], .jump 112)
  | 112 => some ([], attempt "_240" 117 50)
  | 117 => some ([.set .linker], flag "_259" 49 49)
  -- Absolute definition.
  | 135 => some ([.set .absolute], flag "_117" 49 49)
  -- Weak undefined, including the recursive _DYNAMIC case.
  | 142 => some ([], flag "_129" 9 144)
  | 144 => some ([], flag "_134" 147 153)
  | 147 => some ([], flag "_135" 9 153)
  | 153 => some ([], flag "_142" 9 157)
  | 157 => some ([], flag "_148" 159 167)
  | 159 => some ([], flag "_153" 161 167)
  | 161 => some ([], flag "_155" 162 167)
  | 162 => some ([.redirect, .recur], .jump 195)
  | 167 => some ([.set .zero], flag "_163" 49 49)
  -- Deferred undefined.
  | 172 => some ([.set .zero], flag "_169" 49 49)
  -- Symbols of shared objects.
  | 178 => some ([], flag "_179" 180 184)
  | 180 => some ([], flag "_183" 9 184)
  | 184 => some ([.set .zero], .jump 185)
  | 185 => some ([.read .dynamic], .jump 186)
  | 186 => some ([.set .dynamic], flag "_196" 49 49)
  -- Shared endings. Discarded COMMON starts at the first.
  | 9 => some ([.set .zero, .success], .jump 195)
  | 49 => some ([.success], .jump 195)
  | 50 => some ([.error], .jump 195)
  | 195 => some ([], .ret)
  | _ => none

end GlobalEffects
