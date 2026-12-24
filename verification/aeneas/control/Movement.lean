import Decision
import LinkAdoptionMir
import Control_bald_elf_replace_moves

open Aeneas.Control Observe LinkAdoption.Mir Control_bald_elf_replace_moves

-- Bits correspond to the arguments of request, starting with rounds == 3.
private def requests : IO Unit := do
  require fn_initial [(2, "Default for u8}::default"), (3, "rounds: move _3")]
  require fn_request [(0, "copy _1.rounds"), (0, "== const 3u8"), (7, "copy _4"),
    (9, "!= read bald_elf_types::EM_X86_64"), (12, ".pie"), (15, "::is_some"),
    (19, "::contains"), (22, "closure#1"), (25, "::all"), (36, "::any"),
    (41, "::extend"), (46, "copy _1.rounds panic.+ const 1u8"), (46, "_1.rounds = move _101")]
  decisions "include" fn_request 10
    (fun b => [(0, bit (b 0)), (4, arm (b 1) "Promote" "Addresses"), (7, bit (b 2)),
        (9, bit (!b 3)), (12, bit (b 4)), (16, bit (b 5)), (20, bit (b 6)),
        (23, bit (b 7)), (26, bit (b 8)), (37, bit (b 9))])
    (fun b => request (if b 0 then 3 else 2) (b 1) (b 2) (b 3) (b 4) (b 5)
      (b 6) (b 7) (b 8) (b 9))
    [(2, "Result::Err", .rounds), (83, "Result::Err", .promotion),
     (39, "Result::Err", .required), (42, "::dependents", .lookup)]
    { stop := [42] } [0, 4, 7, 9, 12, 16, 20, 23, 26, 37]
  for n in [:3] do
    decisions "round increment" fn_request 1 (fun b => [(44, residual (b 0))])
      (fun b => finish n (b 0))
      [(46, "Result::Ok", some (n+1)), (50, "::from_residual", none)]
      { entry := 43 } [44]

private def limits : IO Unit := do
  require fn_bytes [(2, "::weigher"), (6, "::map<"), (7, "::sum<"), (9, "copy _14"), (11, "::replace_sooner_bytes"), (12, "move _26 > move _28")]
  decisions "byte limit" fn_bytes 1 (fun b => [(12, bit (b 0))])
    (fun b => tooLarge (if b 0 then 2 else 1) 1)
    [(18, "Result::Err", true), (24, "Result::Ok", false)] {} [12]
  require fn_dependents [(21, "::replace_sooner_objects"), (22, "move _56 > move _57"),
    (37, "::sooner_bytes"), (43, "::next"), (53, "::adopt")]
  -- The two production thresholds are proved separately for every image
  -- size. Exercise equality and strict excess at the caller's comparisons.
  for rust in [false, true] do
    let image := 2^32
    decisions "dependent budget" fn_dependents 3
      (fun b => [(6, residual (b 0)), (22, bit (b 1)), (39, residual (b 2))])
      (fun b => budget (b 0) (objects image rust + (b 1).toNat)
        (bytes image rust + (b 2).toNat) image rust)
      [(105, "::from_residual", .unreadable), (28, "Result::Err", .objects),
       (86, "::from_residual", .bytes), (43, "::next", .iterate)]
      { stop := [43] } [6, 22, 39]
  decisions "adoption loop" fn_dependents 2
    (fun b => [(44, arm (b 0) "Some" "None"), (55, residual (b 1))])
    (fun b => loop (b 0) (b 1))
    [(56, "Continue", .again), (60, "::from_residual", .error), (48, "Result::Ok", .done)]
    { entry := 43, iteration := true } [44, 55]

private def adoption : IO Unit := do
  require fn_limit [(0, "const 2048usize")]
  require fn_adopt [(4, "::is_some_and"), (8, "ET_REL"), (9, "::ne"),
    (21, "::index_mut"), (53, "::parse_in"), (67, "::push"), (68, "::len"),
    (69, "move _99 > read bald_elf_replace_moves::MOST_OBJECTS")]
  decisions "adopt" fn_adopt 6
    (fun b => [(5, bit (b 0)), (10, bit (!b 1)), (12, arm (b 2) "Some" "*"),
      (18, residual (b 3)), (60, residual (b 3)), (55, residual (b 4)), (69, bit (b 5))])
    (fun b => action (b 0) (b 1) (b 2) (b 3) (b 4) (2048 + (b 5).toNat))
    [(6, "Result::Ok", .skip), (11, "Result::Ok", .skip), (32, "::from_residual", .error),
     (26, "Result::Ok", .replace), (105, "::from_residual", .error), (90, "::from_residual", .error),
     (74, "Result::Err", .error), (78, "Result::Ok", .append)]
    {} [5, 10, 12, 18, 55, 60, 69]

def main : IO Unit := do
  requests
  limits
  adoption
  IO.println "Checked movement requests, budgets and adoption against Aeneas."
