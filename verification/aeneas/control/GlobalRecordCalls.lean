import GlobalRecordMode

/-! Check the mutable slices, the four resolver calls and the
subdivision request. Captures are checked against their closure
implementations. The const generic occurs on the call operation. -/
open Aeneas.Control Aeneas.Control.Boolean Aeneas.Control.Data
open Control_bald_layout_assign
namespace GlobalRecords.Mode
set_option maxRecDepth 16384
set_option maxHeartbeats 6500000

private def reaches (lo hi : Nat) (keep : List String) (g : Graph) : Bool :=
  (List.range' lo (hi-lo)).all fun pc => Id.run do
    let some row := g.writes.row? pc | return false
    if row.any (fun w => keep.contains w.place) then return false
    let forward := fun n => pc < n && n ≤ hi
    match g.edge? pc with
    | some (.jump n) => return forward n
    | some (.branch _ t f) => return forward t && forward f
    | _ => return false

def context := "bald_layout_assign_values::{bald_layout_assign_values::GlobalResolveContext<'a, 'link>}::"

def source (g : Graph) :=
  Observe.writes g.writes [
    (0,"_12",.use (.copy "_2.objects.0" .other)),
    (8,"_24",.use (.move "_26.symbols" .other)),
    (275,"_505",.other "&(*_12) with_metadata(read _12.metadata)"),
    (275,"_507",.other "&_23"),(275,"_506",.other "&(*_507)"),
    (275,"_509",.other "&_24"),(275,"_508",.other "&(*_509)"),
    (275,"_511",.other "&_282"),(275,"_510",.other "&(*_511)"),
    (281,"_543",.other "&_9"),(281,"_542",.other "&(*_543)"),(281,"_544",.other "&(*_3)"),
    (281,"_504",.call (context ++ "new") [.move "_505" .other,.move "_506" .other,
      .move "_508" .other,.move "_510" .other,.move "_512" .other,.move "_542" .other,.move "_544" .other]),
    (349,"_615",.other "&(*_3).globals"),(349,"_614",vectorLength "_615")] &&
  reaches 329 350 ["_556","_568","_578","_504","_282","_282.12"] g

private def literal (t : Table) (pc : Nat) : Option Nat := do
  let .use (.int .usize (.ofNat n)) ← at? t pc "_578" | none
  return n

def sizes (g : Graph) : Option (Expr × Nat × Nat × Nat) := do
  let t := g.writes
  guard (Observe.writes t [
    (323,"_583",.other "&(*_3).globals"),(323,"_582",vectorLength "_583"),
    (324,"_584",.call "rayon_core::current_num_threads" []),
    (325,"_581",.binary (.div .panic) (.move "_582" .usize) (.move "_584" .usize))])
  let .binary .ge (.move "_581" .usize) (.int .usize (.ofNat n)) ← at? t 325 "_580" | none
  let condition ← project g {
    entry := 322, inputs := [("_556",.input "relax")]
    external := fun pc w => if pc == 325 && w.place == "_580" then some (.input "enough") else none
    stop := fun pc => if pc == 326 then some (.value true) else
      if pc == 328 then some (.value false) else none }
  guard (reaches 326 329 [] g && g.edge? 326 == some (.jump 329) && g.edge? 328 == some (.jump 329))
  return (condition,n,← literal t 326,← literal t 328)

def batchSize : Expr := .branch (.input "relax")
  (.branch (.input "enough") (.const true) (.const false)) (.const false)

private def temporary (base i : Nat) := "_" ++ toString (base+i)
private def slice (p : String) (mutable : Bool := true) :=
  Rhs.other ((if mutable then "&mut " else "&") ++ "(*" ++ p ++ ") with_metadata(read " ++ p ++ ".metadata)")

private def made (t : Table) (pc : Nat) (place ty : String) (args : List Arg) :=
  match at? t pc place with
  | some (.construct name none inputs) => name.startsWith (ty ++ "<") && inputs == args
  | _ => false

private def stem (n : Nat) := "bald_layout_assign::assign_addresses::{closure#" ++ toString n ++ "}"

private def signature (closure count : Nat) (result : String) :=
  let lifetime := fun i => "'_" ++ toString i
  let args := (List.range' 1 count).map lifetime
  "bald_layout_assign::assign_addresses::{impl core::ops::function::Fn<(usize, (&" ++
    lifetime (count+1) ++ " mut bald_resolve_types::Global<'_4>, &" ++
    lifetime (count+2) ++ " mut bald_input_types::SymbolValue)), core::result::Result<core::option::Option<" ++
    result ++ ">, anyhow::Error>> for " ++ stem closure ++ "<'link, " ++ String.intercalate ", " args ++ ">}::call"

private def implements (i closure : Nat) :=
  let name := Control_bald_layout_assign.programs[i]?.map Prod.fst
  match i with
  | 1 => name == some (signature closure 22 "bald_layout_assign_values::FastGlobalOut<'_5>")
  | 2 => name == some (signature closure 10 "bald_layout_assign_values::GlobalOut<'_5>")
  | 3 => name == some (signature closure 7 "()")
  | _ => false

def collectAt (g : Graph) (start base closure implIndex : Nat) (captures : List String) :=
  let t := g.writes
  let k := temporary base
  let pc := start + 3
  let hint := 17 + captures.length
  let globals := "alloc::vec::{impl core::ops::deref::DerefMut<[T]> for alloc::vec::Vec<T>}::deref_mut"
  let swept := "alloc::vec::{impl core::ops::deref::Deref<[T]> for alloc::vec::Vec<T>}::deref"
  (List.range 4).all (fun i => g.edge? (start+i) == some (.jump (start+i+1))) &&
  Observe.writes t [
    (start,k 1,.other "&(*_1)"),(start,k 6,.other "&mut (*_3).globals"),
    (start,k 5,.other ("&mut (*" ++ k 6 ++ ")")),(start,k 4,.call globals [.move (k 5) .other]),
    (start+1,k 3,slice (k 4)),(start+1,k 9,.other "&two-phase-mut (*_3).values"),
    (start+1,k 10,.use (.copy "_614" .usize)),
    (start+1,k 8,.call "bald_resolve_types::{bald_resolve_types::GlobalValues}::all_mut"
      [.move (k 9) .other,.move (k 10) .usize]),
    (start+2,k 7,slice (k 8)),(start+2,k 14,.other "&(*_3).gc_dead_globals"),
    (start+2,k 13,.other ("&(*" ++ k 14 ++ ")")),(start+2,k 12,.call swept [.move (k 13) .other]),
    (pc,k 11,slice (k 12) false),(pc,k 15,.use (.copy "_578" .usize)),
    (pc,k (hint+1),.other "&_504"),
    (pc,k 0,.call "bald_layout_assign_symbols::collect_global_records"
      [.move (k 1) .other,.move (k 2) .other,.move (k 11) .other,.move (k 15) .usize,
        .move (k 16) .other,.move (k hint) .other])] &&
  made t (start+2) (k 2) "()" [.move (k 3) .other,.move (k 7) .other] &&
  captures.zipIdx.all (fun (v,i) => at? t pc (k (17+i)) == some (.other ("&" ++ v))) &&
  made t pc (k 16) (stem closure) (captures.zipIdx.map (fun (_,i) => Arg.move (k (17+i)) .other)) &&
  made t pc (k hint) (stem (closure+1)) [.move (k (hint+1)) .other] && implements implIndex closure

def directCall (g : Graph) := collectAt g 352 621 23 1 ["_556","_504","_592","_608"]
def generalCall (g : Graph) := collectAt g 374 649 25 2 ["_504","_592"]
def quietCall (g : Graph) := collectAt g 398 675 27 3 ["_504"]

private def pair (t : Table) :=
  Observe.writes t [(0,"_3",.use (.move "_2.0" .usize)),(0,"_4",.use (.move "_2.1" .other))]

private def borrow (t : Table) :=
  pair t && Observe.writes t [(0,"_5",.use (.move "_4.0" .other)),(0,"_6",.use (.move "_4.1" .other))]

private def resolve (t : Table) (pc base : Nat) (fast : Bool) :=
  let k := temporary base
  Observe.writes t [
    (pc,k 0,.other (if fast then "&(*(*_1)._1)" else "&(*(*_1)._0)")),
    (pc,k 1,.use (.copy "_3" .usize)),(pc,k 3,.other "&mut (*_5)"),(pc,k 4,.other "&mut (*_6)"),
    (pc,"_9",.call (context ++ (if fast then "resolve_fast" else "resolve_general"))
      [.move (k 0) .other,.move (k 1) .usize,.move (k 2) .other])] &&
  made t pc (k 2) "()" [.move (k 3) .other,.move (k 4) .other]

private def variant (p : Program) (pc : Nat) (ending : String) :=
  match p[pc]?.join.bind (·.ops.getLast?) with
  | some (.call "_9" invocation) => invocation.endsWith ending
  | _ => false

def direct (p : Program) (t : Table) :=
  borrow t && Observe.writes t [(0,"_10",.use (.copy "(*(*_1)._0)" .bool))] &&
  p[0]?.join.map (·.exit) == some (.switch (.value "move _10") [("true",1),("false",3)] none) &&
  resolve t 1 11 true && variant p 1 ", true>(move _11, move _12, move _13)" &&
  resolve t 3 16 true && variant p 3 ", false>(move _16, move _17, move _18)"

def general (t : Table) := borrow t && resolve t 0 10 false

def quiet (t : Table) :=
  pair t && Observe.writes t [
    (0,"_6",.other "&(*(*_1)._0)"),(0,"_7",.use (.copy "_3" .usize)),
    (0,"_8",.use (.move "_4" .other)),
    (0,"_5",.call (context ++ "resolve_general") [.move "_6" .other,.move "_7" .usize,.move "_8" .other])]

theorem shared : source bool_fn_assign = true := by decide +kernel
theorem widths : sizes bool_fn_assign = some (batchSize,128,128,1) := by decide +kernel
theorem fast_inputs : directCall bool_fn_assign = true := by decide +kernel
theorem general_inputs : generalCall bool_fn_assign = true := by decide +kernel
theorem quiet_inputs : quietCall bool_fn_assign = true := by decide +kernel
theorem fast_args : direct fn_fast data_fn_fast = true := by decide +kernel
theorem general_args : general data_fn_general = true := by decide +kernel
theorem quiet_args : quiet data_fn_quiet = true := by decide +kernel

end GlobalRecords.Mode
