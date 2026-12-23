import Operands
import Control_bald_layout_assign_sections
import Control_bald_output_program_headers
import DynHeadersRust

/-! Read the row that each call in segment_rows adds to the table, first
to last. The leaves are the functions that build one row or one kind of row.
How many rows each adds and what they hold is kept separate from their order. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Headers
open Control_bald_output_program_headers Control_bald_layout_assign_sections

namespace HeaderOrder

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

abbrev Groups := List (String × List String)

def takeArg (e : Groups) : Arg → Option (List String)
  | .copy p _ | .move p _ => do
    let vs ← e.lookup p
    guard (!vs.isEmpty)
    return vs
  | _ => none

/-- A function that builds the one row it is named after. -/
def row : String → Option String
  | "bald_output_program_headers::table_row" => some "phdr"
  | "bald_output_program_headers::interp_row" => some "interp"
  | "bald_output_program_headers::dynamic_row" => some "dynamic"
  | "bald_output_program_headers::property_row" => some "property"
  | "bald_output_program_headers::eh_frame_row" => some "eh_frame"
  | "bald_output_program_headers::sframe_row" => some "sframe"
  | "bald_output_program_headers::tls_row" => some "tls"
  | "bald_output_program_headers::relro_row" => some "relro"
  | "bald_output_program_headers::exidx_row" => some "exidx"
  | _ => none

/-- A function that adds every row of its kind. -/
def kind : String → Option String
  | "bald_output_program_headers::push_riscv" => some "riscv"
  | "bald_output_program_headers::push_loads" => some "load"
  | "bald_output_program_headers::push_stack" => some "stack"
  | "bald_output_program_headers::push_openbsd" => some "openbsd"
  | "bald_output_program_headers::push_notes" => some "notes"
  | "bald_output_program_headers::push_mbind" => some "mbind"
  | _ => none

/-- What `?` yields when the row function succeeds. -/
def passed (p : String) := "(" ++ p ++ " as variant core::ops::control_flow::ControlFlow::Continue)._0"

def value (e : Groups) : Rhs → Option (List String)
  | .use a => takeArg e a
  | .other "&two-phase-mut (*_12)" => some ["rows"]
  | .other "&(*_1)" => some ["layout"]
  | .call "core::result::{impl core::ops::try_trait::Try for core::result::Result<T, E>}::branch" [a] =>
    takeArg e a
  | .call name [a] => do
    guard ((← takeArg e a) == ["layout"])
    return [← row name]
  | _ => none

/-- The blocks of the two linkers' paths that lead to a complete table. -/
def path (lld : Bool) : List Nat :=
  List.range' 6 11 ++ (if lld then [] else [17,18]) ++ List.range' 19 18 ++
    if lld then List.range' 37 15 else List.range' 52 15

def groups (t : Table) (lld : Bool) : Option (List String) := do
  let mut e : Groups := []
  let mut result := []
  for pc in path lld do
    for w in (← t.row? pc) do
      match w.value with
      | .call "bald_output_program_headers::push" [dst,layout,src] =>
        guard ((← takeArg e dst) == ["rows"] && (← takeArg e layout) == ["layout"])
        result := result ++ (← takeArg e src)
      | .call name [dst,layout] =>
        guard ((← takeArg e dst) == ["rows"] && (← takeArg e layout) == ["layout"])
        result := result ++ [← kind name]
      | rhs =>
        let v := (value e rhs).getD []
        e := (w.place,v) :: (passed w.place,v) :: e
  return result

def order : Bool → List String
  | true => ["phdr","interp","load","tls","dynamic","relro","eh_frame","sframe","stack","openbsd",
              "property","notes","exidx","riscv"]
  | false => ["phdr","interp","riscv","load","dynamic","notes","tls","property","eh_frame","sframe",
               "exidx","stack","openbsd","mbind","relro"]

def group (f : Features) (n : Nat) : String → List Nat
  | "phdr" => opt (advertise f) 6
  | "interp" => opt (interpreter f) 3
  | "load" => List.replicate n 1
  | "tls" => opt f.tls 7
  | "dynamic" => opt f.dynamic 2
  | "relro" => opt f.relro 1685382482
  | "eh_frame" => opt f.eh_frame 1685382480
  | "sframe" => opt f.sframe 1685382484
  | "stack" => opt f.stack 1685382481
  | "openbsd" => opt f.nobtcfi 1705237480 ++ opt f.wxneeded 1705237479
  | "property" => opt f.property 1685382483
  | "notes" => List.replicate f.notes 4
  | "exidx" => opt f.exidx 1879048193
  | "riscv" => List.replicate f.riscv 1879048195
  | "mbind" => f.mbind
  | _ => []

def emitted (f : Features) (n : Nat) (ls : List String) :=
  ls.flatMap (group f n) ++ opt f.pgste 1879048192 ++ List.replicate f.spare 0

theorem readGroups (lld : Bool) : groups data_fn_rows lld = some (order lld) := by
  cases lld <;> decide +kernel

theorem emission (f : Features) (n : Nat) :
    (groups data_fn_rows f.lld).map (emitted f n) = some (ordered f n) := by
  rw [readGroups]
  cases h : f.lld <;>
    simp [emitted,ordered,beforeTls,afterTls,initial,h,order,group,List.append_assoc]

/- The addends come from the successful reservation path. The contents
of each group are inputs, including the result of the visibility tests. -/
structure Step where
  pc : Nat
  input : String
  source : Rhs
  term : String
  tmp : String
  out : String

def flag (p : String) := Rhs.cast .u64 (.move p .bool)
def copy64 (p : String) := Rhs.use (.copy p .u64)

def steps : List Step := [
  ⟨363,"stack",flag "_625","_624","_627","_622"⟩,
  ⟨363,"pgste",flag "_629","_628","_630","_621"⟩,
  ⟨363,"nobtcfi",flag "_632","_631","_633","_620"⟩,
  ⟨363,"wxneeded",flag "_635","_634","_636","_619"⟩,
  ⟨363,"riscv",copy64 "_602","_637","_638","_618"⟩,
  ⟨363,"tls",flag "_640","_639","_641","_617"⟩,
  ⟨364,"eh_frame",flag "_643","_642","_645","_616"⟩,
  ⟨365,"notes",.cast .u64 (.move "_647" .usize),"_646","_649","_615"⟩,
  ⟨369,"property",flag "_651","_650","_662","_614"⟩,
  ⟨370,"sframe",flag "_664","_663","_666","_613"⟩,
  ⟨370,"relro",flag "_668","_667","_669","_612"⟩,
  ⟨377,"exidx",flag "_671","_670","_680","_611"⟩,
  ⟨379,"dynamic",flag "_682","_681","_687","_610"⟩,
  ⟨380,"interp",flag "_689","_688","_691","_609"⟩,
  ⟨380,"phdr",flag "_693","_692","_694","_608"⟩]

def addends (t : Table) (prev : String) : List Step → Option (List String)
  | [] => do
    guard (writes t [(380,"_699",copy64 "(*_7.image).spare_program_headers"),
      (380,"_700",copy64 prev),
      (380,"_698",.call "core::num::{u64}::checked_add" [.move "_699" .u64,.move "_700" .u64])])
    return ["spare"]
  | x::xs => do
    guard (writes t [(x.pc,x.term,x.source),
      (x.pc,x.tmp,.binary (.add .panic) (.copy prev .u64) (.copy x.term .u64)),
      (x.pc,x.out,.use (.move x.tmp .u64))])
    return x.input :: (← addends t x.out xs)

def sumInputs (t : Table) : Option (List String) := do
  guard (writes t [(362,"_623",copy64 "_495"),
    (363,"_629",.use (.copy "(*_7.image).s390_pgste" .bool)),
    (363,"_632",.use (.copy "(*_7.image).openbsd_nobtcfi" .bool)),
    (363,"_635",.use (.copy "(*_7.image).openbsd_wxneeded" .bool)),
    (363,"_640",.use (.copy "_508" .bool)),
    (370,"_668",.use (.copy "_559" .bool)), (380,"_693",.use (.copy "_596" .bool))])
  return "mbind" :: (← addends t "_623" steps)

def contribution (f : Features) : String → Nat
  | "pgste" => bit f.pgste
  | "nobtcfi" => bit f.nobtcfi
  | "wxneeded" => bit f.wxneeded
  | "phdr" => bit (advertise f)
  | "interp" => bit (interpreter f)
  | "spare" => f.spare
  | k => (group f 0 k).length

theorem inputs : sumInputs data_fn_prepare = some
    ["mbind","stack","pgste","nobtcfi","wxneeded","riscv","tls","eh_frame",
     "notes","property","sframe","relro","exidx","dynamic","interp","phdr","spare"] := by
  decide +kernel

theorem reservation (f : Features) (n : Nat) :
    (sumInputs data_fn_prepare).map (fun ks =>
      ks.foldl (fun acc k => acc + contribution f k) 0 + n) = some (count f n) := by
  rw [inputs]
  simp [contribution, group, count, opt]

end HeaderOrder
