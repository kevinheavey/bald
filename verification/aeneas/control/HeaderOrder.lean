import Operands
import Control_bald_layout_assign_sections
import Control_bald_output_patch
import DynHeadersRust

/-! Read the arguments to the three Vec::extend calls in the LLD branch
and the four in the GNU branch. The leaves stand for initialized groups
of headers. Multiplicities, offsets, the prefix and spare entries are
kept separate from the order of these groups. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Headers
open Control_bald_output_patch Control_bald_layout_assign_sections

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

def iterator (e : Groups) : Rhs → Option (List String)
  | .use a => takeArg e a
  | .call "core::option::{impl core::iter::traits::collect::IntoIterator<T, core::option::IntoIter<T>> for core::option::Option<T>}::into_iter" [a] =>
    takeArg e a
  | .call "core::iter::traits::iterator::Iterator::chain" [a,b] => do
    return (← takeArg e a) ++ (← takeArg e b)
  | .call "bald_layout_mbind::segments" _ => some ["mbind"]
  | .other "&two-phase-mut _110" => some ["phdrs"]
  | _ => none

def leaves : Groups :=
  [("_256",["tls"]),("_193",["dynamic"]),("_187",["relro"]),("_236",["eh_frame"]),
   ("_246",["sframe"]),("_274",["stack"]),("_280",["openbsd"]),("_221",["property"]),
   ("_232",["notes"]),("_259",["exidx"]),("_267",["riscv"])]

def groups (t : Table) (lld : Bool) : Option (List String) := do
  let mut e := leaves
  let mut result := []
  for pc in List.range' (if lld then 176 else 205) 14 do
    for w in (← t.row? pc) do
      match w.value with
      | .call "alloc::vec::{impl core::iter::traits::collect::Extend<T> for alloc::vec::Vec<T>}::extend" [dst,src] =>
        guard ((← takeArg e dst) == ["phdrs"])
        result := result ++ (← takeArg e src)
      | rhs =>
        let next := e
        e := match iterator e rhs with
          | some value => (w.place,value) :: next
          | none => (w.place,[]) :: next
  return result

def order : Bool → List String
  | true => ["tls","dynamic","relro","eh_frame","sframe","stack","openbsd",
              "property","notes","exidx","riscv"]
  | false => ["dynamic","notes","tls","property","eh_frame","sframe","exidx",
               "stack","openbsd","mbind","relro"]

def group (f : Features) : String → List Nat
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
  initial f ++ (if f.lld then [] else group f "riscv") ++ List.replicate n 1 ++
  ls.flatMap (group f) ++ opt f.pgste 1879048192 ++ List.replicate f.spare 0

theorem readGroups (lld : Bool) : groups data_fn_headers lld = some (order lld) := by
  cases lld <;> decide +kernel

theorem emission (f : Features) (n : Nat) :
    (groups data_fn_headers f.lld).map (emitted f n) = some (ordered f n) := by
  rw [readGroups]
  cases h : f.lld <;>
    simp [emitted,ordered,beforeTls,afterTls,h,order,group,List.append_assoc]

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
  ⟨363,"stack",flag "_623","_622","_625","_620"⟩,
  ⟨363,"pgste",flag "_627","_626","_628","_619"⟩,
  ⟨363,"nobtcfi",flag "_630","_629","_631","_618"⟩,
  ⟨363,"wxneeded",flag "_633","_632","_634","_617"⟩,
  ⟨363,"riscv",copy64 "_600","_635","_636","_616"⟩,
  ⟨363,"tls",flag "_638","_637","_639","_615"⟩,
  ⟨364,"eh_frame",flag "_641","_640","_643","_614"⟩,
  ⟨365,"notes",.cast .u64 (.move "_645" .usize),"_644","_647","_613"⟩,
  ⟨369,"property",flag "_649","_648","_660","_612"⟩,
  ⟨370,"sframe",flag "_662","_661","_664","_611"⟩,
  ⟨370,"relro",flag "_666","_665","_667","_610"⟩,
  ⟨377,"exidx",flag "_669","_668","_678","_609"⟩,
  ⟨379,"dynamic",flag "_680","_679","_685","_608"⟩,
  ⟨380,"interp",flag "_687","_686","_689","_607"⟩,
  ⟨380,"phdr",flag "_691","_690","_692","_606"⟩]

def addends (t : Table) (prev : String) : List Step → Option (List String)
  | [] => do
    guard (writes t [(380,"_697",copy64 "(*_7.image).spare_program_headers"),
      (380,"_698",copy64 prev),
      (380,"_696",.call "core::num::{u64}::checked_add" [.move "_697" .u64,.move "_698" .u64])])
    return ["spare"]
  | x::xs => do
    guard (writes t [(x.pc,x.term,x.source),
      (x.pc,x.tmp,.binary (.add .panic) (.copy prev .u64) (.copy x.term .u64)),
      (x.pc,x.out,.use (.move x.tmp .u64))])
    return x.input :: (← addends t x.out xs)

def sumInputs (t : Table) : Option (List String) := do
  guard (writes t [(362,"_621",copy64 "_493"),
    (363,"_627",.use (.copy "(*_7.image).s390_pgste" .bool)),
    (363,"_630",.use (.copy "(*_7.image).openbsd_nobtcfi" .bool)),
    (363,"_633",.use (.copy "(*_7.image).openbsd_wxneeded" .bool)),
    (363,"_638",.use (.copy "_506" .bool)),
    (370,"_666",.use (.copy "_557" .bool)), (380,"_691",.use (.copy "_594" .bool))])
  return "mbind" :: (← addends t "_621" steps)

def contribution (f : Features) : String → Nat
  | "pgste" => bit f.pgste
  | "nobtcfi" => bit f.nobtcfi
  | "wxneeded" => bit f.wxneeded
  | "phdr" => bit (advertise f)
  | "interp" => bit (interpreter f)
  | "spare" => f.spare
  | k => (group f k).length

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
