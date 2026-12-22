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
  ⟨355,"stack",flag "_610","_609","_612","_607"⟩,
  ⟨355,"pgste",flag "_614","_613","_615","_606"⟩,
  ⟨355,"nobtcfi",flag "_617","_616","_618","_605"⟩,
  ⟨355,"wxneeded",flag "_620","_619","_621","_604"⟩,
  ⟨355,"riscv",copy64 "_587","_622","_623","_603"⟩,
  ⟨355,"tls",flag "_625","_624","_626","_602"⟩,
  ⟨356,"eh_frame",flag "_628","_627","_630","_601"⟩,
  ⟨357,"notes",.cast .u64 (.move "_632" .usize),"_631","_634","_600"⟩,
  ⟨361,"property",flag "_636","_635","_647","_599"⟩,
  ⟨362,"sframe",flag "_649","_648","_651","_598"⟩,
  ⟨362,"relro",flag "_653","_652","_654","_597"⟩,
  ⟨369,"exidx",flag "_656","_655","_665","_596"⟩,
  ⟨371,"dynamic",flag "_667","_666","_672","_595"⟩,
  ⟨372,"interp",flag "_674","_673","_676","_594"⟩,
  ⟨372,"phdr",flag "_678","_677","_679","_593"⟩]

def addends (t : Table) (prev : String) : List Step → Option (List String)
  | [] => do
    guard (writes t [(372,"_684",copy64 "(*_7.image).spare_program_headers"),
      (372,"_685",copy64 prev),
      (372,"_683",.call "core::num::{u64}::checked_add" [.move "_684" .u64,.move "_685" .u64])])
    return ["spare"]
  | x::xs => do
    guard (writes t [(x.pc,x.term,x.source),
      (x.pc,x.tmp,.binary (.add .panic) (.copy prev .u64) (.copy x.term .u64)),
      (x.pc,x.out,.use (.move x.tmp .u64))])
    return x.input :: (← addends t x.out xs)

def sumInputs (t : Table) : Option (List String) := do
  guard (writes t [(354,"_608",copy64 "_488"),
    (355,"_614",.use (.copy "(*_7.image).s390_pgste" .bool)),
    (355,"_617",.use (.copy "(*_7.image).openbsd_nobtcfi" .bool)),
    (355,"_620",.use (.copy "(*_7.image).openbsd_wxneeded" .bool)),
    (355,"_625",.use (.copy "_501" .bool)),
    (362,"_653",.use (.copy "_544" .bool)), (372,"_678",.use (.copy "_581" .bool))])
  return "mbind" :: (← addends t "_608" steps)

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
