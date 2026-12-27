import Decision
import Operands
import DynArchiveMir
import Control_bald_resolve_group_growing
import Control_bald_resolve_scan_order
import Control_bald_resolve_extract_drain
import Control_bald_resolve_extract_queue

/-! GNU group growth, archive visits and the serial selection store. These
path checks complement the functional proofs of the byte updates, key,
visit and sweep. Reversing any tested switch must change an observation. -/
open Observe Aeneas.Control.Data Relr.Dynamic.Archive
open Control_bald_resolve_group_growing Control_bald_resolve_scan_order
open Control_bald_resolve_extract_drain Control_bald_resolve_extract_queue

namespace ArchivePaths
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

private def reference (k : Mir.Ref) (f : Nat) : IO Unit := do
  let (next, grew) := Mir.note f k
  let common := (f ||| 8) &&& 239
  let strong := ((if k == .common then common else f) ||| 1) &&& 251
  let unseen := f &&& 1 == 0
  check "reference" fn_refer [[(next,grew)]]
    [(6,"const false",(f,false)),(12,"::WEAK_ONLY",(strong,false)),
     (27,"const true",(strong,true)),
     (31,"const false",((if k == .common then common else
        if k == .weak && unseen then f ||| 5 else f),false))] []
    {choices := [[(0,bit (f &&& 2 != 0)),(3,bit (k != .common)),(4,bit (f &&& 16 != 0)),
       (10,bit (k == .common)),(11,bit (f &&& 16 != 0)),(16,bit (k == .weak)),
       (17,bit unseen),(21,bit unseen),(24,bit (k == .strong)),(25,bit (f &&& 4 != 0))]]}

def growth : IO Unit := do
  require fn_weak [(0,"::Weak")]
  require Control_bald_resolve_group_growing.fn_common [(0,"::Common")]
  require fn_otherCommon [(0,"::Common")]
  require fn_strong [(0,"::Strong")]
  require fn_refer [(0,"::DEFINED"),(4,"::WEAK_DEFINED"),(11,"::COMMON"),(12,"::SEEN"),
    (17,"::SEEN"),(18,"::WEAK_ONLY"),(21,"::SEEN"),(25,"::WEAK_ONLY")]
  for f in [:32] do
    for k in [Mir.Ref.strong,.common,.weak] do reference k f
  -- Record the writes themselves. Distinguish changes even when the incoming
  -- bits already have the value being written.
  sequences "reference updates" fn_refer 7
    (fun b => [(0,bit (b 0)),(3,bit (!b 1)),(4,bit (b 2)),(10,bit (b 1)),(11,bit (b 2)),
               (16,bit (b 3)),(17,bit (b 4)),(21,bit (b 4)),(24,bit (b 5)),(25,bit (b 6))])
    (fun b =>
      if b 0 || (!b 1 && b 2) then []
      else (if b 1 then ["common"] else []) ++
        if b 1 && b 2 then ["promote"]
        else if b 3 then (if b 4 then ["weak"] else [])
        else if b 4 || (b 5 && b 6) then ["grow"] else [])
    [(11,"::COMMON","common"),(12,"::SEEN","promote"),(18,"::WEAK_ONLY","weak"),
     (27,"::SEEN","grow")] {} [0,3,4,10,11,16,17,21,24,25]
  sequences "definition updates" fn_define 2 (fun b => [(0,bit (b 0)),(1,bit (b 1))])
    (fun b => if b 0 then (if b 1 then ["weak"] else []) else ["define"])
    [(2,"::WEAK_DEFINED","weak"),(5,"::DEFINED","define")] {} [0,1]
  require fn_allows [(9,"::note"),(12,"::insert"),(19,"::group_pass"),(20,"const 0u32"),(22,"const 1u32")]
  sequences "record growth" fn_allows 1 (fun b => [(10,bit (b 0))])
    (fun b => if b 0 then [true] else []) [(12,"::insert",true)] {entry := 9,stop := [15]} [10]
  decisions "group pass" fn_allows 1 (fun b => [(20,bit (b 0))])
    (fun b => Mir.allows (if b 0 then 0 else 1) false)
    [(21,"const true",true),(22,"::contains",false)] {entry := 19} [20]

def order : IO Unit := do
  decisions "archive key" fn_key 5
    (fun b => [(0,bit (b 0)),(4,bit (b 1)),(5,bit (b 2)),(9,bit (b 3)),(14,bit (b 4))])
    (fun b => Mir.classOf (b 0) (if b 1 then 1 else if b 4 then 2 else 0)
      1 (if b 2 then 1 else 0) 1 (if b 3 then 1 else 0) 1)
    [(1,"const 0u8",0),(11,"const 0u8",0),(12,"const 1u8",1),
     (15,"const 2u8",2),(16,"const 3u8",3)] {} [0,4,5,9,14]
  let sites : List (Site String) := [(4,"copy _3","Less"),(5,".pass","Equal"),(7,"const 0u32","Greater")]
  for (a,b) in [("Less","Equal"),("Equal","Greater"),("Greater","Less")] do
    rejectExchange fn_visit 3 a b [[a]] sites {entry := 3,choices := [[(3,a)]]}
  require fn_sweep [(0,"::next_visit"),(1,"::eq")]
  decisions "map sweep" fn_sweep 1 (fun b => [(2,bit (b 0))]) (· 0)
    [(3," < ",true),(5,"const 0u32",false)] {entry := 2} [2]

-- In serial_step, position + 16 uses _24 only in the checked build.
-- The wrapping add writes _22 directly. Mutations keep the original profile.
private def ahead := Rhs.binary (.add .wrap) (.move "_23" .usize) (.int .usize 16)

private def wrapping := at? data_fn_serial 2 "_22" == some ahead

private def slot (n : Nat) := "_" ++ toString (if wrapping then n - 1 else n)

private def prefetch : List Definition :=
  if wrapping then [(2,"_22",ahead)] else [
    (2,"_24",.binary (.add .panic) (.copy "_23" .usize) (.int .usize 16)),
    (2,"_22",.use (.move "_24" .usize))]

private def live := "(*_8)[copy " ++ slot 80 ++ "]"

def selects (t : Table) := writes t (prefetch ++ [
  (2,"_23",.use (.copy "_9" .usize)),
  (2,"_18",.call "core::slice::{[T]}::get" [.move "_19" .other,.move "_22" .usize]),
  (36,slot 71,.use (.copy ("(" ++ slot 33 ++ " as variant core::option::Option::Some)._0") .usize)),
  (36,slot 72,.not (.constant "const LLD")), (36,slot 73,.use (.copy (slot 72) .bool)),
  (37,slot 79,.use (.copy (slot 71) .usize)),
  (37,slot 74,.call "bald_resolve_extract_chosen::{bald_resolve_extract_chosen::Chosen<'tracking>}::admits"
    [.move (slot 75) .other,.move (slot 76) .other,.move (slot 77) .other,.move (slot 79) .usize]),
  (41,slot 80,.use (.copy (slot 71) .usize)), (41,live,.use (.bool true))])

/-- A queue entry offers its member, and an upgrade keeps only a member that is not extracted. -/
def offers (t : Table) := writes t [
  (3,"_10",.use (.copy "(*_1).member" .other)),
  (6,"_15",.use (.copy "_7" .usize)), (6,"_14",.use (.copy "(*_3)[copy _15]" .bool)),
  (8,"_16",.use (.copy "_7" .usize)),
  (8,"_0",.construct "core::option::Option<usize>" (some 1) [.move "_16" .usize])]

def keeps (t : Table) := writes t [
  (0,"_4",.use (.copy "(*_3)" .usize)), (0,"_6",.use (.copy "_4" .usize)),
  (0,"_5",.use (.copy "(*_1._0)[copy _6]" .bool)), (0,"_0",.not (.move "_5" .bool))]

theorem selectedMember : selects data_fn_serial ∧ offers data_fn_wanted ∧
    keeps data_fn_serial2Once := by decide +kernel

def serial : IO Unit := do
  require Control_bald_resolve_extract_drain.fn_common [(0,"::Common")]
  require fn_serial [(8,".upgrade_common"),(10,"::upgrades_commons"),(16,"::strong_before"),
    (19,"::definition_state"),(20,"::ne"),(22,".member"),(28,".member"),
    (28,"::map<"),(29,"::filter<"),(33,"::wanted"),(37,"::admits")]
  let exit := fun (pc : Nat) => fn_serial[pc]?.join.map (·.exit)
  unless exit 35 == some (.switch (.variant (slot 33))
        [("core::option::Option::Some",36)] (some 135)) &&
      exit 36 == some (.switch (.value ("move " ++ slot 73)) [("true",37),("false",41)] none) &&
      exit 38 == some (.switch (.value ("move " ++ slot 74)) [("true",39),("false",40)] none) do
    throw (IO.userError "wrong serial selection switch operands or successors")
  -- An upgrade filters its member, a plain reference asks `wanted`.
  sequences "commit archive member" fn_serial 9
    (fun b => [(8,bit (b 0)),(11,bit (b 1)),(17,bit (b 2)),(21,bit (!b 3)),
      (35,arm ((b 0 || !b 4) && b 5 && !b 6) "Some" "*"),(36,bit (!b 7)),(38,bit (b 8))])
    (fun b => if Mir.commit (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8)
      then [true] else [])
    [(41,"const true",true)] {entry := 7,stop := [32,40,41,135]} [8,11,17,21,35,36,38]
  require fn_wanted [(0,"::settled"),(5,"::index")]
  decisions "wanted member" fn_wanted 3
    (fun b => [(1,bit (b 0)),(4,arm (b 1) "Continue" "Break"),(6,bit (b 2))])
    (fun b => !b 0 && b 1 && !b 2)
    [(2,"::None",false),(7,"::None",false),(8,"::Some",true),(10,"::from_residual",false)] {} [1,4,6]
  rejectChanges data_fn_serial selects [
    (2,"_22",.use (.copy "_23" .usize)),(37,slot 79,.use (.copy (slot 72) .usize)),
    (41,live,.use (.bool false)),(41,slot 80,.use (.copy (slot 72) .usize))]
  rejectChanges data_fn_wanted offers [(6,"_14",.use (.bool false))]
  rejectChanges data_fn_serial2Once keeps [(0,"_0",.use (.move "_5" .bool))]

end ArchivePaths

def main : IO Unit := do
  ArchivePaths.growth
  ArchivePaths.order
  ArchivePaths.serial
  IO.println "Checked group growth, archive order and serial member selection."
