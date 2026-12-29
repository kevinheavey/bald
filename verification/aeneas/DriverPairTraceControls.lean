import DriverPairTraceSchedule

/-! Keep the same five jobs and move a single table store across the
header job. A late overlapping write can invalidate either absence fact.
A changed LOAD permission leaves both tags untouched. -/
namespace LinkReference.Equivalence.DriverPairTrace.Controls
open DriverHeaderReturn DriverHeaderTransport DriverImageTrace
open DriverImageOpen.Pc (loadOf)
open LinkRoutes DriverAppliedJobs Relr.Elf

private def ro : Segment := ⟨4,0,0x400000,0x500000,288,288,4096⟩
private def rx : Segment := ⟨5,4096,0x401000,0x501000,9,9,4096⟩
private def data : Segment := ⟨6,8192,0x402000,0x502000,2,2,4096⟩
private def post := [ro,rx,data]
private def layout (ss : List Segment) : DriverImageOpen.Placement :=
  ⟨0x401000,8194,ss.map loadOf⟩
private def src : DriverTypedHeader.Source Nat Nat Segment Unit :=
  ⟨[],[],(),0,post.reverse,0,0,0,4,0,false,false⟩
private def extra : Extra := ⟨0,0,0x401000,8200,0,5⟩

set_option maxRecDepth 20000
set_option maxHeartbeats 3000000

theorem live : Geometry (layout post) := by
  refine ⟨rfl,⟨loadOf ro,List.mem_cons_self,rfl,by decide⟩,?_,?_⟩
  · intro p m
    simp only [layout,post,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      or_false] at m
    rcases m with rfl|rfl|rfl <;> decide
  · simp [layout,post,List.pairwise_cons,DriverImagePages.Before,loadOf,ro,rx,data]
    <;> decide

theorem stale : ¬ Geometry (layout post.reverse) ∧
    ¬ Geometry (layout [ro,{rx with flags := 7},data]) ∧
    ¬ Geometry (layout [{ro with filesz := 287},rx,data]) := by
  refine ⟨fun g => ?_,fun g => ?_,fun g => ?_⟩
  · have bad : [6,5,4] = ([4,5,6] : List Nat) := g.flags
    contradiction
  · have bad : [4,7,6] = ([4,5,6] : List Nat) := g.flags
    contradiction
  · obtain ⟨p,m,off,room⟩ := g.front
    simp only [layout,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl <;> simp [loadOf,ro,rx,data] at off room

private def replay (pos : Nat) (byte : UInt8) (late : Bool) : Option ByteArray :=
  let bytes := (encodePc extra 62 4 4096 post).front
  let jobs := [[],[],[],[(pos,byte)],DriverWriters.emit 0 bytes]
  let header := List.replicate bytes.length (some 4)
  let ticks := if late then header ++ [some 3] else some 3 :: header
  (applyJobs jobs (zeros 289) (ticks ++ [some 0,some 1,some 2,some 3,some 4])).map Prod.snd

private def seen (pos : Nat) (byte : UInt8) (late : Bool) :=
  (replay pos byte late).map fun b =>
    (DriverTraceOwes.noHeader b,number b 120 4,number b 124 4,b[288]!)

#guard seen 288 42 true == some (true,1,5,42)
#guard seen 232 0x54 false == some (true,1,5,0)
#guard seen 232 0x54 true == some (false,1,5,0)
#guard seen 120 3 false == some (true,1,5,0)
#guard seen 120 3 true == some (true,3,5,0)
#guard seen 124 7 true == some (true,1,7,0)

private def x := DriverTypedHeader.result src true (some 0) post

private def out := (DriverHeaderReturn.run () extra id x (zeros 289)).toOption.getD .empty

theorem captured :
    Pc src post id extra ∧
    DriverImageHeaders.Placement ((layout post).loads.map DriverImageOpen.loadRow) (rows post) := by
  have join : Joined src true (some (4096,post)) x :=
    (joined_iff src true (last := post) rfl x).mpr rfl
  have ok : DriverHeaderReturn.run () extra id x (zeros 289) = .ok out := by kernel_rfl
  exact ⟨policy live rfl (last := post) rfl join ok,
    placement live rfl (returned (last := post) rfl join ok)⟩

#print axioms live
#print axioms stale
#print axioms captured
end LinkReference.Equivalence.DriverPairTrace.Controls
