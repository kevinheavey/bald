import IncrementalElfWritesWindow
import IncrementalElfExample

/-! The executable of IncrementalElf.Example. The validated operation copies
the immediate at 126. Its slot has no tail, so Slack.refill returns before
calling the foreign filler. -/
open Aeneas Aeneas.Std Result bald_output_patch_windows
open bald_output_patch_validate (section_output window_patch)
namespace IncrementalElf.Production.Sample
open IncrementalElf.Example
set_option maxRecDepth 4096

inductive Target where
  | x64

local instance : Foreign Target := ⟨Unit⟩
local instance : ForeignCalls Target where
  function0 _ _ room _ := ok (.from (List.replicate room.val.length 0#u8) (by simp))

def slack : Slack := ⟨.X86_64,false,.from [] (by simp)⟩

private theorem fills : WriteOperation.Fills (σ := Target) slack (fun _ _ _ => 0#u8) := by
  intro room a
  refine ⟨_,rfl,by simp,fun i lt => ?_⟩
  simp [lt]

def file (u : UInt8) : Slice Std.U8 :=
  .from ((exe u).data.toList.map fun x => ⟨x.toBitVec⟩) (by
    have h : (exe u).data.size = 132 := size u
    simp [h]; scalar_tac)

theorem packed (u : UInt8) : pack (file u) = exe u := by
  simp only [pack,file,Slice.from]
  change ByteArray.mk (((exe u).data.toList.map id).toArray) = _
  simp

def input (v : UInt8) : Slice Std.U8 := .from [⟨v.toBitVec⟩] (by simp; scalar_tac)
def contribution (v : UInt8) : PatchedLink.Piece Std.U8 := ⟨126,(input v).val,127,fun _ => none⟩
def view : PlanServes.V.View := .Explicit (.from [] (by simp))

private theorem shows : PlanSections.Shows view [] := by
  refine ⟨⟨0#usize,rfl,rfl⟩,fun i => ⟨none,?_,by simp⟩⟩
  simp [view,bald_output_patch_validate.bald_input_patch_spans.union.WindowView.get,core.slice.Slice.get,core.option.Option.copied]

/-- The output of the translated store determines the new file. Equality
to the full link follows from Writes.exact. -/
theorem edit (u v : UInt8) :
    ∃ o w out, section_output (some 126#u64) 1#u64 (file u).len = ok (.Ok (some o)) ∧
      window_patch (input v) 0#usize o o view = ok (.Ok w) ∧
      write_operation (file u) (operation (σ := Target) w) slack = ok out ∧
      Writes (layout u) (layout v) (exe u) (pack out) ∧ pack out = exe v := by
  have room : (contribution v).start + (contribution v).bytes.length ≤ (contribution v).stop := by
    change 126 + 1 ≤ 127
    decide
  have steady : PatchedLink.Steady (contribution u) (contribution v) (WindowGaps.Inside []) :=
    ⟨rfl,rfl,rfl,by simp [contribution],by simp [WindowGaps.Inside]⟩
  have length : (file u).val.length = 132 := by
    have h : (exe u).data.size = 132 := size u
    simp [file,h]
  obtain ⟨o,w,range,check,serves⟩ := window (σ := Target) (file u) (input v) 0#usize 126#u64 1#u64
    view [] shows (contribution u) (contribution v) steady rfl rfl (Nat.zero_le _) rfl
    room (by rw [length]; change 127 ≤ 132; decide) (Nat.zero_le _)
  let step : PatchedFile.Step (σ := Target) := ((contribution u,contribution v),some (operation w))
  have keeps : PatchedLink.Keeps (layout u).written (layout v).written ([step].map pair) :=
    ⟨rfl,rfl,fun x hx => by obtain rfl := List.mem_singleton.mp hx; exact ⟨rfl,rfl⟩⟩
  obtain ⟨out,run,_,did,_⟩ := inplace (file u) [step] slack (fun _ _ _ => 0#u8)
    keeps (placed v) rfl fills (fun s hs => by obtain rfl := List.mem_singleton.mp hs; exact room)
    (fun s hs => by obtain rfl := List.mem_singleton.mp hs; exact serves _ _) (by simp [layout])
  rw [packed] at did
  change Writes (layout u) (layout v) (exe u) (pack out) at did
  refine ⟨o,w,out,range,check,?_,did,bytes_injective ?_⟩
  · change (do let b ← write_operation (file u) (operation (σ := Target) w) slack; ok b) = ok out at run
    simpa only [bind_tc_eq,Std.bind_pure] using run
  · exact (did.exact (placed u) (spec u).written).2.trans (spec v).written.symm

theorem changed : ∃ w out, write_operation (file 1) (operation (σ := Target) w) slack = ok out ∧
    bytes (pack out) 126 = some 2 ∧ pack out ≠ exe 1 := by
  obtain ⟨_,w,out,_,_,run,_,eq⟩ := edit 1 2
  refine ⟨w,out,run,eq ▸ immediate 2,?_⟩
  rw [eq]
  intro same
  have h := congrArg (fun b => bytes b 126) same
  simp [immediate] at h

/-- Exercise a nonempty stamp separately from the ELF layout. This test
digest sees the repaired immediate and a cleared byte instead of the old 15. -/
def testStamp : PatchedLink.Stamp UInt8 :=
  ⟨130,131,fun m _ => (m 126).getD 0 + (m 130).getD 0⟩

theorem stamped_edit : ∃ w out, write_operation (file 1) (operation (σ := Target) w) slack = ok out ∧
    bytes (pack out) 130 = some 15 ∧
    bytes (publish 0 (some testStamp) (pack out)) 130 = some 2 ∧
    bytes (publish 0 (some testStamp) (pack out)) 126 = some 2 := by
  obtain ⟨_,w,out,_,_,run,_,eq⟩ := edit 1 2
  refine ⟨w,out,run,?_⟩
  rw [eq,publish_exact]
  · exact ⟨rfl,rfl,rfl⟩
  · intro s hs
    obtain rfl : s = testStamp := (Option.some.inj hs).symm
    change 131 ≤ (exe 2).size
    rw [size]; decide

/-- The final byte fits. The next offset fails the same check. -/
theorem edge : (∃ o, section_output (some 131#u64) 1#u64 132#usize = ok (.Ok (some o))) ∧
    ∃ e, section_output (some 132#u64) 1#u64 132#usize = ok (.Err e) := by
  refine ⟨?_,rejected _ _ _ (by decide)⟩
  rcases PlanSections.output_exact 131#u64 1#u64 132#usize with ⟨_,_,run,o,rfl,_⟩ | ⟨no,_⟩
  · exact ⟨o,run⟩
  · exact absurd (by decide) no

#print axioms packed
#print axioms edit
#print axioms changed
#print axioms stamped_edit
#print axioms edge
end IncrementalElf.Production.Sample
