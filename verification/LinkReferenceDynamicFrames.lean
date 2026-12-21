import LinkReferenceDynamicInput

/-! Reserve two read-only contributions, then encode PC-relative FDEs
and their search table at the addresses assigned by the dynamic layout.
This works for both a single code contribution and packed PIE code. -/
namespace LinkReference.Dynamic
open Relr.Elf LinkObjects.Unwind

namespace FrameIndex

def piece (label : String) (a : Nat) (data : List Nat) : Piece :=
  ⟨label,⟨0,1,2,0,data.length,0,0,0⟩,a,data⟩

def pieces (records table : List Nat) :=
  [piece ".eh_frame" 8 records,piece ".eh_frame_hdr" 4 table]

def attachWith (layout : Job → Layout) (j : Job) (placement : Map → LinkPlan.Layout)
    (width count : Nat)
    (encode : Nat → LinkPlan.Layout → Except String (List Frames.Group)) :
    Except String Job := do
  if count == 0 then return j
  let size := 12+8*count
  let space := pieces (List.replicate width 0) (List.replicate size 0)
  let m := (layout {j with pieces := j.pieces ++ space}).spots
  let bases := placement m
  let base := addr m ".eh_frame"
  let groups ← encode base bases
  let live := groups.flatMap Frames.Group.records
  need (live.length == count) "unplaced dynamic FDE"
  let out ← Frames.writeGroups base 0 groups
  let some b := Cell.pack out.size out.cells | throw "invalid dynamic frame fields"
  need (width+size == out.size) "inconsistent unwind size"
  let data := pieces (Relr.Store.read (bytes b) 0 width) (Relr.Store.read (bytes b) width size)
  let result := {j with pieces := j.pieces ++ data, ranges := live.map Frames.Live.span}
  let final := (layout result).spots
  need (placement final == bases && addr final ".eh_frame" == base &&
    addr final ".eh_frame_hdr" == base+width) "unstable unwind placement"
  return result

def attach (layout : Job → Layout) (j : Job) (records : List Frames.Record)
    (placement : Map → LinkPlan.Layout) : Except String Job := do
  let width := records.foldl (fun n r => n+16+r.instructions.length) (LinkObjects.Cfi.cie.length+4)
  attachWith layout j placement width records.length fun _ bases =>
    pure [⟨LinkObjects.Cfi.cie,records.filterMap (Frames.retain bases)⟩]

/-- Decode both emitted sections in the ET_DYN image. Searching by
the unbased PC covers exactly the rebased code spans, with the same
half-open endpoints at every load bias. -/
theorem lookup {j : Job} {b : ByteArray} (ok : Frames.check j.ranges b true)
    (someFrames : j.ranges ≠ []) :
    ∃ t, output b true true = .ok t ∧ Consistent j.ranges t ∧
      ∀ bias pc s, bias ≤ pc →
        ((∃ row, search t.index (pc-bias) = some row ∧ row.span = s) ↔
          s ∈ j.ranges ∧ Contains ⟨bias+s.start,s.size⟩ pc) := by
  cases read : output b true true with
  | error e => simp [Frames.check,read,someFrames] at ok
  | ok t =>
    have cert : Consistent j.ranges t := by simpa [Frames.check,read,someFrames] using ok
    refine ⟨t,rfl,cert,fun bias pc s lo => ?_⟩
    rw [cert.coverage]
    apply and_congr_right
    intro _
    simp only [Contains]
    omega

end FrameIndex

end LinkReference.Dynamic
