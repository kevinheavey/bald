import DriverPcFinalBinRoute
import DriverPcFinalBinFrame
import DriverPcFinalBinIter
import DriverPcHostsVector

/-! Post-mark_metadata_storage interface, normal scriptless GNU only.
The first two fields use the actual serial translation's types. Keep the
other twenty as MIR origins in Bin declaration order. This projection
does not fabricate an inhabitant of a separately translated Bin type.

The Run premise is at the cut. The prefix must establish it and the
empty/absent fields documented in DriverPcFinalBinRoute. The proof
checks control and operands, relying on ordinary Rust move, reference,
drop and library semantics. It does not model allocation failure,
unwinding, argv dispatch, or prove a memory simulation for ULLBC. -/
open Aeneas Aeneas.Std
open LinkReference.Equivalence.DriverPositiveExample
open LinkReference.Equivalence.DriverRouteEvidence.Witness (args)
open bald_layout_bin_serial.bald_layout_script_types (OutSecs)
open bald_layout_bin_serial.bald_layout_placement (Placement)
namespace DriverPcFinalBin
open DriverPcHosts LoadStage DriverPcWritable
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

abbrev Placements := List (Slice Placement)

structure Returned where
  outsecs : OutSecs
  placements : Placements
  remaining : List Origin

/-- Read the two typed slots from the cut environment only if selected
by tracing the actual result operands. No fallback on a field swap. -/
def readCut (out : OutSecs) (rows : Placements) : List Origin → Option Returned
  | .localVal "_15" :: .localVal "_16" :: rest => some ⟨out,rows,rest⟩
  | _ => none

def binFinish (on : Bool) (out : OutSecs) (rows : Placements) : Option Returned :=
  if frame 64 && frame 63 then
    (route on args).bind (readCut out rows)
  else none

theorem transport (on : Bool) (out : OutSecs) (rows : Placements) :
    binFinish on out rows = some ⟨out,rows,sources.drop 2⟩ := by
  unfold binFinish
  rw [frameOK.1,frameOK.2,routed]
  rfl

/-- Tables indexes the actual left and right files by their original
input section ids, including the zero-size BSS entries. Equality of
the full vector also keeps script_name_primary and all layout fields. -/
def Handoff (b : Returned) : Prop :=
  Tables b.outsecs b.placements ∧
  (vector b.outsecs).val = (hosts PC.program).map primary ∧
  (vector b.outsecs).val.map (fun s => (OutputNames.bytes s.name,s.sh_type.val,s.flags.val,
    s.align.val,s.size.val,s.inputs.val)) =
    [(LinkReserved.ascii ".text",1,6,1,9,1),(LinkReserved.ascii ".data",1,3,1,2,1),
     (LinkReserved.ascii ".bss",8,3,1,0,1)]

theorem finish (on : Bool) {out rows} (cut : Run PC.program out rows) :
    ∃ b, binFinish on out rows = some b ∧ b.outsecs = out ∧ b.placements = rows ∧
      b.remaining = sources.drop 2 ∧ Handoff b := by
  obtain ⟨full,_,shown⟩ := projected cut
  exact ⟨_,transport on out rows,rfl,rfl,rfl,cut.exact.2,full,shown⟩

theorem pc (on : Bool) :
    ∃ out rows b, Run PC.program out rows ∧ binFinish on out rows = some b ∧ Handoff b := by
  obtain ⟨out,rows,run,_,_⟩ := serial
  obtain ⟨b,h,_,_,_,ready⟩ := finish on run
  exact ⟨out,rows,b,run,h,ready⟩

/-- Physical indices in the two object files, decoded output ids and
offsets. Rust stores the complemented id, not the natural id itself. -/
def At (b : Returned) (file n id off : Nat) : Prop :=
  ∃ rows p, b.placements[file]? = some rows ∧ rows.val[n]? = some p ∧
    p.out_sec.val + id = 2^32 - 1 ∧ p.offset.val = off

theorem placements {b : Returned} (h : Handoff b) :
    At b 0 1 0 0 ∧ At b 0 3 1 0 ∧ At b 0 4 2 0 ∧
    At b 1 1 0 8 ∧ At b 1 2 1 1 ∧ At b 1 3 2 0 := by
  have entry : ∀ (file : Nat) es, [left,right][file]? = some es → ∀ n x i o,
      (n,some (x,i,o)) ∈ es → At b file n.val i.val o.val := by
    intro file es f n x i o m
    obtain ⟨rows,p,a,c,d,e⟩ := h.1.2.2 file es f n x i o m
    exact ⟨rows,p,a,c,d,congrArg (·.val) e⟩
  exact ⟨entry 0 left rfl 1#usize (text 8#u64) 0#u32 0#u64 (by simp [left]),
    entry 0 left rfl 3#usize data 1#u32 0#u64 (by simp [left]),
    entry 0 left rfl 4#usize bss 2#u32 0#u64 (by simp [left]),
    entry 1 right rfl 1#usize (text 1#u64) 0#u32 8#u64 (by simp [right]),
    entry 1 right rfl 2#usize data 1#u32 1#u64 (by simp [right]),
    entry 1 right rfl 3#usize bss 2#u32 0#u64 (by simp [right])⟩

/-- Feed exactly the returned sections into the existing translated
order and address pass. No post-Bin permutation assumption. -/
theorem layout {out rows b} (on : Bool) (cut : Run PC.program out rows)
    (result : binFinish on out rows = some b) :
    ∃ (ids : alloc.vec.Vec OrderCalls.Given.Id), ∃ xs ys v n o a scan last,
      bald_layout_default_order.arrange (σ := Unit) LayoutExample.ranks
        (over OrderCalls.given (vector b.outsecs)) (LayoutExample.link false) 62#u16 false () =
          Result.ok (ids,over OrderCalls.given xs) ∧
      Pass PC.program (site ids.slice) xs ys Actual.ordered ids.slice v n o a scan last := by
  obtain ⟨b',h,_,_,_,_,same,_⟩ := finish on cut
  have eq := Option.some.inj (result.symm.trans h)
  subst b'
  exact Actual.pass (before := vector b.outsecs) (List.Perm.of_eq same)

#print axioms placements
#print axioms layout
#print axioms transport
#print axioms finish
#print axioms pc
end DriverPcFinalBin
