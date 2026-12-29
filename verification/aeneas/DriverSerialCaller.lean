import DriverProductionDeferredContents
import DriverWritersPieces

/-! Serial input stores for allocated x86 sections, after scratch selection
and cache binding. The translated calls start at Section.new and run.
For allocated sections the discarded flag cannot enable the body of
preserve_section. DriverSerialCallerRust proves dispatch and both question marks.
Job selection, scratch and cache setup and note stores are external.
There is no claim here about parallel execution or the disjointness of jobs. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage DriverProductionDeferred
open LinkRoutes (Content Stores)
namespace DriverSerialCaller
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]

def emit (p : Part σ L) (data : ByteArray) : Stores :=
  DriverWriters.emit (p.job.output.start.val + p.base.val) data.data.toList

/-- Publish each returned slice immediately to the input store list.
The outer result retains failures of the translation. Only the inner
Rust error is an ordinary refusal, with no content to publish. -/
def execute (notes : Stores) (acc : Stores) : List (Part σ L) → Result (Option Content)
  | [] => ok (some ⟨acc,notes⟩)
  | p :: ps => do
    let s ← Section.new false false p.job p.obj p.resolution p.layout p.src p.base
    let (status,_l,u) ← run false false false p.look s p.state p.dst p.relas p.first p.stop
    match status with
    | .Ok _ => execute notes (acc ++ emit p (LinkBytes.bytes u.val)) ps
    | .Err _ => ok none

/-- Writer.finish receives slices separately from jobs. Reject a length
mismatch instead of silently dropping an unmatched job or slice. -/
def collect (notes acc : Stores) :
    List (Part σ L) → List (Bool × Slice Std.U8) → Result (Option Content)
  | [], [] => ok (some ⟨acc,notes⟩)
  | p :: ps, (_,u) :: us => collect notes (acc ++ emit p (LinkBytes.bytes u.val)) ps us
  | _, _ => .fail .assertionFailure

theorem step (notes acc : Stores) (p : Part σ L) (ps : List (Part σ L)) :
    execute notes acc (p :: ps) = propagate p.execute fun _ _ u =>
      execute notes (acc ++ emit p (LinkBytes.bytes u.val)) ps := by
  simp only [execute,propagate,Part.execute,Part.make,bind_tc_eq,Std.bind_assoc]
  apply congrArg (Std.bind _)
  funext s
  apply congrArg (Std.bind _)
  funext x
  rcases x with ⟨(_|_),l,u⟩ <;> rfl

/-- Equality even for an outer failure or divergence. No execution
hypotheses on the jobs or their suffix are needed. -/
theorem ordered (notes acc : Stores) (ps : List (Part σ L)) :
    serial (collect notes acc ps) ps = execute notes acc ps := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p ps ih =>
    rw [serial,step]
    apply congrArg (propagate p.execute)
    funext b l u
    exact ih _

#print axioms step
#print axioms ordered
end DriverSerialCaller
