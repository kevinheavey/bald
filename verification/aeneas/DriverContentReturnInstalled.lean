import DriverContentReturnPc
import DriverSerialCallerRust
import DriverNoteCopyPc

/-! Specialize to the installed translated dispatcher and the stripped
two-object command. Both projections use the same settings, files,
binding and addresses. Notes come from the native layout itself. -/
namespace DriverContentReturn
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverProductionDeferred DriverPcPatch DriverWriters LinkRoutes
open LinkReference LinkReference.Equivalence DriverProductionObserve DriverPositiveExample
open DriverSerialCaller DriverHeaderNote BaldStage
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {σ K μ δ ν : Type} [Foreign σ] [ForeignCalls σ] [Rust.Hooks σ]
  [bald_output_apply_types.Foreign μ] [bald_output_header_layout.Foreign δ]
  [bald_output_notes.Foreign ν] {inner : Inner} {ε G P R D : Type}
  {q : Part σ K} {rel : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64}

/-- Specialize the two local site laws to the actual selected batch
and projected note operands. The selector owes only the job order and
an empty note trace. It need not predict any returned slice. -/
theorem installed (c : Calls (inner.types μ)) (choose : Select σ K μ)
    (r : Sites (inner.types μ) ε G P R D (DriverHeaderNote.Layout (δ := δ)))
    (native : DriverHeaderNote.Layout (δ := δ)) (p : BaldStage.Program μ)
    {f : inner.Shape} {v : Addresses}
    (jobs : Writers (install c choose) p.settings p.files p.binding f v)
    (error : String → ε) (next : ByteArray → Except ε ByteArray)
    (before after : List (Part σ K)) (selected : DriverPcPatch.Site q rel n w)
    (room : position q + q.dst.val.length ≤ jobs.size)
    (small : jobs.size ≤ Std.Usize.max)
    (others : ∀ t ∈ before ++ after, Ready jobs.size t)
    (order : (choose p.settings p.files p.binding (c.sections f) v).jobs = before ++ q :: after)
    (empty : (choose p.settings p.files p.binding (c.sections f) v).notes = [])
    (physical : ∀ ps, blocks (before ++ q :: after) = ok (some ps) →
      ∀ b : ByteArray, b.size = jobs.size → r.content native b = run error ps next b)
    {u z first second} (files : p.files = [u,z]) (caller : ReadsTables u PC.first first)
    (provider : ReadsTables z LinkShared.second second)
    (same : SameOptions p.settings (DriverStripParity.state true ["a.o","b.o"]).job)
    (src : Sources DriverRouteEvidence.Witness.args p native)
    (property : DriverNoteCopy.Property (δ := δ) → NoteBytes.Property)
    (size : DriverNoteCopy.BuildId → Std.Usize)
    (handoff : ∀ l, DriverNoteCopy.fromLayout native property size src.arch = some (ok l) →
      NotesAt ν l native.sections.linker_contents.deref next) :
    r.content native (LinkRoutes.zeros jobs.size) =
      .ok (write (LinkRoutes.zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)) := by
  -- The layout projection is independent of the destination. Use only
  -- its fields here. The actual write is run after all copies by pc.
  obtain ⟨_,_,l,project,_,ordinary,off,_⟩ :=
    DriverNoteCopy.pc ν files caller provider same src property size
      (image (LinkRoutes.zeros jobs.size) (by rw [show (LinkRoutes.zeros jobs.size).size = jobs.size from Array.size_replicate]; exact small))
  refine pc r native jobs error next before after selected room small others ?_
    physical (handoff l project) ordinary off
  intro answer ran
  refine (writer c choose).agrees _ _ _ _ _ _ _ (congrArg some order) ?_
  simpa only [writer,install,order,empty] using ran

#print axioms installed
end DriverContentReturn
