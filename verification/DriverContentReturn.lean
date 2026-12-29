import DriverProductionObserveCalls
import DriverWritersPieces

/-! Content only, on a fresh mapping. A returned slice is copied as a block,
whereas the logical job records individual byte stores. No separation,
sorting or uniqueness of offsets within the job is required. -/
namespace DriverContentReturn
open LinkRoutes DriverWriters CoreLink
open LinkReference.Equivalence.DriverProductionObserve

/-- Empty copies also need a valid cursor for Patch.put. -/
def Fits (n : Nat) (ps : Pieces) : Prop :=
  ∀ q ∈ ps, q.1 + q.2.size ≤ n

theorem ordered {b : ByteArray} {ps : Pieces} (room : Fits b.size ps) :
    Patch.puts b ps = .ok (write b (stores ps)) ∧
    (write b (stores ps)).size = b.size := by
  induction ps generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons q ps ih =>
    let d := q.2.copySlice 0 b q.1 q.2.size
    have put : Patch.put b q.1 q.2 = .ok d := ite_eq_left (room q List.mem_cons_self)
    have len := (Patch.put_exact put).1
    obtain ⟨tail,size⟩ := ih (b := d) (by
      rw [len]
      exact fun x m => room x (.tail _ m))
    change (Patch.put b q.1 q.2 >>= fun a => Patch.puts a ps) =
      .ok (write b (stores (q :: ps))) ∧ (write b (stores (q :: ps))).size = b.size
    have split : stores (q :: ps) = emit q.1 q.2.data.toList ++ stores ps := by
      simp [stores]
    rw [split,write_append,DriverWriters.put put,put]
    exact ⟨tail,size.trans len⟩

/-- The equality supplied by DriverPcPatch.serialStep is local to the
returned share. Transport it across the actual prefix, suffix and notes. -/
theorem replaceShare {b : ByteArray} {prior later : Pieces} {p len : Nat}
    {data : ByteArray} {expanded : Stores}
    (priorFits : Fits b.size prior) (room : p + len ≤ b.size)
    (same : ∀ a : ByteArray, p + len ≤ a.size →
      write a (emit p data.data.toList) = write a expanded) (notes : Stores) :
    write b (stores (prior ++ (p,data) :: later) ++ notes) =
      write b (stores prior ++ expanded ++ stores later ++ notes) := by
  have split : stores (prior ++ (p,data) :: later) =
      stores prior ++ (emit p data.data.toList ++ stores later) := by simp [stores]
  rw [split]
  simp only [write_append]
  rw [same _ (by rw [(ordered priorFits).2]; exact room)]

/-- Project the checked block copies and the *following* note invocation
to one native return. The note implementation is queried only on a
reached buffer. Rust error payloads are left to the caller. -/
def run {ε : Type} (error : String → ε) (ps : Pieces)
    (notes : ByteArray → Except ε ByteArray) (b : ByteArray) : Except ε ByteArray :=
  (Except.mapError error (Patch.puts b ps)).bind notes

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {a : T.Binding} {f : T.Shape} {v : T.Addresses}

/-- The Output.content field without requiring an Output, a successful
copy call, or the results of any later writers. -/
theorem content (r : Sites T ε G P R D L) (native : L) (jobs : Writers c x us a f v)
    (error : String → ε) (ps : Pieces) (notes : ByteArray → Except ε ByteArray)
    (site : ∀ b : ByteArray, b.size = jobs.size → r.content native b = run error ps notes b)
    (room : Fits jobs.size ps) (inputs : jobs.one.inputs = stores ps)
    (returned : ∀ i, Patch.puts (zeros jobs.size) ps = .ok i →
      notes i = .ok (write i jobs.one.notes)) :
    r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)) := by
  have copied := (ordered (b := zeros jobs.size) (ps := ps)
    (by rw [show (zeros jobs.size).size = jobs.size from Array.size_replicate]; exact room)).1
  rw [site (zeros jobs.size) Array.size_replicate,run,copied,inputs,write_append]
  exact returned _ copied

#print axioms ordered
#print axioms replaceShare
#print axioms content
end DriverContentReturn
