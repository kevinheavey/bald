import DriverPcPreserve
import DriverExtent

/-! The input arm publishes entire returned slices in dispatch order.
Use the same validation and FIFO premises as DriverPcPreserveCommitted,
without restricting the selected job to an eight-byte caller. -/
namespace DriverImageSections
open LinkRoutes DriverWriters DriverJobJoin

structure Batch (J : Type) where
  start : J → Nat
  len : J → Nat
  payload : J → Stores
  checked : List J
  issued : List J
  plan : Plan
  one : Content
  frames : Stores
  tables : Stores
  headers : Stores

variable {J : Type} (x : Batch J)

structure Published (b : ByteArray) : Prop where
  pairs : x.checked.Pairwise fun j k => x.start j + x.len j ≤ x.start k
  perm : x.checked.Perm x.issued
  localWrites : ∀ j ∈ x.checked, ∀ z ∈ x.payload j,
    x.start j ≤ z.1 ∧ z.1 < x.start j + x.len j
  facts : x.plan.Facts (groups x.one [] x.frames x.tables x.headers)
  done : ∃ ts es, DriverAppliedJobs.applyJobs
    [x.one.inputs ++ x.one.notes,[],x.frames,x.tables,x.headers]
    (zeros x.plan.size) ts = some (es,b) ∧
    history 0 es = (x.issued.flatMap x.payload ++ x.one.notes).map some ++ [none]

/-- The serial caller emits u directly. A copy/edit trace can instead
use DriverPcPatch.sameWrite in the reverse direction. -/
structure Returned (j : J) (u : ByteArray) : Prop where
  member : j ∈ x.checked
  size : x.len j = u.size
  copy : ∃ src : List UInt8, src.length = u.size ∧ ∃ edits, x.payload j = emit (x.start j) src ++ edits
  effect : ∀ buf : ByteArray, x.start j + u.size ≤ buf.size →
    write buf (x.payload j) = write buf (emit (x.start j) u.data.toList)

variable {x} {j : J} {b u : ByteArray}

theorem serial (mem : j ∈ x.checked) (size : x.len j = u.size)
    (job : x.payload j = emit (x.start j) u.data.toList) : Returned x j u :=
  ⟨mem,size,⟨_,Array.length_toList,[],by rw [job,List.append_nil]⟩,fun _ _ => by rw [job]⟩

/-- For DriverSerialCaller.emit the length check alone gives locality.
Obtain the history from the completed queue and the caller accumulator. -/
theorem serialPublication (out : J → ByteArray)
    (pairs : x.checked.Pairwise fun j k => x.start j + x.len j ≤ x.start k)
    (perm : x.checked.Perm x.issued)
    (jobs : ∀ j ∈ x.checked, x.len j = (out j).size ∧
      x.payload j = emit (x.start j) (out j).data.toList)
    (acc : x.one.inputs = x.issued.flatMap x.payload)
    (facts : x.plan.Facts (groups x.one [] x.frames x.tables x.headers))
    {ts es} (exec : DriverAppliedJobs.applyJobs
      [x.one.inputs ++ x.one.notes,[],x.frames,x.tables,x.headers]
      (zeros x.plan.size) ts = some (es,b)) :
    Published x b ∧ ∀ j ∈ x.checked, Returned x j (out j) := by
  refine ⟨⟨pairs,perm,?_,facts,ts,es,exec,?_⟩,fun k m => serial m (jobs k m).1 (jobs k m).2⟩
  · intro k mem z hit
    obtain ⟨size,job⟩ := jobs k mem
    rw [job] at hit
    rw [size]
    simpa only [Array.length_toList,ByteArray.size] using emit_range hit
  · rw [← acc]
    exact DriverAppliedJobs.returns exec rfl

private theorem hit (p i : Nat) (src : List UInt8) (lt : i < src.length) :
    ∃ v, (p+i,v) ∈ emit p src := by
  induction src generalizing p i with
  | nil => simp at lt
  | cons a s ih =>
    cases i with
    | zero => exact ⟨a,List.mem_cons_self⟩
    | succ i =>
      obtain ⟨v,m⟩ := ih (p+1) i (by simpa using lt)
      rw [show p+i.succ = p+1+i by omega]
      exact ⟨v,List.mem_cons_of_mem _ m⟩

private theorem unchanged (buf : ByteArray) {ws : Stores} {i : Nat}
    (away : ∀ z ∈ ws, z.1 ≠ i) : (write buf ws).data[i]? = buf.data[i]? := by
  induction ws generalizing buf with
  | nil => rfl
  | cons z zs ih =>
    exact (ih (store buf z) (fun y m => away y (List.mem_cons_of_mem _ m))).trans
      (Array.getElem?_setIfInBounds_ne (away z List.mem_cons_self))

/-- Read an arbitrary job in the actual result of applyJobs. Neither a
bound on its end nor a no-overwrite premise is needed from the caller. -/
theorem read (run : Published x b) (job : Returned x j u) :
    ∀ i < u.size, b.data[x.start j+i]? = u.data[i]? := by
  obtain ⟨ts,es,exec,fifo⟩ := run.done
  obtain ⟨before,later,split,away⟩ := DriverPcPreserve.separate x.start x.len x.payload
    run.pairs run.perm run.localWrites job.member
  have trace := (DriverPcPreserve.inputs x.payload (plan := x.plan) (one := x.one) exec fifo).trans split
  have covers (i : Nat) (lt : i < u.size) : ∃ v, (x.start j+i,v) ∈ x.one.inputs := by
    obtain ⟨src,size,edits,copy⟩ := job.copy
    obtain ⟨v,m⟩ := hit (x.start j) i src (by rwa [size])
    exact ⟨v,by rw [trace,copy]; simp [m]⟩
  intro i lt
  obtain ⟨v,mem⟩ := covers i lt
  obtain ⟨w,last⟩ := covers (u.size-1) (by omega)
  have endBound : x.start j + (u.size-1) < x.plan.size :=
    run.facts.fits .inputs (_,w) last
  let buf := write (zeros x.plan.size) before
  have fits : x.start j + u.size ≤ buf.size := by
    unfold buf
    rw [DriverExtent.write_size,show (zeros x.plan.size).size = x.plan.size from Array.size_replicate]
    omega
  have put : CoreLink.Patch.put buf (x.start j) u =
      .ok (u.copySlice 0 buf (x.start j) u.size) := ite_eq_left fits
  obtain ⟨len,_,copied,_⟩ := CoreLink.Patch.put_exact put
  have inside := congrArg (fun a : ByteArray => a.data[i]?) copied
  simp only [ByteArray.data_extract,Array.getElem?_extract] at inside
  have size : (u.copySlice 0 buf (x.start j) u.size).data.size = buf.size := len
  rw [ite_eq_left (by omega)] at inside
  have other (g : Group) (ne : g ≠ .inputs) :
      ∀ z ∈ groups x.one [] x.frames x.tables x.headers g, z.1 ≠ x.start j+i := by
    intro z m eq
    exact ne (Plan.owner run.facts.checked (run.facts.owns g z m)
      (eq.symm ▸ run.facts.owns .inputs (x.start j+i,v) mem : x.plan.Owns .inputs z.1))
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  rw [image,static_file x.one _ _ _ _ joined run.facts.apart,
    unchanged (ws := x.headers) _ (other .headers (by decide)),unchanged (ws := x.tables) _ (other .tables (by decide)),
    unchanged (ws := x.one.notes) _ (other .notes (by decide)),unchanged (ws := x.frames) _ (other .frames (by decide)),
    trace,write_append,unchanged (ws := later) (i := x.start j+i) _ (fun z m => by
      have h := away z (List.mem_append_right _ m)
      rw [job.size] at h
      omega),write_append,job.effect buf fits,DriverWriters.put put]
  exact inside

#print axioms serialPublication
#print axioms read
end DriverImageSections
