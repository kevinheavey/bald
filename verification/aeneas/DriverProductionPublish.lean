import DriverSharedDispatch
import DriverWritersPieces

/-!
The static queue joins notes to the input writer. Its published table
also satisfies the six separate stage contracts. Within the input writer
a copy may be overwritten by relocation stores relative to that copy.
-/
namespace DriverProductionPublish
open LinkRoutes DriverJobJoin DriverSharedDispatch DriverFreshZeros

def stages (one : Content) (frames tables headers : Stores) : List Stores :=
  [one.inputs,[],frames,one.notes,tables,headers]

def queue (one : Content) (frames tables headers : Stores) : List Stores :=
  [one.inputs ++ one.notes,[],frames,tables,headers]

variable {one : Content} {frames tables headers : Stores}
  {initial out : ByteArray} {ticks : List (Option Nat)} {es : List Event}

/-- Store indices 0 and 1 in the queue designate the combined writer
and the empty dynamic arm. The latter still returns exactly once. -/
theorem publish (apart : Apart (stages one frames tables headers))
    (bounds : Bounded initial.size (stages one frames tables headers))
    (exec : DriverAppliedJobs.applyJobs (queue one frames tables headers) initial ticks =
      some (es,out)) :
    history 1 es = [none] ∧
    published (queue one frames tables headers) initial = .ok out.data.toList ∧
    published (stages one frames tables headers) initial = .ok out.data.toList ∧
    (∀ x ∈ one.inputs, out.data[x.1]? = (write initial one.inputs).data[x.1]?) ∧
    ∀ a, (∀ t ∈ stages one frames tables headers, ∀ x ∈ t, x.1 ≠ a) →
      out.data[a]? = initial.data[a]? := by
  have fits : Bounded initial.size (queue one frames tables headers) := by
    intro t mt x mx
    simp only [queue,List.mem_cons,List.not_mem_nil,or_false] at mt
    rcases mt with rfl | rfl | rfl | rfl | rfl
    · rcases List.mem_append.mp mx with hit | hit
      · exact bounds one.inputs (by simp [stages]) x hit
      · exact bounds one.notes (by simp [stages]) x hit
    · contradiction
    · exact bounds t (by simp [stages]) x mx
    · exact bounds t (by simp [stages]) x mx
    · exact bounds t (by simp [stages]) x mx
  have five := (publication exec fits (together apart)).1
  obtain ⟨joined,image,_⟩ := DriverAppliedJobs.barrier exec
  have serial : SharedWrites.run initial.data.toList (stages one frames tables headers).flatten =
      out.data.toList := by
    rw [cells,image,static_file one frames tables headers initial joined apart]
    simp only [stages,List.flatten_cons,List.flatten_nil,List.nil_append,List.append_nil,write_append]
  have order := SharedWrites.in_turn (stages one frames tables headers)
  have six := SharedWrites.settled_exact apart order initial.data.toList
  obtain ⟨_,owned,free⟩ := SharedWrites.settles apart order initial.data.toList
  rw [serial] at six owned free
  refine ⟨DriverAppliedJobs.returns exec (w := []) rfl,five,six,?_,?_⟩
  · intro x mx
    simpa only [cells,Array.getElem?_toList] using owned one.inputs List.mem_cons_self x mx
  · intro a ha
    simpa only [Array.getElem?_toList] using free a ha

/-- Move slice-relative writes into file coordinates, retaining order. -/
def shift (p : Nat) (ws : Stores) : Stores := ws.map fun x => (p+x.1,x.2)

private theorem shifted {p i : Nat} (ws : Stores) {b s : ByteArray}
    (hi : p+i < b.data.size) (lo : i < s.data.size)
    (atByte : b.data[p+i]? = s.data[i]?) :
    (write b (shift p ws)).data[p+i]? = (write s ws).data[i]? := by
  induction ws generalizing b s with
  | nil => exact atByte
  | cons x xs ih =>
    apply ih (b := store b (p+x.1,x.2)) (s := store s x)
      (by simpa only [store,Array.size_setIfInBounds] using hi)
      (by simpa only [store,Array.size_setIfInBounds] using lo)
    by_cases eq : x.1 = i
    · simp only [store,Array.getElem?_setIfInBounds,eq,hi,lo,ite_true]
    · simp [store,eq,atByte]

private theorem untouched (b : ByteArray) {i : Nat} {ws : Stores}
    (miss : ∀ x ∈ ws, x.1 ≠ i) : (write b ws).data[i]? = b.data[i]? := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (store b x) (fun y m => miss y (List.mem_cons_of_mem _ m))).trans
      (Array.getElem?_setIfInBounds_ne (miss x List.mem_cons_self))

private theorem size (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (store b x)).trans Array.size_setIfInBounds

private theorem hit (p i : Nat) (xs : List UInt8) (h : i < xs.length) :
    ∃ v, (p+i,v) ∈ DriverWriters.emit p xs := by
  induction xs generalizing p i with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,List.mem_cons_self⟩
    | succ i =>
      obtain ⟨v,hv⟩ := ih (p+1) i (by simpa using h)
      rw [show p+i.succ = p+1+i by omega]
      exact ⟨v,List.mem_cons_of_mem _ hv⟩

/-- The section copy covers even unchanged gaps. Earlier input writes
are arbitrary. Only later input writes need a separate exclusion. -/
theorem slice {p : Nat} {s u : ByteArray} {before edits later : Stores}
    (owned : ∀ x ∈ one.inputs, out.data[x.1]? = (write initial one.inputs).data[x.1]?)
    (trace : one.inputs = before ++ DriverWriters.emit p s.data.toList ++ shift p edits ++ later)
    (fits : p+s.size ≤ initial.size)
    (away : ∀ x ∈ later, x.1 < p ∨ p+s.size ≤ x.1)
    (patched : write s edits = u) :
    ∀ i, i < s.size → out.data[p+i]? = u.data[i]? := by
  intro i hi
  obtain ⟨v,m⟩ := hit p i s.data.toList (by rw [Array.length_toList]; exact hi)
  have atByte := owned (p+i,v) (by rw [trace]; simp only [List.mem_append]; tauto)
  change out.data[p+i]? = (write initial one.inputs).data[p+i]? at atByte
  let b := write initial before
  let c := s.copySlice 0 b p s.size
  have bound : p+s.size ≤ b.size := by rw [size]; exact fits
  have put : CoreLink.Patch.put b p s = .ok c := ite_eq_left bound
  obtain ⟨len,_,copied,_⟩ := CoreLink.Patch.put_exact put
  rw [atByte,trace,write_append,write_append,write_append,DriverWriters.put put,
    untouched _ (fun x h => by have := away x h; omega),← patched]
  have lt : p+i < c.data.size := show p+i < c.size by omega
  apply shifted edits lt hi
  have eq := congrArg (fun a : ByteArray => a.data[i]?) copied
  simp only [ByteArray.data_extract,Array.getElem?_extract] at eq
  rw [ite_eq_left (by omega)] at eq
  exact eq

#print axioms publish
#print axioms slice
end DriverProductionPublish
