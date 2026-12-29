import DriverProductionObserveCalls
import DriverWritersPieces

/-! The final header job can overwrite old bytes and need not store the
prefix contiguously or in order. Use the last store at each position. -/
namespace LinkReference.Equivalence.DriverImageHeaders
open LinkRoutes DriverProductionObserve

def Writes (ws : Stores) (xs : List UInt8) : Prop :=
  ∀ i (h : i < xs.length), ∃ pre post : Stores,
    ws = pre ++ (i,xs[i]) :: post ∧ ∀ y ∈ post, y.1 ≠ i

private theorem size (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih => exact (ih (store b w)).trans Array.size_setIfInBounds

private theorem untouched (b : ByteArray) (ws : Stores) (i : Nat)
    (free : ∀ y ∈ ws, y.1 ≠ i) : (write b ws).data[i]? = b.data[i]? := by
  induction ws generalizing b with
  | nil => rfl
  | cons w ws ih =>
    apply (ih (store b w) (fun y m => free y (List.mem_cons_of_mem _ m))).trans
    simp [store,free w List.mem_cons_self]

theorem Writes.installed {ws xs} (h : Writes ws xs) (b : ByteArray)
    (safe : ∀ w ∈ ws, w.1 < b.size) :
    ∃ rest, (write b ws).data.toList = xs ++ rest := by
  have atByte (i : Nat) (hi : i < xs.length) : (write b ws).data[i]? = some xs[i] := by
    obtain ⟨pre,post,rfl,free⟩ := h i hi
    have room : i < (write b pre).size := by
      rw [size]
      exact safe (i,xs[i]) (List.mem_append_right _ List.mem_cons_self)
    rw [write_append]
    change (write (store _ _) post).data[i]? = _
    rw [untouched _ _ _ free]
    simp [store,room]
  refine ⟨(write b ws).data.toList.drop xs.length,?_⟩
  have eq : (write b ws).data.toList.take xs.length = xs := by
    apply List.ext_getElem?
    intro i
    by_cases lt : i < xs.length
    · simp [lt,atByte i lt]
    · simp [List.getElem?_take,lt]
  exact (List.take_append_drop xs.length _).symm.trans (by rw [eq])

/-- A bulk copy followed by arbitrary stores beyond the prefix. -/
theorem Writes.emit (pre post : Stores) (xs : List UInt8)
    (away : ∀ y ∈ post, xs.length ≤ y.1) :
    Writes (pre ++ DriverWriters.emit 0 xs ++ post) xs := by
  have split (p : Nat) (ys : List UInt8) (i : Nat) (lt : i < ys.length) :
      ∃ a b : Stores, DriverWriters.emit p ys = a ++ (p+i,ys[i]) :: b ∧
        ∀ y ∈ b, p+i < y.1 := by
    induction ys generalizing p i with
    | nil => contradiction
    | cons y ys ih =>
      cases i with
      | zero =>
        refine ⟨[],_,rfl,fun w m => ?_⟩
        exact (DriverWriters.emit_range m).1
      | succ i =>
        obtain ⟨a,b,e,after⟩ := ih (p+1) i (Nat.lt_of_succ_lt_succ lt)
        refine ⟨(p,y)::a,b,?_,?_⟩
        · rw [DriverWriters.emit,e,List.cons_append,List.getElem_cons_succ,
            show p+(i+1) = p+1+i by omega]
        · intro w m
          have := after w m
          omega
  intro i lt
  obtain ⟨a,b,e,after⟩ := split 0 xs i lt
  simp only [Nat.zero_add] at e after
  refine ⟨pre ++ a,b ++ post,by simp [e],?_⟩
  intro w m
  rcases List.mem_append.mp m with m|m
  · have := after w m; omega
  · have := away w m; omega

/-- The two adjacent copies in bald-output-program-headers::put. -/
theorem Writes.copies (pre post : Stores) (elf table : List UInt8)
    (size : elf.length = 64) (away : ∀ y ∈ post, 64 + table.length ≤ y.1) :
    Writes (pre ++ DriverWriters.emit 0 elf ++ DriverWriters.emit 64 table ++ post)
      (elf ++ table) := by
  have join (p : Nat) (xs : List UInt8) : DriverWriters.emit p (xs ++ table) =
      DriverWriters.emit p xs ++ DriverWriters.emit (p+xs.length) table := by
    induction xs generalizing p with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append,DriverWriters.emit,DriverWriters.emit,ih,List.cons_append,
        List.length_cons,show p+(xs.length+1) = p+1+xs.length by omega]
  have wrote := Writes.emit pre post (elf ++ table) (by simpa [size] using away)
  rw [join,size,Nat.zero_add,← List.append_assoc] at wrote
  exact wrote

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : Prepared c x us} {a : R} {d : D}

/-- Use the extent and store bounds of this output. No second successful
execution or equality with a separately chosen image is required. -/
theorem front (o : Output r p a d) {xs} (written : Writes o.jobs.five xs) :
    ∃ rest, o.jobs.image.data.toList = xs ++ rest := by
  unfold Writers.image
  apply written.installed
  simp only [size]
  rw [show (zeros o.jobs.size).size = o.jobs.size from Array.size_replicate]
  exact o.bounded o.jobs.five (by simp)

#print axioms Writes.installed
#print axioms Writes.emit
#print axioms Writes.copies
#print axioms front
end LinkReference.Equivalence.DriverImageHeaders
