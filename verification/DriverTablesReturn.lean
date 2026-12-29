import DriverBufferChain
import DriverWritersPieces

/-! The stripped little-endian ELF64 tail of bald-output-tail::finish_tail.
After the row producer returns, section-headers::write copies names, clears
the alignment gap and copies the serialized rows. These are the tail job,
separate from the later whole-buffer ELF header callback. We model the
checked mutable slice copies, leaving native serialization and the binding
of this edit to the Rust callback to the caller. -/
namespace LinkReference.Equivalence.DriverTablesReturn
open DriverProductionObserve BufferChain DriverWriters LinkRoutes CoreLink

variable {E : Type}

/-- File offsets stay absolute until each borrow. On a failed borrow
previous writes remain in the slice, and subsequent copies do not run. -/
def copy (bad : E) (base : Nat) : Pieces → Edit E
  | [], b => (.ok (),b)
  | (p,d)::ps, b =>
    if base ≤ p then
      match Patch.put b (p-base) d with
      | .ok next => copy bad base ps next
      | .error _ => (.error bad,b)
    else (.error bad,b)

def Fits (base n : Nat) (ps : Pieces) :=
  ∀ q ∈ ps, base ≤ q.1 ∧ q.1 + q.2.size ≤ n

private theorem liftEmit (a b : ByteArray) (p : Nat) (bs : List UInt8) :
    a ++ write b (emit p bs) = write (a ++ b) (emit (a.size+p) bs) := by
  induction bs generalizing p b with
  | nil => rfl
  | cons x xs ih =>
    have step : store (a ++ b) (a.size+p,x) = a ++ store b (p,x) := by
      apply ByteArray.ext
      simp only [store,ByteArray.data_append,ByteArray.size,Array.setIfInBounds_append]
      rw [ite_eq_right (by omega),Nat.add_sub_cancel_left]
    simp only [emit,write,List.foldl_cons,step,Nat.add_assoc] at *
    exact ih _ _

/-- No disjointness needed. Repeated offsets retain their last write. -/
theorem copied (bad : E) (a b : ByteArray) (ps : Pieces)
    (fits : Fits a.size (a.size+b.size) ps) :
    ∃ t, copy bad a.size ps b = (.ok (),t) ∧
      a ++ t = write (a ++ b) (stores ps) := by
  induction ps generalizing b with
  | nil => exact ⟨b,rfl,rfl⟩
  | cons q ps ih =>
    rcases q with ⟨p,d⟩
    obtain ⟨lo,hi⟩ := fits _ List.mem_cons_self
    change a.size ≤ p at lo
    change p + d.size ≤ _ at hi
    let next := d.copySlice 0 b (p-a.size) d.size
    have putOk : Patch.put b (p-a.size) d = .ok next := ite_eq_left (by omega)
    obtain ⟨t,run,eq⟩ := ih next (by
      rw [(Patch.put_exact putOk).1]
      exact fun q m => fits q (.tail _ m))
    refine ⟨t,by rw [copy,ite_eq_left lo,putOk]; exact run,?_⟩
    change a ++ t = write (a ++ b) (emit p d.data.toList ++ stores ps)
    rw [eq,write_append,← DriverWriters.put putOk,liftEmit,Nat.add_sub_of_le lo]

private theorem sizeWrite (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (store b x)).trans Array.size_setIfInBounds

theorem preserved (i : ByteArray) (ws : Stores) (k : Nat)
    (away : ∀ x ∈ ws, x.1 ≠ k) : (write i ws).data[k]? = i.data[k]? := by
  induction ws generalizing i with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (store i x) (fun y m => away y (.tail _ m))).trans
      (Array.getElem?_setIfInBounds_ne (away x List.mem_cons_self))

theorem ordered (w : Job E) (bad : E) (ps : Pieces) (i : ByteArray)
    (tail : w.tail = copy bad w.cut ps)
    (split : w.cut ≤ i.size) (fits : Fits w.cut i.size ps) :
    tables w i = .ok (write i (stores ps)) := by
  have len : (front w.cut i).size = w.cut := by
    simp [front,ByteArray.size_extract,Nat.min_eq_left split]
  have join : front w.cut i ++ back w.cut i = i := by
    simp [front,back,ByteArray.extract_append_extract,Nat.max_eq_right split]
  obtain ⟨t,ok,eq⟩ := copied bad (front w.cut i) (back w.cut i) ps (by
    rw [← ByteArray.size_append,join,len]; exact fits)
  rw [len] at ok
  rw [join] at eq
  rw [tables,tail,ok,← eq]
  rfl

/-- Serialized ELF64 row bytes are the producer return, before any
mutation of the tail. Offsets are file offsets, including for padding. -/
structure Directory where
  start : Nat
  names : ByteArray
  shoff : Nat
  rows : ByteArray

namespace Directory

variable (d : Directory)

def namesEnd := d.start + d.names.size

def pieces : Pieces :=
  [(d.start,d.names),(d.namesEnd,zeros (d.shoff-d.namesEnd)),(d.shoff,d.rows)]

structure Room (base n : Nat) : Prop where
  start : base ≤ d.start
  apart : d.namesEnd ≤ d.shoff
  stop : d.shoff + d.rows.size ≤ n

theorem fits {base n} (h : d.Room base n) : Fits base n d.pieces := by
  have := h.start
  have := h.apart
  have := h.stop
  have pad (k) : (zeros k).size = k := Array.size_replicate
  intro q m
  simp only [pieces,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl | rfl <;> simp only [pad] <;> unfold namesEnd at * <;> omega

theorem arrives {i : ByteArray} {base} (h : d.Room base i.size) :
    ∀ q ∈ d.pieces, (write i (stores d.pieces)).extract q.1 (q.1 + q.2.size) = q.2 := by
  have whole (b : ByteArray) (ps : Pieces) (bound : Fits base b.size ps) :
      ∃ t, Patch.puts b ps = .ok t := by
    induction ps generalizing b with
    | nil => exact ⟨b,rfl⟩
    | cons q qs ih =>
      have ok : Patch.put b q.1 q.2 = .ok (q.2.copySlice 0 b q.1 q.2.size) :=
        ite_eq_left (bound _ List.mem_cons_self).2
      obtain ⟨t,rest⟩ := ih _ (by
        rw [(Patch.put_exact ok).1]
        exact fun x m => bound x (.tail _ m))
      exact ⟨t,by simp only [Patch.puts,List.foldlM_cons,bind_ok]; exact ⟨_,ok,rest⟩⟩
  obtain ⟨t,ok⟩ := whole i _ (d.fits h)
  have pad (k) : (zeros k).size = k := Array.size_replicate
  have apart := h.apart
  obtain ⟨_,hit,_⟩ := Patch.puts_exact ok (by
    simp [pieces,pad,namesEnd] at *
    <;> omega)
  rw [(puts ok).1]
  exact fun q m => (hit q m).2

end Directory

/-- The native projection and the route table query share a producer,
but one performs checked slice copies and the other emits absolute stores. -/
def install (w : Job E) (bad : E) (produce : Except E Directory) : Job E :=
  { w with tail := fun b =>
      match produce with
      | .error e => (.error e,b)
      | .ok d =>
        if d.namesEnd ≤ d.shoff then copy bad w.cut d.pieces b else (.error bad,b) }

def trace (produce : Except E Directory) : Option Stores := do
  let d ← produce.toOption
  guard (d.namesEnd ≤ d.shoff)
  return stores d.pieces

private theorem contentSplit (w : Job E) {z i : ByteArray}
    (borrows : Borrows w (.ok z)) (got : content w z = .ok i) :
    i.size = z.size ∧ back w.cut i = back w.cut z := by
  unfold content observe at got
  generalize c : w.copy (front w.cut z) = pair at got
  rcases pair with ⟨_ | _,a⟩
  · cases got
  change (w.auxiliary a).1.map (fun _ => (w.auxiliary a).2) >>= _ = _ at got
  generalize aux : w.auxiliary a = next at got
  rcases next with ⟨_ | _,b⟩
  · cases got
  cases got
  have len := borrows.auxiliary z rfl a c (by rw [aux])
  rw [aux,borrows.copy z rfl a c] at len
  change b.size = _ at len
  have split := borrows.split z rfl
  rw [show (front w.cut z).size = w.cut by
    simp [front,ByteArray.size_extract,Nat.min_eq_left split]] at len
  constructor
  · rw [ByteArray.size_append,len]
    simp only [back,ByteArray.size_extract]
    omega
  · exact ByteArray.extract_append_eq_right len.symm ByteArray.size_append

variable {T : Types} {G P R D L : Type} {c : Calls T} {x : T.Settings}
  {us : List T.Object} {b : T.Binding} {f : T.Shape} {a : T.Addresses}

/-- All bytes outside the three copies survive, including the PC32
field anywhere in the content prefix, even if the padding was dirty. -/
theorem returned (w : Job E) (bad : E) (d : Directory) (i : ByteArray)
    (room : d.Room w.cut i.size) :
    let t := write i (stores d.pieces)
    tables (install w bad (.ok d)) i = .ok t ∧
    t.size = i.size ∧
    (∀ q ∈ d.pieces, t.extract q.1 (q.1 + q.2.size) = q.2) ∧
    ∀ k, k < d.start ∨ d.shoff + d.rows.size ≤ k → t.data[k]? = i.data[k]? := by
  have := room.start
  have := room.apart
  have := room.stop
  have names : d.start ≤ d.namesEnd := Nat.le_add_right _ _
  refine ⟨ordered _ bad _ _ ?_ ?_ (d.fits room),sizeWrite _ _,d.arrives room,?_⟩
  · simp only [install,ite_eq_left room.apart]
  · change w.cut ≤ _
    omega
  intro k outside
  apply preserved
  intro y mem
  obtain ⟨q,m,lo,hi⟩ := DriverWriters.range mem
  obtain ⟨left,right⟩ := d.fits (base := d.start) (n := d.shoff + d.rows.size)
    ⟨Nat.le_refl _,room.apart,Nat.le_refl _⟩ q m
  omega

/-- Only the actual right borrow of the original allocation has to
match the producer. The original callback stays installed. -/
theorem reached (w : Job E) (bad : E) {z i : ByteArray} (d : Directory)
    (borrows : Borrows w (.ok z)) (got : content w z = .ok i)
    (tail : w.tail (back w.cut z) = (install w bad (.ok d)).tail (back w.cut z))
    (room : d.Room w.cut z.size) :
    tables w i = .ok (write i (stores d.pieces)) ∧
    ∀ p, p + 4 ≤ w.cut →
      (write i (stores d.pieces)).extract p (p+4) = i.extract p (p+4) := by
  obtain ⟨len,suffix⟩ := contentSplit w borrows got
  obtain ⟨run,size,_,keep⟩ := returned w bad d i (by rw [len]; exact room)
  constructor
  · rw [tables,suffix,tail,← suffix]
    exact run
  intro p field
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  have eq : (write i (stores d.pieces)).data.size = i.data.size := size
  simp only [ByteArray.data_extract,Array.getElem?_extract,eq]
  split
  · have := room.start
    exact keep _ (.inl (by omega))
  · rfl

/-- The exact Output.tables field, without an Output witness or even
Output.content. Both projections use the same producer at the reached layout. -/
theorem output (r : Sites T E G P R D L) (job : L → Job E)
    (bad : E) (produce : L → Except E Directory) (l : L)
    (jobs : Writers c x us b f a) (d : Directory)
    (made : produce l = .ok d)
    (query : c.tables x us b (c.sections f) a = trace (produce l))
    (room : d.Room (job l).cut jobs.size)
    (borrows : Borrows (job l) (.ok (zeros jobs.size)))
    (tail : let w := job l
            let b := back w.cut (zeros jobs.size)
            w.tail b = (install w bad (produce l)).tail b) :
    let s := project r job
    ∀ i, s.content l (zeros jobs.size) = .ok i →
      s.tables l i = .ok (write i jobs.four) := by
  intro s i got
  have same : jobs.four = stores d.pieces := by
    apply Option.some.inj
    rw [← jobs.tables,query,made]
    simp [trace,Except.toOption,guard,room.apart]
  rw [same]
  rw [made] at tail
  exact (reached (job l) bad d borrows got tail (by
    rw [show (zeros jobs.size).size = jobs.size from Array.size_replicate]
    exact room)).1

/-- With the stripped tail installed in the buffer projection there
is no tail return premise, including on the original mapped slice. -/
theorem installed (r : Sites T E G P R D L) (job : L → Job E)
    (bad : E) (produce : L → Except E Directory) (l : L)
    (jobs : Writers c x us b f a) (d : Directory)
    (made : produce l = .ok d)
    (query : c.tables x us b (c.sections f) a = trace (produce l))
    (room : d.Room (job l).cut jobs.size)
    (borrows : Borrows (job l) (.ok (zeros jobs.size))) :
    let s := project r (fun k => install (job k) bad (produce k))
    ∀ i, s.content l (zeros jobs.size) = .ok i →
      s.tables l i = .ok (write i jobs.four) :=
  output r (fun k => install (job k) bad (produce k)) bad produce l jobs d made query
    room ⟨borrows.split,borrows.copy,borrows.auxiliary,borrows.finish⟩ rfl

#print axioms installed
#print axioms reached
#print axioms copied
#print axioms ordered
#print axioms output
#print axioms returned
end LinkReference.Equivalence.DriverTablesReturn
