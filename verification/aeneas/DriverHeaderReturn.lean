import DriverProductionObserveCalls
import DriverWritersPieces

/-! The two copies in bald-output-program-headers::put, after the table
call. The earlier producer can have run on a different slice. Only the
prefix projected in DriverDeliveredHeaders.Projected is replayed here.
This byte-level argument uses the same Patch.put bridge as
DriverDeliveredHeadersStores.splice and needs no section writer. -/
namespace DriverHeaderReturn
open LinkRoutes DriverWriters
open LinkReference.Equivalence.DriverProductionObserve

structure Bytes where
  elf : List UInt8
  programs : List UInt8

def Bytes.front (h : Bytes) := h.elf ++ h.programs

def array (xs : List UInt8) : ByteArray := ⟨xs.toArray⟩

/-- Failure at the range check precedes both copies. The caller supplies
its own error payload. -/
def copy {ε : Type} (err : ε) (h : Bytes) (t : ByteArray) : Except ε ByteArray :=
  if h.front.length ≤ t.size then
    let mid := (array h.elf).copySlice 0 t 0 h.elf.length
    .ok ((array h.programs).copySlice 0 mid h.elf.length h.programs.length)
  else .error err

private theorem split (p : Nat) (xs ys : List UInt8) :
    emit p (xs ++ ys) = emit p xs ++ emit (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [emit]
  | cons x xs ih =>
    simp only [List.cons_append,emit,ih,List.length_cons]
    rw [show p + 1 + xs.length = p + (xs.length + 1) by omega]

private theorem size (b : ByteArray) (ws : Stores) : (write b ws).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    change (write (store b x) xs).size = _
    rw [ih]
    simp only [store,ByteArray.size,Array.size_setIfInBounds]

private theorem piece (b : ByteArray) (p : Nat) (xs : List UInt8)
    (fit : p + xs.length ≤ b.size) :
    write b (emit p xs) = (array xs).copySlice 0 b p xs.length := by
  have len : (array xs).size = xs.length := by simp [array,ByteArray.size]
  have ok : CoreLink.Patch.put b p (array xs) =
      .ok ((array xs).copySlice 0 b p xs.length) := by
    rw [CoreLink.Patch.put,len,ite_eq_left fit]
  simpa [array] using DriverWriters.put ok

theorem copied {ε : Type} (err : ε) (h : Bytes) (t : ByteArray)
    (fit : h.front.length ≤ t.size) :
    copy err h t = .ok (write t (emit 0 h.front)) := by
  rw [copy,ite_eq_left fit,Bytes.front,split,Nat.zero_add,write_append]
  rw [Bytes.front,List.length_append] at fit
  rw [piece _ h.elf.length _ (by rw [size]; exact fit),piece _ 0 _ (by omega)]

/-- Exact suffix, including bytes newly written by the table call. -/
theorem splice (h : Bytes) (t : ByteArray) (fit : h.front.length ≤ t.size) :
    (write t (emit 0 h.front)).data.toList = h.front ++ t.data.toList.drop h.front.length := by
  rw [piece _ 0 _ (by omega),ByteArray.copySlice_eq_append]
  simp [array,ByteArray.data_extract,List.extract]
  exact List.take_of_length_le (by simp)

/-- Adapter for HeaderBytes.wrote. Instantiate octets and stores with
DriverDeliveredHeaders.octets and DriverDeliveredHeaders.splice. The
two byte lists are ehdrBytes and the flattened phdrBytes. Only their
concatenation must agree with the encoded front. The translated slice
may have any tail before the call. -/
theorem fromStores {U ε : Type} (octets : List U → List UInt8)
    (stores : ∀ {b : ByteArray} {l : List U}, b.data.toList = octets l →
      ∀ (start : Nat) (piece : List U), start + piece.length ≤ l.length →
        (write b (emit start (octets piece))).data.toList =
          octets (l.take start ++ piece ++ l.drop (start + piece.length)))
    (err : ε) (h : Bytes) (t out : ByteArray) (input elf rows returned : List U)
    (before : t.data.toList = octets input) (after : out.data.toList = octets returned)
    (encoded : h.front = octets (elf ++ rows))
    (n : Nat) (count : (elf ++ rows).length = n)
    (fits : n ≤ input.length) (room : h.front.length ≤ t.size)
    (wrote : returned = elf ++ rows ++ input.drop n) :
    (Except.ok out : Except ε ByteArray) = copy err h t := by
  rw [copied err h t room,encoded]
  apply congrArg Except.ok
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [stores before 0 (elf ++ rows) (by omega),after,wrote,count]
  simp

/-- A bound on the emitted stores already guarantees space for both
copies. In particular the last byte cannot be silently dropped. -/
private theorem fits {p n : Nat} {xs : List UInt8}
    (bounded : ∀ z ∈ emit p xs, z.1 < n) : p ≤ n → p + xs.length ≤ n := by
  induction xs generalizing p with
  | nil => exact fun h => h
  | cons x xs ih =>
    intro _
    have head : p < n := bounded (p,x) List.mem_cons_self
    have tail := ih (p := p+1) (fun z m => bounded z (List.mem_cons_of_mem _ m)) head
    rw [List.length_cons]
    omega

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {b : T.Binding} {f : T.Shape} {a : T.Addresses}

/-- The conclusion has exactly the binders of Output.headers. No Output
record is used. The two preceding returns determine size even if their
stores overlap the front. The producer equation is the list projection
of HeaderBytes.wrote on the original slice. -/
theorem headers (r : Sites T ε G P R D L) (native : L) (jobs : Writers c x us b f a)
    (err : ε) (h : Bytes) (n : Nat) (old mid : List UInt8)
    (written : mid = h.front ++ old.drop n) (len : h.front.length = n)
    (bounded : DriverFreshZeros.Bounded jobs.size
      [jobs.one.inputs,jobs.two,jobs.three,jobs.one.notes,jobs.four,jobs.five])
    (recorded : c.headers x us b (c.sections f) a = some (emit 0 (mid.take n)))
    (installed : ∀ t : ByteArray, t.size = jobs.size → r.headers native t = copy err h t)
    (content : r.content native (zeros jobs.size) =
      .ok (write (zeros jobs.size) (jobs.one.inputs ++ jobs.one.notes)))
    (tables : ∀ i, r.content native (zeros jobs.size) = .ok i →
      r.tables native i = .ok (write i jobs.four)) :
    ∀ i t, r.content native (zeros jobs.size) = .ok i → r.tables native i = .ok t →
      r.headers native t = .ok (write t jobs.five) := by
  intro i t ci ti
  have eq := Option.some.inj (jobs.headers.symm.trans recorded)
  rw [written,List.take_left' len] at eq
  have et := Except.ok.inj (ti.symm.trans (tables i ci))
  have ei := Except.ok.inj (ci.symm.trans content)
  have sz : t.size = jobs.size := by
    rw [et,ei,size,size]
    simp only [zeros,ByteArray.size,Array.size_replicate]
  have bounds := bounded jobs.five (by simp)
  rw [eq] at bounds
  have room := fits bounds (Nat.zero_le _)
  rw [installed t sz,eq,copied _ _ _ (by rw [sz]; omega)]

#print axioms copied
#print axioms splice
#print axioms fromStores
#print axioms headers
end DriverHeaderReturn
