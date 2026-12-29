import DriverBufferBorrows
import DriverStoreBounds

/-! Relate the returned split borrow to the whole-buffer store trace.
In particular the first share emits the original bytes before the edit. -/
namespace DriverWriterFresh
open LinkReference.Equivalence.DriverProductionObserve.BufferChain
open LinkRoutes DriverWriters DriverStoreBounds CoreLink

def shares (x : PcReturn) : List Share :=
  [⟨x.text,x.source,[(3,x.field)]⟩,⟨x.text+8,x.provider,[]⟩,
   ⟨x.dataAt,x.first,[]⟩,⟨x.dataAt+1,x.second,[]⟩]

private theorem localEdits (pre src post : ByteArray) (ws : Stores)
    (fits : ∀ w ∈ ws, w.1 < src.size) :
    write (pre ++ src ++ post) (ws.map fun w => (pre.size+w.1,w.2)) =
      pre ++ write src ws ++ post := by
  induction ws generalizing src with
  | nil => rfl
  | cons w ws ih =>
    have hi : w.1 < src.data.size := fits w List.mem_cons_self
    have step : store (pre ++ src ++ post) (pre.size+w.1,w.2) =
        pre ++ store src w ++ post := by
      apply ByteArray.ext
      simp only [store,ByteArray.data_append,ByteArray.size,Array.setIfInBounds_append_left
        (show pre.data.size+w.1 < (pre.data ++ src.data).size by rw [Array.size_append]; omega),
        Array.setIfInBounds_append_right (Nat.le_add_right pre.data.size w.1),
        Nat.add_sub_cancel_left]
    rw [List.map_cons]
    change write (store _ _) _ = pre ++ write (store src w) ws ++ post
    rw [step,ih]
    intro y m
    simpa only [store,ByteArray.size,Array.size_setIfInBounds] using fits y (.tail _ m)

/-- Replace the next share, leaving the following suffix in the original
buffer until its own callback returns. -/
private theorem step (b pre src dst : ByteArray) (off : Nat) (edits : Pieces)
    (pos : pre.size = off) (room : off + src.size ≤ b.size)
    (ok : Patch.puts src edits = .ok dst) :
    write (pre ++ b.extract off b.size) (Share.trace ⟨off,src,edits⟩) =
      pre ++ dst ++ b.extract (off+src.size) b.size := by
  subst off
  let buf := pre ++ b.extract pre.size b.size
  have cap : buf.size = b.size := by
    simp only [buf,ByteArray.size_append,ByteArray.size_extract]; omega
  have put : Patch.put buf pre.size src =
      .ok (src.copySlice 0 buf pre.size src.size) := ite_eq_left (by rw [cap]; exact room)
  have repl : src.copySlice 0 buf pre.size src.size =
      pre ++ src ++ b.extract (pre.size+src.size) b.size := by
    rw [ByteArray.copySlice_eq_append,Nat.zero_add,ByteArray.extract_zero_size]
    have minLen : min src.size (src.data.size-0) = src.size := by change min src.size (src.size-0) = _; omega
    rw [minLen,show buf.data.size = b.size from cap]
    unfold buf
    rw [ByteArray.extract_append_eq_left rfl]
    have suffix := ByteArray.extract_append_size_add (a := pre)
      (b := b.extract pre.size b.size) (i := src.size) (j := b.size-pre.size)
    rw [Nat.add_sub_of_le (by omega : pre.size ≤ b.size),ByteArray.extract_extract,
      Nat.add_sub_of_le (by omega : pre.size ≤ b.size),Nat.min_self] at suffix
    rw [suffix]
  obtain ⟨edit,fit⟩ := DriverWriters.puts ok
  unfold Share.trace
  dsimp only
  rw [write_append,DriverWriters.put put,repl,localEdits _ _ _ _ fit,edit]

theorem rejoined {x : PcReturn} {b : ByteArray} (h : x.Owned b) :
    write b ((shares x).flatMap Share.trace) = x.rejoin b := by
  obtain ⟨src,_,patch,provider,first,second,apart,fits⟩ := h
  have caller := (Patch.puts_exact patch (by simp)).1.trans src
  let a := front x.text b
  let t := a ++ x.caller ++ x.provider
  let d := t ++ b.extract (x.text+9) x.dataAt
  have sa : a.size = x.text := by simp only [a,front,ByteArray.size_extract]; omega
  have st : t.size = x.text+9 := by simp only [t,ByteArray.size_append,sa,caller,provider]
  have sd : d.size = x.dataAt := by
    simp only [d,ByteArray.size_append,st,ByteArray.size_extract]; omega
  have start : b = a ++ b.extract x.text b.size := by
    unfold a front
    rw [ByteArray.extract_append_extract,Nat.min_eq_left (by omega),
      Nat.max_eq_right (by omega),ByteArray.extract_zero_size]
  have gap : t ++ b.extract (x.text+9) b.size = d ++ b.extract x.dataAt b.size := by
    unfold d
    rw [ByteArray.append_assoc (a := t),ByteArray.extract_append_extract,Nat.min_eq_left apart,
      Nat.max_eq_right (by omega)]
  simp only [shares,List.flatMap_cons,List.flatMap_nil,List.append_nil,write_append]
  conv => lhs; arg 1; arg 1; arg 1; arg 1; rw [start]
  rw [step b a _ _ _ _ sa (by omega) patch,src,
    step b (a ++ x.caller) x.provider x.provider (x.text+8) [] (by
      rw [ByteArray.size_append,sa,caller]) (by omega) rfl,provider,gap,
    step b d x.first x.first x.dataAt [] sd (by omega) rfl,first,
    step b (d ++ x.first) x.second x.second (x.dataAt+1) [] (by
      rw [ByteArray.size_append,sd,first]) (by omega) rfl,second]
  rfl

/-- The whole-buffer projection of the content job preserves the
unborrowed tail, including any bytes beyond the last allocated host. -/
theorem content_eq {x : PcReturn} {b : ByteArray} {cut : Nat}
    (h : x.Owned (front cut b)) (fit : cut ≤ b.size) :
    x.rejoin (front cut b) ++ back cut b = write b ((shares x).flatMap Share.trace) := by
  have hi := h.fits
  simp only [front,ByteArray.size_extract] at hi
  have apart := h.apart
  have whole : x.Owned b := ⟨h.source,h.field,h.patch,h.provider,h.first,h.second,apart,by omega⟩
  rw [rejoined whole]
  simp only [PcReturn.rejoin,front,back,ByteArray.extract_extract,Nat.zero_add,
    ByteArray.size_extract,Nat.min_eq_left fit,Nat.sub_zero,Nat.min_self,
    Nat.min_eq_left (show x.text ≤ cut by omega),Nat.min_eq_left (show x.dataAt ≤ cut by omega)]
  rw [ByteArray.append_assoc,ByteArray.extract_append_extract,Nat.min_eq_left (by omega),
    Nat.max_eq_right fit]

#print axioms content_eq
end DriverWriterFresh
