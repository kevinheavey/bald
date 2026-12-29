import FastStore
import IteratorStream

/-! The list for MinGW's startup code: the version of its format and then a row for each use of a DLL's data. If the function succeeds, the
bytes are exactly those rows in order (clanker-docs/pe-link-claim.md). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_fast_reloc
open core.iter.traits.iterator
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
namespace CorrectionRows
set_option linter.unusedSimpArgs false

abbrev Row := Std.Array Std.U32 3#usize

/-- A row as bytes. -/
def rowBytes (r : Row) : List UInt8 := r.val.flatMap fun w => leBytes 4 w.val

theorem rowBytes_length (r : Row) : (rowBytes r).length = 12 := by
  have : r.val.length = 3 := by simp
  obtain ⟨a,b,c,h⟩ := List.length_eq_three.mp this
  simp [rowBytes,h]

private theorem total (ws : List Row) : (ws.flatMap rowBytes).length = 12*ws.length := by
  induction ws with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons,List.length_append,rowBytes_length,List.length_cons,ih]; omega

private theorem store_store {α : Type} (l : List α) (k : Nat) (x y : List α) (room : k+x.length+y.length ≤ l.length) :
    store (store l k x) (k+x.length) y = store l k (x++y) := by
  unfold store
  have take : (List.take k l ++ x ++ List.drop (k+x.length) l).take (k+x.length) = List.take k l ++ x := by
    rw [List.take_append_of_le_length (by simp; omega),List.take_of_length_le (by simp)]
  have drop : (List.take k l ++ x ++ List.drop (k+x.length) l).drop (k+x.length+y.length) = List.drop (k+(x++y).length) l := by
    rw [List.drop_append]
    simp only [List.length_append,List.length_take,List.drop_drop]
    rw [List.drop_eq_nil_of_le (by simp; omega),List.nil_append]
    congr 1
    omega
  rw [take,drop]
  simp

theorem put_row (out : Slice Std.U8) (k : Std.Usize) (r : Row) (room : k.val+12 ≤ out.val.length) :
    ∃ out', corrections.put_row out k r = ok out' ∧ raw out'.val = store (raw out.val) k.val (rowBytes r) := by
  have three : r.val.length = 3 := by simp
  obtain ⟨a,b,c,h⟩ := List.length_eq_three.mp three
  have cap : out.val.length ≤ Std.Usize.max := out.property
  obtain ⟨k4,a4,w4,is4⟩ := Straight.plusSize k 4#usize (by change k.val+4 ≤ _; omega)
  obtain ⟨k8,a8,w8,is8⟩ := Straight.plusSize k 8#usize (by change k.val+8 ≤ _; omega)
  have is4 : k4.val = k.val+4 := is4
  have is8 : k8.val = k.val+8 := is8
  have len (s t : Slice Std.U8) (j : Nat) (v : Std.U32) (e : raw t.val = store (raw s.val) j (leBytes 4 v.val)) (r : j+4 ≤ s.val.length) :
      t.val.length = s.val.length := by
    have := congrArg List.length e
    rwa [PeBytes.raw_length,PeStore.store_length (by simpa [PeBytes.raw_length] using r),PeBytes.raw_length] at this
  obtain ⟨o1,run1,is1⟩ := FastStore.put32 out k a (by omega)
  have l1 := len _ _ _ _ is1 (by omega)
  obtain ⟨o2,run2,is2⟩ := FastStore.put32 o1 k4 b (by omega)
  have l2 := len _ _ _ _ is2 (by omega)
  obtain ⟨o3,run3,is3⟩ := FastStore.put32 o2 k8 c (by omega)
  refine ⟨o3,?_,?_⟩
  · have at_ (i : Std.Usize) (w : Std.U32) (e : r.val[i.val]? = some w) : Array.index_usize r i = ok w := by
      unfold Array.index_usize
      simp only [show r[i]? = r.val[i.val]? from rfl,e]
    unfold corrections.put_row
    rw [at_ 0#usize a (by simp [h]),at_ 1#usize b (by simp [h]),at_ 2#usize c (by simp [h])]
    simp only [bind_ok,run1,lift,a4,w4,run2,a8,w8,run3]
  · rw [is3,is2,is1,is4,is8]
    have e4 : k.val+4 = k.val+(leBytes 4 a.val).length := by simp
    have e8 : k.val+8 = k.val+(leBytes 4 a.val ++ leBytes 4 b.val).length := by simp
    rw [e4,store_store _ _ _ _ (by simp [PeBytes.raw_length]; omega),e8,store_store _ _ _ _ (by simp [PeBytes.raw_length]; omega)]
    simp [rowBytes,h]

private theorem bound {A B : Type} {x : Result A} {f : A → Result B} {y : B} (h : (x >>= f) = ok y) : ∃ a, x = ok a ∧ f a = ok y := by
  cases x with
  | ret a => exact ⟨a,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem ok_inj {α : Type} {x y : α} (h : (ok x : Result α) = ok y) : x = y := by simpa using h

private theorem loop_ok {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    ∃ c, body x = ok c ∧ match c with | .cont z => loop body z = ok y | .done w => w = y := by
  rw [loop.eq_1] at h
  obtain ⟨c,hc,h⟩ := bound h
  refine ⟨c,hc,?_⟩
  cases c with
  | cont => exact h
  | done => exact ok_inj h

variable {E R : Type} (it : Iterator R (core.result.Result Row E))

private theorem loop_rows {i : R} {rs : List (core.result.Result Row E)} (reads : IteratorStream.Reads it.next i rs) :
    ∀ {bytes out : Slice Std.U8} {k : Std.Usize}, k.val+12+12*rs.length ≤ bytes.val.length →
      corrections.write_corrections_loop it i bytes k = ok (.Ok (),out) →
      ∃ ws : List Row, rs = ws.map .Ok ∧ raw out.val = store (raw bytes.val) (k.val+12) (ws.flatMap rowBytes) := by
  induction reads with
  | @nil i j stop =>
    intro bytes out k _ run
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,e⟩,next,run⟩ := bound run
    cases ok_inj (stop.symm.trans next)
    cases ok_inj run
    cases rest
    exact ⟨[],rfl,by simp [store]⟩
  | @cons i j r rs step _ ih =>
    intro bytes out k room run
    simp only [List.length_cons] at room
    obtain ⟨c,run,rest⟩ := loop_ok run
    obtain ⟨⟨o,e⟩,next,run⟩ := bound run
    cases ok_inj (step.symm.trans next)
    obtain ⟨k',sum,run⟩ := bound run
    have is : k'.val = k.val+12 := by
      have row : corrections.ROW.val = 12 := by simp [corrections.ROW]
      have cap : bytes.val.length ≤ Std.Usize.max := bytes.property
      obtain ⟨n,plus,wrap,is⟩ := Straight.plusSize k corrections.ROW (by omega)
      -- Without overflow checks the sum is a wrapping one.
      have : n = k' := by
        simp only [lift,plus,wrap] at sum
        exact ok_inj sum
      rw [← this,is,row]
    obtain ⟨cf,tried,run⟩ := bound run
    cases r with
    | Err =>
      cases ok_inj tried
      obtain ⟨_,made,run⟩ := bound run
      obtain ⟨_,_,made⟩ := bound made
      cases ok_inj made
      cases ok_inj run
      cases rest
    | Ok w =>
      cases ok_inj tried
      obtain ⟨b,put,run⟩ := bound run
      cases ok_inj run
      obtain ⟨b',put',written⟩ := put_row bytes k' w (by omega)
      cases ok_inj (put.symm.trans put')
      have size : b.val.length = bytes.val.length := by
        have := congrArg List.length written
        rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length,rowBytes_length]; omega),PeBytes.raw_length] at this
      obtain ⟨ws,rfl,all⟩ := ih (by rw [size,is]; omega) rest
      refine ⟨w::ws,rfl,?_⟩
      rw [all,written,is,show k.val+12+12 = k.val+12+(rowBytes w).length by rw [rowBytes_length],
        store_store _ _ _ _ (by rw [PeBytes.raw_length,rowBytes_length,total]; simp only [List.length_map] at room; omega)]
      rfl

/-- **The list is the version of its format and then the caller's rows,** all of them and in order. -/
theorem corrections_written {i : R} {rs : List (core.result.Result Row E)} (reads : IteratorStream.Reads it.next i rs) {bytes out : Slice Std.U8}
    (size : bytes.val.length = 12*(rs.length+1)) (run : corrections.write_corrections it bytes i = ok (.Ok (),out)) :
    ∃ ws : List Row, rs = ws.map .Ok ∧
      raw out.val = ((Array.make 3#usize [0#u32,0#u32,1#u32] : Row) :: ws).flatMap rowBytes := by
  obtain ⟨b,put,run⟩ := bound run
  obtain ⟨b',put',written⟩ := put_row bytes 0#usize (Array.make 3#usize [0#u32,0#u32,1#u32]) (by simp; omega)
  cases ok_inj (put.symm.trans put')
  have len : b.val.length = bytes.val.length := by
    have := congrArg List.length written
    rwa [PeBytes.raw_length,PeStore.store_length (by rw [PeBytes.raw_length,rowBytes_length]; simp; omega),PeBytes.raw_length] at this
  obtain ⟨ws,rfl,all⟩ := loop_rows it reads (by rw [len]; simp; omega) run
  refine ⟨ws,rfl,?_⟩
  simp only [List.length_map] at size
  rw [all,written,show (0#usize : Std.Usize).val+12 = (0#usize : Std.Usize).val+(rowBytes (Array.make 3#usize [0#u32,0#u32,1#u32])).length by
      rw [rowBytes_length],store_store _ _ _ _ (by rw [PeBytes.raw_length,rowBytes_length,total]; simp; omega)]
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  rw [List.flatMap_cons,zero]
  unfold store
  rw [List.take_zero,List.nil_append,List.drop_eq_nil_of_le (by rw [PeBytes.raw_length,List.length_append,rowBytes_length,total]; omega),List.append_nil]

#print axioms corrections_written
end CorrectionRows
