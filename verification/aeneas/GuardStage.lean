import GuardRows
import PeLinkHandled

/-! The table of the exception handlers of i386 is what the claim asks of it, which `handled` takes as `Registered`. -/
open Aeneas Aeneas.Std Result bald_pe_guard_rows GuardRows
open PeLink PeLink.Meaning
namespace GuardStage

/-- A number in memory is what its bytes say. -/
theorem number_bytes {m : Memory} : ∀ {bs : List Std.U8} {a : Nat}, (∀ i b, bs[i]? = some b → m.byte (a+i) = some b.val) → m.number? a bs.length = some (Stub.unsigned bs)
  | [], _, _ => rfl
  | b :: bs, a, h => by
    have first := h 0 b rfl
    have rest := number_bytes (m := m) (bs := bs) (a := a+1) fun i c hc => by
      rw [Nat.add_assoc,Nat.add_comm 1 i]; exact h (i+1) c hc
    simp only [List.length_cons,Memory.number?,Nat.add_zero] at first ⊢
    rw [first,rest]
    simp [Stub.unsigned]

/-- Row `i` of a table is at byte `4*i`. -/
theorem stored_at : ∀ {rows : List Std.U32} {i j : Nat} {r : Std.U32} {b : Std.U8}, rows[i]? = some r → (core.num.U32.to_le_bytes r).val[j]? = some b → (stored rows)[4*i+j]? = some b
  | [], _, _, _, _, h, _ => by simp at h
  | r :: rows, i, j, r', b, h, hb => by
    have four : (core.num.U32.to_le_bytes r).val.length = 4 := by simp
    unfold stored
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      obtain rfl : r = r' := by simpa using h
      rw [List.getElem?_append_left (by have := (List.getElem?_eq_some_iff.mp hb).1; omega)]
      simpa using hb
    | succ i =>
      rw [List.getElem?_append_right (by omega),four,show 4*(i+1)+j-4 = 4*i+j by omega]
      exact stored_at (rows := rows) (by simpa using h) hb

/-- **What `Registered` asks for.** `found` are the addresses that the entries of the objects resolved to, and `bytes` is the place of the table in the file, which
is in memory at `start`. The load configuration of the inputs has the fields, and leads to the table. -/
theorem registered {l : Link} {x : Output} {im : Image} {m : Memory} {par : bald_par.Par} {found : Slice (Option Std.U64)} {rows sorted : alloc.vec.Vec Std.U32} {count : Bool}
    {counts : alloc.vec.Vec (Std.U32 × Std.U32)} {bytes out : Slice Std.U8} {start : Nat}
    (added : add ⟨.new Std.U32⟩ found = ok (.Ok (),rows)) (ended : finish par rows count = ok (counts,sorted)) (room : 4*sorted.val.length ≤ bytes.val.length)
    (wrote : store bytes sorted.slice = ok out) (loaded : ∀ i b, out.val[i]? = some b → m.byte (start+i) = some b.val)
    (resolved : ∀ a ∈ l.handlers im, ∃ r, some r ∈ found.val ∧ r.val = a) (asked : sorted.val ≠ [] → x.view.protections &&& 0x400 = 0)
    (config : sorted.val ≠ [] → ∃ a n size, m.directory 10 = some (a,n) ∧ m.number a 4 = Except.ok size ∧ 72 ≤ size ∧
      m.pointer (a+64) = Except.ok (some start) ∧ m.number (a+68) 4 = Except.ok sorted.val.length) : Registered l x im m (sorted.val.map (·.val)) := by
  obtain ⟨more,is,all⟩ := add_all added
  obtain ⟨_,same⟩ := finish_sorts ended
  refine ⟨fun h => asked (by simpa using h),fun a mem => ?_,fun h => ?_⟩
  · obtain ⟨r,inside,e⟩ := (all a).mpr (resolved a mem)
    exact List.mem_map.mpr ⟨r,(same r).mpr (by rw [is]; exact List.mem_append_right _ inside),e⟩
  · obtain ⟨a,n,size,dir,sized,big,to_,many⟩ := config (by simpa using h)
    refine ⟨a,n,size,dir,sized,big,start,to_,by simpa using many,fun i v hv => ?_⟩
    rw [List.getElem?_map,Option.map_eq_some_iff] at hv
    obtain ⟨r,hr,rfl⟩ := hv
    have at_ := number_bytes (m := m) (bs := (core.num.U32.to_le_bytes r).val) (a := start+4*i) fun j b hb => by
      rw [Nat.add_assoc]
      refine loaded _ b ?_
      rw [store_rows room wrote]
      have : (stored sorted.slice.val)[4*i+j]? = some b := stored_at (rows := sorted.val) hr hb
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
      exact this
    rw [LeFields.value32,show (core.num.U32.to_le_bytes r).val.length = 4 by simp] at at_
    unfold Memory.number
    rw [at_]

#print axioms registered
end GuardStage
