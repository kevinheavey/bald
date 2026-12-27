import DriverJobPair

/-! The last input patch can overlap earlier copies by the same job.
Only the other jobs must be disjoint from it. -/
namespace DriverWriteJoin
open DriverReplayTail DriverWriters DriverJobJoin LinkRoutes CoreLink

private theorem moveInput (b : ByteArray) {w : Stores} {ws : List Stores}
    (free : Apart (w :: ws)) :
    (w :: ws).foldl write b = write (ws.foldl write b) w := by
  induction ws generalizing b with
  | nil => rfl
  | cons v vs ih =>
    simp only [Apart,List.pairwise_cons] at free
    have rest : Apart (w :: vs) :=
      List.pairwise_cons.mpr ⟨fun y m => free.1 y (.tail _ m),free.2.2⟩
    change vs.foldl write (write (write b w) v) = write (vs.foldl write (write b v)) w
    rw [← write_comm (free.1 v List.mem_cons_self)]
    exact ih _ rest

private theorem lastPiece (b : ByteArray) (before : Pieces) (p : Nat) (d : ByteArray)
    (fits : p + d.size ≤ b.size) :
    (write b (DriverWriters.stores (before ++ [(p,d)]))).extract p (p+d.size) = d := by
  let a := write b (DriverWriters.stores before)
  have bound : p + d.size ≤ a.size := by
    unfold a
    rw [DriverExtent.write_size]
    exact fits
  have ok : Patch.put a p d = .ok (d.copySlice 0 a p d.size) := ite_eq_left bound
  have split : DriverWriters.stores (before ++ [(p,d)]) =
      DriverWriters.stores before ++ emit p d.data.toList := by
    simp [DriverWriters.stores]
  have written : write a (emit p d.data.toList) = d.copySlice 0 a p d.size :=
    DriverWriters.put ok
  rw [split,write_append,written]
  exact (Patch.put_exact ok).2.2.1

variable {s : Static} {b : ByteArray} {es : List Event}

theorem finalInput (h : s.Checked) (r : s.Result b es) {before : Pieces} {p d}
    (last : s.inputs = before ++ [(p,d)]) (fits : p + d.size ≤ s.plan.size) :
    (visible b es).extract p (p+d.size) = d := by
  have apart : Apart s.serial :=
    (Separation.facts (t := s.tail) (dynamic := []) h.layout h.files h.split h.extent
      h.inputs (by intro q m; contradiction) h.frames h.notes h.elf h.phdr).apart
  rw [r.replay.written,Static.serial,moveInput _ apart]
  unfold Static.content
  rw [last]
  apply lastPiece
  simp only [List.foldl_cons,List.foldl_nil,DriverExtent.write_size,r.replay.fresh]
  rw [show (zeros s.plan.size).size = s.plan.size from Array.size_replicate]
  exact fits

theorem finalHeaders (h : s.Checked) (r : s.Result b es) :
    (visible b es).extract 0 64 = s.elf ∧
    (visible b es).extract 64 (64+s.phdr.size) = s.phdr := by
  let a := [s.content.inputs,[],DriverWriters.stores s.frames,s.content.notes,s.tables].foldl write b
  have size : a.size = s.plan.size := by
    simp only [a,List.foldl_cons,List.foldl_nil,DriverExtent.write_size,r.replay.fresh]
    exact Array.size_replicate
  have front := r.bounds.sorted.1
  have stop := r.bounds.sorted.2
  have len := h.phdr
  have eh := h.elf
  let c := s.elf.copySlice 0 a 0 s.elf.size
  have elf : Patch.put a 0 s.elf = .ok c := ite_eq_left (by omega)
  have eq : c.size = a.size := (Patch.put_exact elf).1
  have ph : Patch.put c 64 s.phdr = .ok (s.phdr.copySlice 0 c 64 s.phdr.size) :=
    ite_eq_left (by omega)
  have ok : Patch.puts a [(0,s.elf),(64,s.phdr)] =
      .ok (s.phdr.copySlice 0 c 64 s.phdr.size) := by
    simp only [Patch.puts,List.foldlM_cons,bind_ok]
    exact ⟨_,elf,_,ph,rfl⟩
  have slices := (Patch.puts_exact ok (by simp [eh])).2.1
  rw [r.replay.written]
  change (write a s.headers).extract 0 64 = _ ∧ (write a s.headers).extract 64 _ = _
  rw [Static.headers,(DriverWriters.puts ok).1]
  exact ⟨by simpa only [eh,Nat.zero_add] using (slices (0,s.elf) List.mem_cons_self).2,
    (slices (64,s.phdr) (.tail _ List.mem_cons_self)).2⟩

#print axioms finalInput
#print axioms finalHeaders
end DriverWriteJoin
