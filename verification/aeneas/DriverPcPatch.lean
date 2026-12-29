import DriverProductionPublishField

/-! A single selected PC32 record through the translated section loop.
The share may start inside the section. Its first byte is at file offset
job.output.start + base, whereas the arithmetic uses job.addr + r_offset. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open DriverFieldTransfer DriverProductionPublish LinkRoutes

namespace DriverPcPatch

variable {σ L : Type} [Foreign σ] [ForeignCalls σ]
  {S : Section (σ := σ)} {look : Lookups L} {l : L}
  {rs : bald_reloc_records.Relocations} {first stop : Std.Usize}
  {s u : Slice Std.U8} {r : bald_elf_abi.Rela} {n : Std.U32} {w : Std.U64}

/-- The actual branch, loop return and edit, all with the same slice. -/
structure Executed (M I : Bool) (look : Lookups L) (S : Section (σ := σ)) (l : L)
    (s : Slice Std.U8) (rs : bald_reloc_records.Relocations) (first stop : Std.Usize)
    (r : bald_elf_abi.Rela) (w : Std.U64) (u : Slice Std.U8) : Prop where
  slow : row.Section.direct S s r = ok (false,s)
  rowRun : row.Section.row M false I look S l false s r = ok (.Ok false,l,false,u)
  loopRun : bald_output_apply_x86_64_section.run M false I look S l s rs first stop =
    ok (.Ok false,l,u)
  bytes : u.val = s.val.setSlice! (localOff r S.base).val
    (Apply.little 4 (CoreLink.Patch.word 4
      (delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val))))
  writes : Apply.Stores s (fieldPiece (localOff r S.base).val u) u

theorem fallback (M I : Bool) (s : Slice Std.U8)
    (settled : Apply.Settled S) (ordinary : Apply.Plainly look l S n w)
    (read : rs.at first = ok r) (next : stop.val = first.val + 1)
    (kind : r.rtype = ok 2#u32) (symbol : r.sym = ok n)
    (lo : S.base.val ≤ r.r_offset.val) (hi : S.base.val + s.val.length < UScalar.size .Usize)
    (inside : r.r_offset.val + 4 ≤ S.base.val + s.val.length)
    (alloc : s.val.length ≤ Std.Usize.max / 2)
    (reach : let x := delta w.val r.r_addend.val (S.job.addr.val + r.r_offset.val);
             -2^31 ≤ x ∧ x < 2^31) :
    ∃ u, Executed M I look S l s rs first stop r w u := by
  obtain ⟨u,slow,ran,_,_,_,patch,_⟩ :=
    transfer M false I false s settled ordinary kind symbol lo hi inside alloc reach
  have room := (checked r S.base s lo hi inside alloc).2.1
  have stores := fieldStores room (by rw [Apply.little_length]) patch
  have step : Apply.Turn M false I look S rs first stop l l false false s u
      (fieldPiece (localOff r S.base).val u) :=
    ⟨r,read,stores,.inr ⟨false,slow,ran,by simpa using next⟩⟩
  have turns := Apply.Turns.turn (stop := stop) (by omega) step (.done (Nat.le_refl _))
  exact ⟨u,slow,ran,turns.run,patch,stores⟩

private theorem outside {ws : Stores} {i : Nat}
    (away : ∀ x ∈ ws, x.1 ≠ i) (b : ByteArray) :
    (write b ws).data[i]? = b.data[i]? := by
  induction ws generalizing b with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (fun y m => away y (List.mem_cons_of_mem _ m)) (store b x)).trans
      (Array.getElem?_setIfInBounds_ne (away x List.mem_cons_self))

private theorem inside {ps : Apply.Pieces} (writes : Apply.Stores s ps u)
    {p i : Nat} {b : ByteArray} (room : p+s.val.length ≤ b.size) (lt : i < s.val.length) :
    (write b (contribution p s ps)).data[p+i]? = (LinkBytes.bytes u.val).data[i]? := by
  exact slice (one := ⟨contribution p s ps,[]⟩) (initial := b)
    (s := LinkBytes.bytes s.val) (before := []) (later := []) (edits := edits ps)
    (fun _ _ => rfl) (by simp [contribution]) (by rwa [LinkBytes.bytes_size])
    (by simp) (DriverWriters.puts writes.puts).1 i (by rwa [LinkBytes.bytes_size])

/-- Emitting the returned slice (the serial caller) and copying then
editing (the committed-field trace) have equal effects on every fitting
mapping. No assertion about equal event counts or schedules is needed. -/
theorem sameWrite {ps : Apply.Pieces} (writes : Apply.Stores s ps u)
    {p : Nat} {b : ByteArray} (room : p+s.val.length ≤ b.size) :
    write b (DriverWriters.emit p (LinkBytes.bytes u.val).data.toList) =
      write b (contribution p s ps) := by
  have direct := Apply.Stores.none u
  have full : contribution p u [] = DriverWriters.emit p (LinkBytes.bytes u.val).data.toList := by
    simp [contribution,shift,edits,DriverWriters.stores]
  rw [← full]
  apply ByteArray.ext
  apply Array.ext_getElem?
  intro j
  have size := writes.size
  by_cases hit : p ≤ j ∧ j < p+s.val.length
  · rw [show j = p+(j-p) by omega,inside direct (by omega) (by omega),inside writes room (by omega)]
  · rw [outside (fun x m => by have := interval direct x m; omega),
        outside (fun x m => by have := interval writes x m; omega)]

#print axioms fallback
#print axioms sameWrite
end DriverPcPatch
