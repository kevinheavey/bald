import LinkStorageStep

/-! Match every emitted pair to its zero-fill contribution, including
the leading padding of an existing block and the exact end cursor. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkObjects LinkReference.Packing Relr.Dynamic.Place
open LinkResolve (Common)
namespace LinkReference.Storage
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

abbrev Index := Nat → Std.U32

def request (id : Index) (c : Common) : Row :=
  (id c.defn.sectionId,scalar c.size,scalar c.alignment)

def describe (id : Index) (base : Nat) (p : Piece) :=
  (id p.part.block.id,p.addr - base)

def entries (v : Offsets) := v.val.map fun p => (p.1,p.2.val)

def Valid (base : Nat) (c : Common) :=
  c.size < bound ∧ c.alignment ∣ maxAlignment ∧ c.alignment ∣ base

private theorem relative {base : Nat} {c : Common} (ok : Valid base c)
    (opt : LinkOptions) (x : Nat) :
    start (commonPart opt c) (base+x) = base + roundTo c.alignment x := by
  have pos := valid_pos (Native.valid_align ok.2.1)
  have abs := Native.multiple (Nat.le_add_right base x) pos ok.2.2
  have rel := Native.multiple (Nat.zero_le x) pos (dvd_zero c.alignment)
  simp only [Nat.add_sub_cancel_left] at abs
  simp only [Nat.sub_zero,Nat.zero_add] at rel
  change roundTo (max 1 c.alignment) (base+x) = _
  rw [Nat.max_eq_right pos,← rel,abs]

private theorem walk (opt : LinkOptions) (id : Index) (base : Nat)
    (cs : List Common) (valid : ∀ c ∈ cs, Valid base c) (it : Iter)
    (trace : IteratorStream.Reads next it (cs.map (request id)))
    (v : Offsets) (x a : Std.U64)
    (space : v.val.length + cs.length ≤ Std.Usize.max)
    (fits : finish (base+x.val) (cs.map (commonPart opt)) [] < bound) :
    ∃ w y z, CommonPack.pack_checked_loop it v x a = ok (some (y,z),w) ∧
      entries w = entries v ++ (place (base+x.val) (cs.map (commonPart opt)) []).map (describe id base) ∧
      base + y.val = finish (base+x.val) (cs.map (commonPart opt)) [] ∧
      z.val = (cs.map Common.alignment).foldl max a.val := by
  induction cs generalizing it v x a with
  | nil =>
    cases trace with
    | nil stop =>
      refine ⟨v,x,a,?_,by simp [place],rfl,rfl⟩
      unfold CommonPack.pack_checked_loop
      rw [loop.eq_def]
      simp [last stop]
  | cons c cs ih =>
    have h := valid c List.mem_cons_self
    rw [List.map_cons] at trace
    cases trace with
    | @cons _ j _ _ read tail =>
      have size := Native.scalar_ok h.1
      have align := Native.scalar_ok
        ((Nat.le_of_dvd (by decide : 0 < maxAlignment) h.2.1).trans_lt (by decide))
      simp only [List.map_cons,finish,List.headD_nil,List.tail_nil,Nat.add_zero,relative h] at fits
      have room := (advances ..).trans_lt fits
      change base + roundTo c.alignment x.val + c.size < bound at room
      rw [List.length_cons] at space
      unfold request at read
      have run := step read v x a (by rw [align]; exact h.2.1) (by omega)
      simp only [align,size,ite_eq_left (show roundTo c.alignment x.val + c.size < bound by omega)] at run
      obtain ⟨w,y,z,call,data,hy,hz⟩ := run
      have vl := congrArg List.length data
      simp only [List.length_map,List.length_append,List.length_cons,List.length_nil] at vl
      have endPos : base + y.val = base + roundTo c.alignment x.val + c.size := by omega
      obtain ⟨ws,ys,zs,rest,ds,ey,ez⟩ := ih (fun d m => valid d (List.mem_cons_of_mem _ m))
        j tail w y z (by omega) (by rwa [endPos])
      rw [endPos] at ds ey
      refine ⟨ws,ys,zs,?_,?_,?_,?_⟩
      · unfold CommonPack.pack_checked_loop at rest ⊢
        rw [loop.eq_def]
        simp only [call,bind_ok]
        exact rest
      · change entries w = entries v ++ [_] at data
        rw [ds,data]
        simp only [List.map_cons,place,List.headD_nil,List.tail_nil,Nat.add_zero,relative h]
        simp [describe,commonPart]
      · simp only [List.map_cons,finish,List.headD_nil,Nat.add_zero,List.tail_nil,relative h]
        exact ey
      · simp only [List.map_cons,List.foldl_cons,ez,hz]

def block (id : Index) (cs : List Common) (room : cs.length ≤ Std.Usize.max) : Slice Row :=
  .from (cs.map (request id)) (by simpa)

/-- The selected block may follow other BSS. Its order and the global
IDs are supplied by the caller. Every offset and the returned size and
alignment are computed by the production loop. -/
theorem packed {r : Request} {j : Job} (ready : prepare r = .ok j)
    {allocated : List Common}
    (merged : Selection.allocate (LinkResolve.unmasked j.source.input) = ok allocated)
    (cs : List Common) (kept : cs ⊆ allocated)
    (id : Index) (base : Nat) (aligned : ∀ c ∈ cs, c.alignment ∣ base)
    (v : Offsets) (x : Std.U64) (space : v.val.length + cs.length ≤ Std.Usize.max)
    (fits : finish (base+x.val) (cs.map (commonPart j.options)) [] < bound) :
    ∃ w y z, CommonPack.pack_checked (block id cs (by omega)) x v = ok (some (y,z),w) ∧
      entries w = entries v ++ (place (base+x.val) (cs.map (commonPart j.options)) []).map (describe id base) ∧
      base + y.val = finish (base+x.val) (cs.map (commonPart j.options)) [] ∧
      z.val = (cs.map Common.alignment).foldl max 1 := by
  rw [Selection.allocate_ok ready,Result.ok.injEq] at merged
  subst allocated
  have valid : ∀ c ∈ cs, Valid base c := by
    intro c m
    obtain ⟨⟨⟨d,mem,size⟩,_⟩,⟨⟨e,hit,align⟩,_⟩⟩ := LinkResolve.maxima (kept m)
    exact ⟨size ▸ (Selector.representable ready mem).1,align ▸ (Selector.representable ready hit).2.1,aligned c m⟩
  simp only [CommonPack.pack_checked,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    bind_ok]
  refine walk j.options id base cs valid _ ?_
    v x 1#u64 space fits
  simpa only [block,Slice.from_val] using IteratorStream.slice (block id cs (by omega))

end LinkReference.Storage
