import DriverDeliveredHeadersNotes
import DriverWritersStatic
import DriverExtent
import LayoutStage

/-! The trace is in the order of the translated producers. The driver
groups the section directory with the symbols and commits the front
last. No producer receives the final file as an argument. -/
namespace DriverDeliveredHeaders
open Aeneas Aeneas.Std Result LinkRoutes DriverWriters HeaderStage BaldStage

abbrev Par := bald_output_program_headers.bald_par.Par

/-- Project just the bytes each producer writes. In particular the
symbol job is not asked to rewrite the gap before the section names. -/
def Projected (σ τ : Type) [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
    (par : Par) (w : Work) (old : Slice U8) (sym ns ts hs : Stores) : Prop :=
  ∃ (ps : alloc.vec.Vec NoteBytes.Piece) (noted mid filled symbols last : Slice U8),
    bald_output_notes.notes (σ := σ) w.notes w.own = ok ps ∧
    noted.val = ps.val.foldl lay old.val ∧
    bald_output_program_headers.write_elf_headers par noted w.layout w.shoff w.shnum = ok (.Ok (),mid) ∧
    bytesOf filled = write (bytesOf mid) sym ∧
    symbols.val = filled.val.drop w.base.val ∧
    bald_output_section_headers.write (σ := τ) symbols w.base w.tail w.plan w.tables = ok (.Ok (),last) ∧
    ns = noteStores ps.val ∧
    ts = sym ++ emit w.plan.shstrtab_off.val (octets (last.val.drop (w.plan.shstrtab_off.val - w.base.val))) ∧
    hs = emit 0 (octets (mid.val.take (64 + 56 * w.layout.phnum.val)))

variable {σ τ : Type} [bald_output_notes.Foreign σ] [bald_output_section_headers.Foreign τ]
  {par : Par} {w : Work} {old : Slice U8} {sym ns ts hs : Stores}

private theorem reprBytes (s : Slice U8) : (bytesOf s).data.toList = octets s.val := by
  simp [bytesOf,octets]

theorem sameBytes {u v : Slice U8} (e : bytesOf u = bytesOf v) : u = v := by
  have eq := congrArg (fun b : ByteArray => b.data.toList) e
  rw [reprBytes,reprBytes] at eq
  apply Slice.ext
  apply List.map_injective_iff.mpr _ eq
  intro b c h
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8,UInt8.toNat_ofNat'] at this
  scalar_tac

theorem unique {ns' ts' hs'}
    (h : Projected σ τ par w old sym ns ts hs)
    (k : Projected σ τ par w old sym ns' ts' hs') :
    ns = ns' ∧ ts = ts' ∧ hs = hs' := by
  obtain ⟨ps,u,v,f,s,l,a,b,c,d,e,g,rfl,rfl,rfl⟩ := h
  obtain ⟨ps',u',v',f',s',l',a',b',c',d',e',g',rfl,rfl,rfl⟩ := k
  obtain rfl : ps = ps' := by simpa using a.symm.trans a'
  obtain rfl : u = u' := Slice.ext _ _ (b.trans b'.symm)
  obtain rfl : v = v' := by simpa using c.symm.trans c'
  obtain rfl : f = f' := sameBytes (d.trans d'.symm)
  obtain rfl : s = s' := Slice.ext _ _ (e.trans e'.symm)
  obtain rfl : l = l' := by simpa using g.symm.trans g'
  exact ⟨rfl,rfl,rfl⟩

/-- The two emitted ranges are separated by the split. This also
covers an empty directory or a symbol list with repeated edits. -/
theorem separated {x s a n} (ready : HeaderClaims.Ready τ x w s a n)
    (later : ∀ z ∈ sym, w.base.val ≤ z.1)
    (h : Projected σ τ par w old sym ns ts hs) :
    ∀ z ∈ ts, ∀ u ∈ hs, z.1 ≠ u.1 := by
  obtain ⟨_,_,mid,_,_,_,_,_,_,_,_,_,_,rfl,rfl⟩ := h
  intro z mz u mu
  have lo : w.base.val ≤ z.1 := by
    rcases List.mem_append.mp mz with m | m
    · exact later _ m
    · exact (HeaderPlan.gives ready.shaped).1.start.trans (emit_range m).1
  have hi := (emit_range mu).2
  simp only [octets,List.length_map,List.length_take,Nat.zero_add] at hi
  have bound := ready.given.described.headers.trans ready.given.sorted.1
  omega

private theorem front {b : ByteArray} {l pre : List U8} {n : Nat}
    (rep : b.data.toList = octets l) (len : pre.length = n) (fits : n ≤ l.length) :
    (write b (emit 0 (octets ((pre ++ l.drop n).take n)))).data.toList =
      octets (pre ++ l.drop n) := by
  rw [List.take_left' len,splice rep _ _ (by omega),len]
  simp

private theorem directory {m f : Slice U8} {end_ base : Nat} {part : List U8}
    (fill : bytesOf f = write (bytesOf m) sym)
    (later : ∀ x ∈ sym, base ≤ x.1) (lo : base ≤ end_)
    (len : end_ + part.length = f.val.length) :
    (write (bytesOf m) (sym ++ emit end_ (octets part))).data.toList =
      octets (m.val.take base ++ ((f.val.drop base).take (end_ - base) ++ part)) := by
  have early := before (b := bytesOf m) later
  rw [← fill,reprBytes,reprBytes] at early
  rw [write_append,← fill,splice (reprBytes f) _ _ (by omega),len,List.drop_length,List.append_nil]
  have cut : f.val.take end_ = f.val.take base ++ (f.val.drop base).take (end_ - base) := by
    rw [← List.take_add,Nat.add_sub_of_le lo]
  rw [cut,List.append_assoc]
  simp only [octets,List.map_append,List.map_take] at early ⊢
  rw [early]

/-- For arbitrary initial contents, the translated calls succeed and
determine the exact effects of their own projected stores. -/
theorem produce (par : Par) (g : NoteBytes.Grows σ)
    {x s a n} (ready : HeaderClaims.Ready τ x w s a n)
    (sites : LayoutStage.Sited s.outputs a)
    (size : old.val.length = n) (later : ∀ z ∈ sym, w.base.val ≤ z.1) :
    ∃ ns ts hs, Projected σ τ par w old sym ns ts hs ∧
      ∃ new, Made σ τ par w old new ∧
        bytesOf new = write (write (write (bytesOf old) ns) ts) hs := by
  have set : Settled w s a n := ⟨ready.given,sites.files⟩
  have ends := (HeaderPlan.gives ready.shaped).1
  obtain ⟨ps,r1,_⟩ := NoteBytes.written g set.room
  have len := (noted_bytes g set size r1).1
  obtain ⟨noted,vn⟩ : ∃ u : Slice U8, u.val = ps.val.foldl lay old.val :=
    ⟨.from _ (by rw [len]; exact ready.mapped),by simp⟩
  have d := set.described
  obtain ⟨low,_,top⟩ := set.sorted
  obtain ⟨positive,few⟩ := d.few
  obtain ⟨one,two,off⟩ := set.shape
  have space := d.headers.trans (low.trans top)
  obtain ⟨mid,h,rows,r2,vm,_,_,count,_⟩ := HeaderBytes.wrote d.static par noted w.shoff w.shnum
    positive (by omega) d.planned ⟨one,two⟩ off (by rw [vn,len]; exact space)
  have length : (HeaderBytes.ehdrBytes h ++ rows.flatMap HeaderBytes.phdrBytes).length =
      64 + 56 * w.layout.phnum.val := by
    rw [List.length_append,HeaderBytes.ehdr_length,HeaderBytes.table_length,count]
  have lm : mid.val.length = n := by
    rw [vm,List.length_append,length,List.length_drop,vn,len]; omega
  have sz : (write (bytesOf mid) sym).size = n := by rw [DriverExtent.write_size,size_of,lm]
  obtain ⟨filled,vf,lf⟩ := HeaderClaims.slice_of (write (bytesOf mid) sym) (sz.symm ▸ ready.mapped)
  rw [sz] at lf
  obtain ⟨symbols,vs⟩ : ∃ u : Slice U8, u.val = filled.val.drop w.base.val :=
    ⟨.from (filled.val.drop w.base.val) (by rw [List.length_drop,lf]; exact (Nat.sub_le n w.base.val).trans ready.mapped),by simp⟩
  have ls : symbols.val.length = mid.val.length - w.base.val := by rw [vs,List.length_drop,lf,lm]
  have start := ends.start
  have apart := ends.apart
  have finish := ends.finish
  obtain ⟨last,rs,r3,table,vl⟩ := SectionBytes.wrote (σ := τ) symbols w.base w.tail w.plan w.tables
    ready.returns ends.arch ends.named ends.valid ends.few ends.sources start apart
    (by rw [ls,lm]; omega)
  let part := w.plan.shstrtab.val ++
    List.replicate (w.plan.shoff.val - w.plan.shstrtab_off.val - w.plan.shstrtab.val.length) 0#u8 ++
    rs.flatMap SectionBytes.shdrBytes
  have lp : w.plan.shstrtab_off.val + part.length = filled.val.length := by
    simp only [part,List.length_append,List.length_replicate,SectionBytes.table_length,
      SectionBytes.counted table,lf]
    omega
  have lastEq : last.val = (filled.val.drop w.base.val).take (w.plan.shstrtab_off.val - w.base.val) ++ part := by
    rw [vl,vs]; simp only [part,List.append_assoc]
  have cut : ((filled.val.drop w.base.val).take (w.plan.shstrtab_off.val - w.base.val)).length =
      w.plan.shstrtab_off.val - w.base.val := by rw [List.length_take,List.length_drop]; omega
  have total : (mid.val.take w.base.val ++ last.val).length = n := by
    rw [List.length_append,lastEq,List.length_append,cut,List.length_take,lm]; omega
  let new : Slice U8 := .from (mid.val.take w.base.val ++ last.val) (total.symm ▸ ready.mapped)
  have vnew : new.val = mid.val.take w.base.val ++ last.val := by simp [new]
  have trace : Projected σ τ par w old sym (noteStores ps.val)
      (sym ++ emit w.plan.shstrtab_off.val (octets (last.val.drop (w.plan.shstrtab_off.val - w.base.val))))
      (emit 0 (octets (mid.val.take (64 + 56 * w.layout.phnum.val)))) :=
    ⟨ps,noted,mid,filled,symbols,last,r1,vn,r2,vf,vs,r3,rfl,rfl,rfl⟩
  refine ⟨_,_,_,trace,
    new,⟨ps,noted,mid,symbols,last,r1,vn,r2,ls,r3,vnew⟩,?_⟩
  rw [← write_comm (separated ready later trace)]
  have nr : (write (bytesOf old) (noteStores ps.val)).data.toList = octets noted.val := by
    rw [vn]; exact notes (reprBytes old) (len.trans size.symm)
  have fr : write (write (bytesOf old) (noteStores ps.val))
      (emit 0 (octets (mid.val.take (64 + 56 * w.layout.phnum.val)))) = bytesOf mid := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [reprBytes,vm]
    exact front nr length (by rw [vn,len]; exact space)
  apply ByteArray.ext
  apply Array.toList_inj.mp
  rw [reprBytes,vnew,fr,lastEq,List.drop_left' cut]
  exact (directory vf later start lp).symm

#print axioms unique
#print axioms separated
#print axioms produce
end DriverDeliveredHeaders
