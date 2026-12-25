import FrameThreads

/-! The records of a static x86-64 link after `write_records`, in the words of the claim about unwinding. -/
open Aeneas Aeneas.Std Result
open bald_output_eh_record bald_output_eh_record.runs
open FrameWriteRun (spans collects rowsOf Source Holds Renders Reaches)
open FrameWrittenRun (Shows)
open FrameThreads (Whole Shared)
namespace FrameThreadPlaces
variable {σ : Type} [Foreign σ] [Calls σ]

theorem spots_end : ∀ (ps : List FrameImage.Piece) (at_ j off : Nat) (p), (FrameImage.spots at_ ps)[j]? = some (off,p) →
    off+p.size ≤ at_+(ps.map FrameImage.Piece.size).sum
  | [], _, _, _, _, h => by simp [FrameImage.spots] at h
  | q :: ps, at_, 0, off, p, h => by
    simp only [FrameImage.spots,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    simp only [List.map_cons,List.sum_cons]; omega
  | q :: ps, at_, j+1, off, p, h => by
    have := spots_end ps (at_+q.size) j off p (by simpa [FrameImage.spots] using h)
    simp only [List.map_cons,List.sum_cons]; omega

/-- **On any number of threads, the records `ps` are in their places afterwards**, and the rows of the table are theirs, in order.
Bytes after them, such as the terminator, stay or become zero. -/
theorem threads_exact (linked : FrameRender.Linked σ) (shared : Shared σ) (par : bald_par.Par) {c : FragContext (σ := σ)} (fixed : FrameWriter.Static c)
    (whole : Whole c.layout.eh) {frags : alloc.vec.Vec bald_layout_script_types.Frag} (all : c.layout.eh.frags = frags) (ps : List FrameImage.Piece)
    (places : frags.val.map (fun f => (f.out_off.val,f.len.val)) = (FrameImage.spots 0 ps).map (fun s => (s.1,s.2.size)))
    (sources : ∀ (i off : Nat) f p, frags.val[i]? = some f → (FrameImage.spots 0 ps)[i]? = some (off,p) → Source c f p)
    (header preserve : Bool) (out : Slice Std.U8) (len : (ps.map FrameImage.Piece.size).sum ≤ out.val.length) (size : c.layout.eh.size.val = out.val.length) :
    ∃ r out', write_records par c header preserve out = ok (r,out') ∧ out'.val.length = out.val.length ∧
      (∀ e, r = .Err e → ∃ s ∈ FrameImage.spots 0 ps, ¬Reaches (c.osec.addr.val+c.layout.eh.base.val) s.1 s.2) ∧ ∀ rows slots, r = .Ok (rows,slots) →
      FrameImage.Placed (c.osec.addr.val+c.layout.eh.base.val) 0 ps (out'.val.take (ps.map FrameImage.Piece.size).sum) ∧
      (header = true → collects c = true → rows.val.map (fun t => (t.1.val,t.2.val)) =
        (FrameImage.pieceRows (c.osec.addr.val+c.layout.eh.base.val) (FrameImage.spots 0 ps)).map fun r => (r.span.start,r.fde)) ∧
      (∀ s ∈ FrameImage.spots 0 ps, Reaches (c.osec.addr.val+c.layout.eh.base.val) s.1 s.2) ∧
      ∀ k < out.val.length, (ps.map FrameImage.Piece.size).sum ≤ k → FrameSplit.Kept out.val out'.val k := by
  have isFrags : frags.deref.val = frags.val := alloc.vec.Vec.from_val _ _
  have back (i off : Nat) (p) (h : (FrameImage.spots 0 ps)[i]? = some (off,p)) : ∃ f, frags.val[i]? = some f ∧ f.out_off.val = off ∧ f.len.val = p.size := by
    have := congrArg (·[i]?) places
    simp only [List.getElem?_map,h,Option.map_some] at this
    obtain ⟨f,got,is⟩ := Option.map_eq_some_iff.mp this
    simp only [Prod.mk.injEq] at is
    exact ⟨f,got,is⟩
  have pair (i : Nat) (f) (h : frags.val[i]? = some f) : ∃ p, (FrameImage.spots 0 ps)[i]? = some (f.out_off.val,p) := by
    have := congrArg (·[i]?) places
    simp only [List.getElem?_map,h,Option.map_some] at this
    obtain ⟨⟨off,p⟩,got,is⟩ := Option.map_eq_some_iff.mp this.symm
    simp only [Prod.mk.injEq] at is
    obtain ⟨rfl,_⟩ := is
    exact ⟨p,got⟩
  have small : out.val.length < 2^64 := by
    have := out.property
    have : Std.Usize.max < 2^UScalarTy.Usize.numBits := by scalar_tac
    have : 2^UScalarTy.Usize.numBits ≤ 2^64 := Nat.pow_le_pow_right (by decide) (by
      change System.Platform.numBits ≤ 64
      rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  have fits : FrameRuns.Fits out.val.length 0 (spans frags.deref) := by
    refine FrameWriteRun.spots_fit _ ps 0 _ (by omega) small ?_
    rw [← places,spans,List.map_map,isFrags]
    refine List.map_congr_left fun f _ => ?_
    simp
  let Good (f : bald_layout_script_types.Frag) (v : List Std.U8 × List (Std.U64 × Std.U64)) : Prop := ∀ (i : Nat) p, frags.val[i]? = some f →
    (FrameImage.spots 0 ps)[i]? = some (f.out_off.val,p) → 0 < f.len.val ∧ (∀ (part : Slice bald_layout_script_types.Frag) (j : Nat), part.val[j]? = some f →
        Renders c part (collects c) j f.len.val v.1 v.2 (Reaches (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val p)
          (¬Reaches (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val p)) ∧
      Holds (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val p v.1 ∧
      (collects c = true → v.2.map (fun t => (t.1.val,t.2.val)) =
        (p.row (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val).toList.map fun r => (r.span.start,r.fde))
  have some_ : ∀ f, ∃ v, Good f v := by
    intro f
    by_cases m : f ∈ frags.val
    · obtain ⟨i,h⟩ := List.getElem?_of_mem m
      obtain ⟨p,got⟩ := pair i f h
      obtain ⟨_,more,bytes,new,a,b,d⟩ := FrameWriteRun.renders_any linked fixed (collect := collects c) (sources i _ f p h got)
      refine ⟨(bytes,new),fun j q h' got' => ?_⟩
      have one : i = j := by
        have at_ (k : Nat) (h : frags.val[k]? = some f) : (spans frags.deref)[k]? = some (f.out_off,core.convert.num.FromU64U32.from f.len) := by simp [spans,isFrags,h]
        have wide_ (x : Std.U32) : (core.convert.num.FromU64U32.from x).val = x.val := by simp
        rcases Nat.lt_trichotomy i j with lt | e | lt
        · have := FrameRuns.apart fits i j _ _ lt (at_ i h) (at_ j h'); simp only [wide_] at this; omega
        · exact e
        · have := FrameRuns.apart fits j i _ _ lt (at_ j h') (at_ i h); simp only [wide_] at this; omega
      subst one
      have := got.symm.trans got'
      simp only [Option.some.injEq,Prod.mk.injEq,true_and] at this
      subst this
      exact ⟨more,a,b,d⟩
    · exact ⟨([],[]),fun i p h => (m (List.mem_of_getElem? h)).elim⟩
  choose v good using some_
  have shows_ (part : Slice bald_layout_script_types.Frag) (i : Nat) f (h : part.val[i]? = some f) (m : f ∈ frags.val) :
      Shows c part (collects c) i f.len.val (fun a => a = (v f).1 ∧ ∀ (i : Nat) p, frags.val[i]? = some f →
        (FrameImage.spots 0 ps)[i]? = some (f.out_off.val,p) → Reaches (c.osec.addr.val+c.layout.eh.base.val) f.out_off.val p) (v f).2
      (∃ s ∈ FrameImage.spots 0 ps, ¬Reaches (c.osec.addr.val+c.layout.eh.base.val) s.1 s.2) := by
    obtain ⟨j,hj⟩ := List.getElem?_of_mem m
    obtain ⟨p,got⟩ := pair j f hj
    obtain ⟨more,a,_⟩ := good f j p hj got
    have own := a part i h
    refine ⟨fun _ _ x y => x.1.trans y.1.symm,fun _ x => by rw [x.1]; exact own.size,more,own.short,fun record w out is ready len room => ?_⟩
    obtain ⟨q,w',out',ran,len',bad,done_⟩ := own.render record w out is ready len room
    refine ⟨q,w',out',ran,len',fun e no => ⟨(bad e no).1,_,List.mem_of_getElem? got,(bad e no).2⟩,fun yes => ?_⟩
    obtain ⟨x,y,z,_⟩ := done_ yes
    exact ⟨x,⟨y,fun k p' hk got' => ((good f k p' hk got').2.1 part i h |>.render record w out is ready len room).elim fun _ h' => by
      obtain ⟨_,_,ran',_,_,done'⟩ := h'
      rw [ran] at ran'
      simp only [ok.injEq,Prod.mk.injEq] at ran'
      obtain ⟨rfl,_,_⟩ := ran'
      exact (done' yes).2.2.2⟩,z⟩
  obtain ⟨r,out',run,len',far,done_⟩ := FrameThreads.records_exact linked shared par fixed.alone fixed.arch whole all shows_ header preserve out size fits
  refine ⟨r,out',run,len',fun e no => by obtain ⟨_,_,w⟩ := far e no; exact w,fun rows slots yes => ?_⟩
  obtain ⟨table,bytes,others⟩ := done_ rows slots yes
  have within (j off : Nat) p (h : (FrameImage.spots 0 ps)[j]? = some (off,p)) : off+p.size ≤ (ps.map FrameImage.Piece.size).sum := by
    simpa using spots_end ps 0 j off p h
  refine ⟨?_,?_,fun ⟨off,p⟩ hs => ?_,fun k lt after_ => others k lt fun f m ⟨_,high⟩ => ?_⟩
  rotate_right
  · obtain ⟨j,h⟩ := List.getElem?_of_mem m
    obtain ⟨p,got⟩ := pair j f h
    obtain ⟨f',h',_,size'⟩ := back j _ p got
    rw [h] at h'
    cases h'
    have := within j _ p got
    omega
  · have := FrameWriteRun.gathered (c.osec.addr.val+c.layout.eh.base.val) (out'.val.take (ps.map FrameImage.Piece.size).sum) ps 0 (by rw [List.length_take]; omega) fun j off p h => ?_
    · simpa using this
    have low := within j off p h
    obtain ⟨f,got,rfl,same⟩ := back j off p h
    obtain ⟨_,a,b,_⟩ := good f j p got h
    have own := a frags.deref j (by rw [isFrags]; exact got)
    refine ⟨_,own.size.trans same,b,fun t lt => ?_⟩
    rw [List.getElem?_take_of_lt (by omega),← (bytes f (List.mem_of_getElem? got)).1,List.getElem?_take_of_lt (by omega),List.getElem?_drop]
  · intro h wants
    have count : frags.val.length = ps.length := by
      have := congrArg List.length places
      have spots_ : ∀ (ps : List FrameImage.Piece) (at_ : Nat), (FrameImage.spots at_ ps).length = ps.length := by
        intro ps; induction ps with
        | nil => intro _; rfl
        | cons p ps ih => intro at_; simp [FrameImage.spots,ih]
      simpa [spots_] using this
    rw [table h,← FrameThreads.rows_all,count]
    refine FrameWriteRun.gathered_rows _ ps 0 _ fun j off p h => ?_
    obtain ⟨f,got,rfl,_⟩ := back j off p h
    simp only [got,Option.map_some,Option.getD_some]
    exact (good f j p got h).2.2.2 wants
  · obtain ⟨j,h⟩ := List.getElem?_of_mem hs
    obtain ⟨f,got,rfl,_⟩ := back j off p h
    exact (bytes f (List.mem_of_getElem? got)).2 j p got h

#print axioms threads_exact
end FrameThreadPlaces
