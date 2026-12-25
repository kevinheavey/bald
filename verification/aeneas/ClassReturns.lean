import ClassSteps

/-! `classify_object` returns. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun ParseReturns
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
open bald_section_class (SectionClass)
open core.slice.iter (IterMut)
open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut)
-- Each overflow mode needs one of two tactics.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The parts of the classification that are not translated return, and so does the function that guesses where a section goes. -/
class QuietClasses (σ : Type) [Foreign σ] [Calls σ] : Prop where
  hinter : ∀ s, Yields (bald_input_storage.LinkStorage.section_hinter (σ := σ) s) fun o => ∀ p, o = some p → ∀ a b c d e, Returns (p.2 a b c d e)
  /-- Rayon has at most 65535 threads. -/
  threads : Yields (threads (σ := σ)) fun n => n.val ≤ 65535

theorem chunk_returns [QuietClasses σ] {n} : Returns (chunk_len (σ := σ) n) := by
  unfold chunk_len
  obtain ⟨threads,run,few⟩ := QuietClasses.threads (σ := σ)
  refine step ⟨threads,run⟩ fun t again => ?_
  cases same (run.symm.trans again)
  refine step (m := if n ≥ PARALLEL_SECTIONS then ok (decide (threads > 1#usize)) else ok false) (either (fun _ => value) fun _ => value) fun b tested_ => ?_
  cases b with
  | false => exact ⟨none,rfl⟩
  | true =>
    have many : 1 < threads.val := by
      obtain ⟨_,yes⟩ | ⟨_,no⟩ := ParseRun.tested tested_
      · have : threads > 1#usize := by simpa using same yes
        simpa using this
      · cases same no
    unfold core.bool.Bool.then
    refine step ?_ fun _ _ => value
    dsimp only [chunk_len.closure.Insts.CoreOpsFunctionFnOnceTupleUsize]
    unfold chunk_len.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once
    dsimp only [Std.uncurry]
    obtain ⟨four,run,wrap,is⟩ := Straight.timesSize threads 4#usize (by scalar_tac)
    first
      | (refine step ⟨four,run⟩ fun f again => ?_
         cases same (run.symm.trans again))
      | (rw [wrap]
         refine step ⟨four,rfl⟩ fun f again => ?_
         cases same again)
    have is : four.val = threads.val*4 := is
    exact step (specified (core.num.Usize.div_ceil.spec n four (by omega))) fun _ _ => value

attribute [returns ↓] chunk_returns

theorem summary_yields : Yields Summary.Insts.CoreDefaultDefault.default fun s => s.link_order_sections.val = [] := by
  unfold Summary.Insts.CoreDefaultDefault.default
  refine Yields.step (by unfold bald_section_class.features.NameFlags.Insts.CoreDefaultDefault.default; exact value) fun _ _ => ?_
  refine Yields.step ⟨_,rfl⟩ fun _ _ => ?_
  refine Yields.next (Q := fun v => v.val = []) ⟨_,rfl,rfl⟩ fun _ _ none_ => Yields.value none_

theorem range_returns [Quiet σ] {q : Inputs (σ := σ)} {first : Std.Usize} {classes : Slice SectionClass} {hints}
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths first.val classes.val.length hints) :
    Returns (classify_range (σ := σ) q first classes hints) := by
  unfold classify_range
  obtain ⟨sum,fresh,none_⟩ := summary_yields
  refine step ⟨sum,fresh⟩ fun sum' again => ?_
  cases same (fresh.symm.trans again)
  refine step ⟨_,rfl⟩ fun p opened => ?_
  cases same opened
  refine step ⟨_,rfl⟩ fun p counted => ?_
  cases same counted
  refine step ?_ fun r _ => by obtain ⟨_,_,_⟩ := r; exact value
  unfold classify_range_loop
  have top := classes.property
  refine looped (fun p => p.1.iter.slice.val.length = classes.val.length ∧ Keeps classes.val.length p.2.1 ∧ p.1.count.val = p.1.iter.i ∧
      p.1.iter.i ≤ classes.val.length ∧ p.2.2.1 = q.hinter ∧ p.2.2.2.1.val.length = hints.val.length ∧
      p.2.2.2.2.link_order_sections.val.length ≤ p.1.iter.i) (fun p => classes.val.length - p.1.iter.i) ?_ ?_ _
    ⟨rfl,fun _ is => is,rfl,Nat.zero_le _,rfl,rfl,by simp [none_]⟩
  · rintro ⟨it,back,o,hs,sum⟩ ⟨size,keeps,count,upto,own,wide,links⟩
    dsimp only at size keeps count upto own wide links ⊢
    subst own
    exact range_step_returns size count ⟨fits.tables,fun p has => ⟨wide ▸ (fits.hint p has).1,(fits.hint p has).2⟩,fits.placed,fits.named⟩
      fun (more : it.iter.i < classes.val.length) => by omega
  · rintro ⟨it,back,o,hs,sum⟩ y ⟨size,keeps,count,upto,own,wide,links⟩ run
    dsimp only at size keeps count upto own wide links run
    obtain ⟨a,b,c,d,e,f,g,h⟩ := range_step_tells size keeps _ run
    have b : y.1.iter.i = it.iter.i + 1 := b
    have c : it.iter.i < classes.val.length := c
    have d : y.1.count.val = it.count.val + 1 := d
    refine ⟨⟨a,e,by omega,by omega,g.trans own,f.trans wide,by omega⟩,?_⟩
    show classes.val.length - y.1.iter.i < classes.val.length - it.iter.i
    omega

/-! ### Objects with 8192 sections or more -/

/-- A worker gets at least 1024 sections. -/
theorem chunk_pos {n per} (h : chunk_len (σ := σ) n = ok (some per)) : 0 < per.val := by
  unfold chunk_len at h
  peel h with t _t
  peel h with b _b
  unfold core.bool.Bool.then at h
  cases b with
  | false => cases same h
  | true =>
    dsimp only at h
    obtain ⟨p,made,h⟩ | h := show (∃ x, _ = ok x ∧ _) ∨ False from .inl (bind_ok.mp h)
    · cases same h
      unfold chunk_len.closure.Insts.CoreOpsFunctionFnOnceTupleUsize.call_once at made
      peel made with a _a
      peel made with b _b
      rw [← same made]
      unfold core.cmp.impls.OrdUsize.max
      split <;> scalar_tac
    · exact h.elim

/-- The number of link orders in a part. -/
def cost : Part → Nat
  | .Ok s => s.link_order_sections.val.length
  | .Err _ => 0

theorem mapped_as {α β γ : Type} {f : β → γ} {g : α → γ} {R : α → β → Prop} (eq : ∀ x y, R x y → f y = g x) {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : ys.map f = xs.map g := by
  induction h with
  | nil => rfl
  | cons one _ ih => simp [eq _ _ one,ih]

theorem costs {α β : Type} {f g : β → Nat} {R : α → β → Prop} (le : ∀ x y, R x y → f y ≤ g y) {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : (ys.map f).sum ≤ (ys.map g).sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons one _ ih => have := le _ _ one; simp; omega

/-- A numbered item is the one at its number. -/
theorem numbered_at {T : Type} {xs : List T} {ys : List (Std.Usize × T)} (items : ys.map (·.2) = xs) (places : ys.map (·.1.val) = List.range' 0 xs.length)
    {x} (at_ : x ∈ ys) : ∃ lt : x.1.val < xs.length, x.2 = xs[x.1.val] := by
  obtain ⟨n,lt,rfl⟩ := List.getElem_of_mem at_
  have long : ys.length = xs.length := by rw [← items,List.length_map]
  have number : ys[n].1.val = n := by
    have := congrArg (·[n]?) places
    simpa [List.getElem?_map,List.getElem?_eq_getElem lt,List.getElem?_range',long ▸ lt] using this
  have value : xs[ys[n].1.val]? = some ys[n].2 := by rw [number]; subst items; simp [List.getElem?_eq_getElem lt]
  obtain ⟨lt',is⟩ := List.getElem?_eq_some_iff.mp value
  exact ⟨lt',is.symm⟩

theorem piece_size {T : Type} {n : Nat} {s : Slice T} {i : Nat} (h : i < (bald_par.pieces n s).length) :
    (bald_par.pieces n s)[i].val.length = min n (s.val.length - i*n) := by
  rw [ParLaws.pieces_get]; simp

theorem piece_inside {T : Type} {n : Nat} {s : Slice T} {i : Nat} (pos : 0 < n) (h : i < (bald_par.pieces n s).length) : i*n < s.val.length := by
  rw [ParLaws.pieces_length] at h
  have := (Nat.lt_div_iff_mul_lt pos).mp h
  have swap := Nat.mul_comm i n
  omega

theorem pieces_total {T : Type} {n : Nat} (pos : 0 < n) (s : Slice T) : ((bald_par.pieces n s).map (·.val.length)).sum = s.val.length := by
  calc ((bald_par.pieces n s).map (·.val.length)).sum = ((bald_par.pieces n s).map (·.val)).flatten.length := by
        rw [List.length_flatten,List.map_map]; rfl
    _ = s.val.length := by rw [ParLaws.pieces_flatten n pos s]

/-- The number of the first section of a chunk, with and without overflow checks. -/
theorem chunk_start {i per : Std.Usize} {n : Nat} (h : i.val * per.val < n) (few : n ≤ Std.Usize.max) :
    Yields (i * per) (fun x => x.val = i.val * per.val) ∧ Yields (lift (Std.Usize.wrapping_mul i per)) fun x => x.val = i.val * per.val := by
  obtain ⟨r,run,wrap,is⟩ := Straight.timesSize i per (by omega)
  exact ⟨⟨r,run,is⟩,⟨r,by rw [wrap]; rfl,is⟩⟩

/-- What a worker gives back for the chunk `c` with the hints `h`. -/
theorem range_yields [Quiet σ] {q : Inputs (σ := σ)} {first : Std.Usize} {c : Slice SectionClass} {h}
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths first.val c.val.length h) :
    Yields (classify_range (σ := σ) q first c h) fun r => r.2.1.val.length = c.val.length ∧ r.2.2.val.length = h.val.length ∧ cost r.1 ≤ c.val.length := by
  obtain ⟨r,run⟩ := range_returns fits
  obtain ⟨_,size,wide,links⟩ := range_tells _ run
  refine ⟨r,run,size,wide,?_⟩
  cases is : r.1 with
  | Ok s => exact links s is
  | Err _ => exact Nat.zero_le _

theorem unhinted_yields [Quiet σ] {par} {q : Inputs (σ := σ)} {per : Std.Usize} {classes : Slice SectionClass} {hints parts} (pos : 0 < per.val)
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths 0 classes.val.length hints) (none_ : hints.val.length = 0)
    (long : parts.val.length = (bald_par.pieces per.val classes).length) :
    Yields (unhinted_chunks par q per classes parts) fun r => (r.2.val.map cost).sum ≤ classes.val.length := by
  rw [unhinted_is pos]
  have few := classes.property
  have most := parts.property
  obtain ⟨ys,run,items,places⟩ := ParLaws.numbered_ok ((bald_par.pieces per.val classes).zip parts.val) 0 (by simp; omega)
  obtain ⟨r,drive,all⟩ := ParLaws.gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
    (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice SectionClass) (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Part))
    (ParLaws.gives_zip (ParLaws.gives_chunks_mut par classes per) (ParLaws.gives_iter_mut par parts)) run
  obtain ⟨out,called,each_⟩ := ParLaws.each_ok (unhintedCall (q,per)) (fun x y => y.1.val.length = x.2.1.val.length ∧ cost y.2 ≤ y.1.val.length) ys fun x at_ => by
    obtain ⟨lt,is⟩ := numbered_at items places at_
    obtain ⟨i,c,p⟩ := x
    dsimp only at lt is
    rw [List.getElem_zip] at is
    cases is
    have lt' : i.val < (bald_par.pieces per.val classes).length := by simp at lt; omega
    have inside := piece_inside pos lt'
    have size := piece_size lt'
    unfold unhintedCall unhinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairMut4SliceSectionClassMut5ResultSummaryErrorTuple.call
    dsimp only
    refine Yields.next (by first | exact (chunk_start inside few).1 | exact (chunk_start inside few).2) fun first _ start => ?_
    refine Yields.next (Q := fun p => p.1.val.length = 0) ⟨_,rfl,rfl⟩ fun h _ zero => ?_
    obtain ⟨h,back⟩ := h
    dsimp only at zero ⊢
    refine Yields.next (range_yields ⟨fits.tables,fun p has => ⟨by have := (fits.hint p has).1; omega,(fits.hint p has).2⟩,by
      have := fits.placed; omega,fits.named⟩) fun r _ tells => ?_
    obtain ⟨part,c',h'⟩ := r
    exact Yields.value ⟨tells.1,by have := tells.2.2; have := tells.1; dsimp only at *; omega⟩
  have sizes : out.map (·.1.val.length) = (bald_par.pieces per.val classes).map (·.val.length) := by
    rw [mapped_as (g := fun x : Std.Usize × Slice SectionClass × Part => x.2.1.val.length) (fun _ _ h => h.1) each_]
    have : ys.map (fun x => x.2.1.val.length) = (ys.map (·.2)).map (fun x => x.1.val.length) := by simp
    rw [this,items]
    have : ((bald_par.pieces per.val classes).zip parts.val).map (fun x => x.1.val.length) =
        (((bald_par.pieces per.val classes).zip parts.val).map Prod.fst).map (·.val.length) := by simp
    rw [this,List.map_fst_zip (by omega)]
  have count : out.length = parts.val.length := by rw [long,← List.length_map (f := fun o : Slice SectionClass × Part => o.1.val.length),sizes,List.length_map]
  obtain ⟨a,left,_⟩ := ParLaws.lends_chunks_mut par classes per pos (out.map (·.1)) (by rw [List.map_map]; exact sizes)
  obtain ⟨b,right,is⟩ := ParLaws.lends_iter_mut par parts (out.map (·.2)) (by simpa using count)
  refine ⟨_,ParseRun.bind_ok.mpr ⟨r,drive,ParseRun.bind_ok.mpr ⟨out,by rw [all]; exact called,ParseRun.bind_ok.mpr ⟨⟨⟨a,b⟩⟩,?_,rfl⟩⟩⟩,?_⟩
  · unfold bald_par.LendsTwo.put
    exact ParseRun.bind_ok.mpr ⟨⟨a,b⟩,ParseRun.bind_ok.mpr ⟨a,left,ParseRun.bind_ok.mpr ⟨b,right,rfl⟩⟩,rfl⟩
  · dsimp only
    rw [is,List.map_map]
    exact Nat.le_trans (costs (fun _ _ h => h.2) each_) (by rw [sizes,pieces_total pos])

theorem hinted_yields [Quiet σ] {par} {q : Inputs (σ := σ)} {per : Std.Usize} {classes : Slice SectionClass} {hints parts} (pos : 0 < per.val)
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths 0 classes.val.length hints) (wide : hints.val.length = classes.val.length)
    (long : parts.val.length = (bald_par.pieces per.val classes).length) :
    Yields (hinted_chunks par q per classes hints parts) fun r => (r.2.2.val.map cost).sum ≤ classes.val.length := by
  rw [hinted_is pos]
  have few := classes.property
  have most := parts.property
  have even : (bald_par.pieces per.val hints).length = (bald_par.pieces per.val classes).length := by rw [ParLaws.pieces_length,ParLaws.pieces_length,wide]
  obtain ⟨ys,run,items,places⟩ := ParLaws.numbered_ok (((bald_par.pieces per.val classes).zip (bald_par.pieces per.val hints)).zip parts.val) 0 (by simp; omega)
  obtain ⟨r,drive,all⟩ := ParLaws.gives_enumerate (inst := rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
    (rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice SectionClass)
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U32)) (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Part))
    (ParLaws.gives_zip (ParLaws.gives_zip (ParLaws.gives_chunks_mut par classes per) (ParLaws.gives_chunks_mut par hints per)) (ParLaws.gives_iter_mut par parts)) run
  obtain ⟨out,called,each_⟩ := ParLaws.each_ok (hintedCall (q,per)) (fun x y => y.1.val.length = x.2.1.1.val.length ∧ y.2.1.val.length = x.2.1.2.val.length ∧
      cost y.2.2 ≤ y.1.val.length) ys fun x at_ => by
    obtain ⟨lt,is⟩ := numbered_at items places at_
    obtain ⟨i,⟨c,h⟩,p⟩ := x
    dsimp only at lt is
    rw [List.getElem_zip,List.getElem_zip] at is
    cases is
    have lt' : i.val < (bald_par.pieces per.val classes).length := by simp at lt; omega
    have inside := piece_inside pos lt'
    have size := piece_size lt'
    have size' := piece_size (even ▸ lt' : i.val < (bald_par.pieces per.val hints).length)
    unfold hintedCall hinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairPairMut5SliceSectionClassMut6SliceU32Mut7ResultSummaryErrorTuple.call
    dsimp only
    refine Yields.next (by first | exact (chunk_start inside few).1 | exact (chunk_start inside few).2) fun first _ start => ?_
    refine Yields.next (range_yields ⟨fits.tables,fun p has => ⟨by omega,(fits.hint p has).2⟩,by have := fits.placed; omega,fits.named⟩) fun r _ tells => ?_
    obtain ⟨part,c',h'⟩ := r
    exact Yields.value ⟨tells.1,tells.2.1,by have := tells.2.2; have := tells.1; dsimp only at *; omega⟩
  have firsts : ys.map (·.2.1) = (bald_par.pieces per.val classes).zip (bald_par.pieces per.val hints) := by
    have : ys.map (·.2.1) = (ys.map (·.2)).map Prod.fst := by simp
    rw [this,items,List.map_fst_zip (by simp; omega)]
  have sizes : out.map (·.1.val.length) = (bald_par.pieces per.val classes).map (·.val.length) := by
    rw [mapped_as (g := fun x : Std.Usize × (Slice SectionClass × Slice Std.U32) × Part => x.2.1.1.val.length) (fun _ _ h => h.1) each_]
    have : ys.map (fun x => x.2.1.1.val.length) = ((ys.map (·.2.1)).map Prod.fst).map (·.val.length) := by simp
    rw [this,firsts,List.map_fst_zip (by omega)]
  have sizes' : out.map (·.2.1.val.length) = (bald_par.pieces per.val hints).map (·.val.length) := by
    rw [mapped_as (g := fun x : Std.Usize × (Slice SectionClass × Slice Std.U32) × Part => x.2.1.2.val.length) (fun _ _ h => h.2.1) each_]
    have : ys.map (fun x => x.2.1.2.val.length) = ((ys.map (·.2.1)).map Prod.snd).map (·.val.length) := by simp
    rw [this,firsts,List.map_snd_zip (by omega)]
  have count : out.length = parts.val.length := by
    rw [long,← List.length_map (f := fun o : Slice SectionClass × Slice Std.U32 × Part => o.1.val.length),sizes,List.length_map]
  obtain ⟨a,left,_⟩ := ParLaws.lends_chunks_mut par classes per pos (out.map (·.1)) (by rw [List.map_map]; exact sizes)
  obtain ⟨b,mid,_⟩ := ParLaws.lends_chunks_mut par hints per pos (out.map (·.2.1)) (by rw [List.map_map]; exact sizes')
  obtain ⟨c,right,is⟩ := ParLaws.lends_iter_mut par parts (out.map (·.2.2)) (by simpa using count)
  refine ⟨_,ParseRun.bind_ok.mpr ⟨r,drive,ParseRun.bind_ok.mpr ⟨out,by rw [all]; exact called,ParseRun.bind_ok.mpr ⟨⟨⟨⟨a,b⟩,c⟩⟩,?_,rfl⟩⟩⟩,?_⟩
  · unfold bald_par.LendsThree.put
    refine ParseRun.bind_ok.mpr ⟨⟨⟨a,b⟩,c⟩,ParseRun.bind_ok.mpr ⟨⟨a,b⟩,?_,ParseRun.bind_ok.mpr ⟨c,right,rfl⟩⟩,rfl⟩
    exact ParseRun.bind_ok.mpr ⟨a,by rw [List.map_map]; exact left,ParseRun.bind_ok.mpr ⟨b,by rw [List.map_map]; exact mid,rfl⟩⟩
  · dsimp only
    rw [is,List.map_map]
    exact Nat.le_trans (costs (fun _ _ h => h.2.2) each_) (by rw [sizes,pieces_total pos])

theorem join_returns {it : alloc.vec.into_iter.IntoIter Part} {sum : Summary} (room : sum.link_order_sections.val.length + (it.val.map cost).sum ≤ Std.Usize.max) :
    Returns (classify_chunks_loop it sum) := by
  unfold classify_chunks_loop
  refine Yields.returns (P := fun _ => True) (Yields.loops (fun q => q.2.link_order_sections.val.length + (q.1.val.map cost).sum ≤ Std.Usize.max)
    (fun q => q.1.val.length) ?_ _ room)
  rintro ⟨it,sum⟩ room
  unfold classify_chunks_loop.body
  refine Yields.step (by unfold alloc.vec.into_iter.IteratorIntoIter.next; split <;> exact value) fun n next => ?_
  obtain ⟨o,it'⟩ := n
  obtain rfl | ⟨x,rfl,cut⟩ := vec_next next
  · exact Yields.value trivial
  dsimp only at room cut ⊢
  rw [cut,List.map_cons,List.sum_cons] at room
  refine Yields.step branch fun cf went => ?_
  obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp went
  · have own : cost (.Ok v) = v.link_order_sections.val.length := rfl
    dsimp only
    refine Yields.step (by unfold bald_section_class.features.NameFlags.union; through) fun _ _ => ?_
    have flat : (alloc.vec.Vec.deref v.link_order_sections).val = v.link_order_sections.val := by
      unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
    have joined : Yields (alloc.vec.Vec.extend_from_slice core.clone.CloneU32 sum.link_order_sections (alloc.vec.Vec.deref v.link_order_sections)) fun w =>
        w.val = sum.link_order_sections.val ++ v.link_order_sections.val := by
      obtain ⟨w,run,is⟩ := Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU32 sum.link_order_sections
        (alloc.vec.Vec.deref v.link_order_sections) (fun _ _ => rfl) (by rw [flat]; omega))
      exact ⟨w,run,is.trans (by rw [flat])⟩
    refine Yields.next joined fun w _ is => ?_
    refine Yields.step value fun _ _ => Yields.step value fun _ _ => Yields.value ⟨?_,by rw [cut]; simp⟩
    dsimp only
    rw [is,List.length_append]
    omega
  · exact Yields.step (by called) fun _ _ => Yields.value trivial

/-- The classification in chunks returns, however Rayon divides the chunks. -/
theorem chunks_returns [Quiet σ] {par} {q : Inputs (σ := σ)} {per : Std.Usize} {classes : Slice SectionClass} {hints} (pos : 0 < per.val)
    (fits : Fits q.relas q.hinter q.names.sections q.names.lengths 0 classes.val.length hints)
    (wide : hints.val.length = 0 ∨ hints.val.length = classes.val.length) : Returns (classify_chunks (σ := σ) par q per classes hints) := by
  unfold classify_chunks
  dsimp only
  refine Yields.returns (P := fun _ => True) ?_
  refine Yields.next (Straight.result (core.num.Usize.div_ceil.spec classes.len per (by omega))) fun count _ many => ?_
  have many : count.val = (bald_par.pieces per.val classes).length := by
    rw [many,ParLaws.pieces_length,Nat.ceilDiv_eq_add_pred_div]; simp
  obtain ⟨sum,fresh,none_⟩ := summary_yields
  refine Yields.next (Straight.result (alloc.vec.Vec.resize_with.constant _ _ count () (.Ok sum) (by
    unfold classify_chunks.closure.Insts.CoreOpsFunctionFnMutTupleResultSummaryError classify_chunks.closure.Insts.CoreOpsFunctionFnMutTupleResultSummaryError.call_mut
    exact ParseRun.bind_ok.mpr ⟨sum,fresh,rfl⟩))) fun parts _ made => ?_
  have long := made.2.trans many
  refine Yields.next (Q := fun b => b = decide (hints.val.length = 0)) ⟨_,rfl,by simp⟩ fun b _ is => ?_
  refine Yields.next (Q := fun r => (r.2.2.val.map cost).sum ≤ classes.val.length) (Yields.either (fun yes => ?_) fun no => ?_) fun r _ few => ?_
  · refine Yields.step ⟨_,rfl⟩ fun p opened => ?_
    cases same opened
    refine Yields.next (unhinted_yields pos fits (by simpa [is] using yes) long) fun r _ few => ?_
    exact Yields.value few
  · refine Yields.step ⟨_,rfl⟩ fun p opened => ?_
    cases same opened
    refine Yields.next (hinted_yields pos fits (wide.resolve_left (by simpa [is] using no)) long) fun r _ few => ?_
    exact Yields.value few
  obtain ⟨cs,hs,ps⟩ := r
  refine Yields.step ⟨sum,fresh⟩ fun sum' again => Yields.step ⟨_,rfl⟩ fun it turn => ?_
  cases same (fresh.symm.trans again)
  cases same turn
  have top := classes.property
  refine Yields.step (join_returns (by rw [none_]; dsimp only at few; simp only [List.length_nil]; omega)) fun _ _ => Yields.value trivial

/-- `classify_object` returns if the tables of the relocations lead to rows. -/
theorem classify_returns [Quiet σ] [QuietTables σ] [QuietClasses σ] {par storage} {q : Object (σ := σ)}
    (tables : ∀ i : Std.Usize, i.val < q.names.sections.val.length → Returns (bald_input_relocations.RelaTables.get q.relas i))
    (named : q.names.lengths.val.length = q.names.sections.val.length) : Returns (classify_object (σ := σ) par storage q) := by
  unfold classify_object
  refine step (by unfold SectionClass.Insts.CoreDefaultDefault.default; through) fun none_ _ => ?_
  refine step ⟨_,rfl⟩ fun classes made => ?_
  have size : classes.val.length = q.names.sections.val.length := by
    unfold bald_input_storage.LinkStorage.slice at made
    rw [← same made]; simp
  obtain ⟨hinter,found,guess⟩ := QuietClasses.hinter storage
  refine step ⟨hinter,found⟩ fun h again => ?_
  cases same (found.symm.trans again)
  refine step (either (fun _ => ⟨_,rfl⟩) fun _ => step ⟨_,rfl⟩ fun p _ => by obtain ⟨_,_⟩ := p; exact value) fun hints wide => ?_
  have wide : hints.val.length = if core.option.Option.is_some hinter then q.names.sections.val.length else 0 := hints_size wide
  refine step (by called) fun gc _ => ?_
  have fits : Fits q.relas hinter q.names.sections q.names.lengths 0 classes.val.length hints :=
    ⟨tables,fun p has => ⟨by rw [wide,has,size]; exact Nat.le_refl _,guess p has⟩,by omega,named⟩
  have even : hints.val.length = 0 ∨ hints.val.length = classes.val.length := by
    rw [wide,size]; split <;> simp
  refine step ?_ fun r _ => ?_
  · unfold classify
    dsimp only
    refine step (by called) fun _ _ => either (fun _ => by through) fun _ => ?_
    refine step (either (fun _ => value) fun _ => value) fun _ _ => ?_
    refine step (by called) fun _ _ => either (fun _ => by through) fun _ => ?_
    refine step (by called) fun o parted => ?_
    cases o with
    | none => exact range_returns (first := 0#usize) (by simpa using fits)
    | some per => exact chunks_returns (chunk_pos parted) fits even
  obtain ⟨r,cs,hs⟩ := r
  dsimp only [Std.uncurry]
  through

#print axioms unhinted_yields
#print axioms hinted_yields
#print axioms chunks_returns
#print axioms classify_returns

end bald_input_parse
