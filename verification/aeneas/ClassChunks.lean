import ClassRange
import ParLaws

/-! Objects with 8192 sections or more, whose sections several workers classify in chunks. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
open bald_section_class (SectionClass)
variable {σ : Type} [Foreign σ] [Calls σ]

open rayon.iter.enumerate (Enumerate)
open rayon.iter.zip (Zip)
open rayon.slice.chunks (ChunksMut)

abbrev Part := core.result.Result Summary anyhow.Error

/-- The iterators over the chunks. -/
abbrev Unhinted := Enumerate (Zip (ChunksMut SectionClass) (rayon.slice.IterMut Part))
abbrev Hinted := Enumerate (Zip (Zip (ChunksMut SectionClass) (ChunksMut Std.U32)) (rayon.slice.IterMut Part))

abbrev unhintedOver := rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
  (rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
    (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice SectionClass)
    (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Part))
abbrev hintedOver := rayon.iter.enumerate.Enumerate.Insts.RayonIterParallelIteratorPairUsizeClause0_Clause0_Item
  (rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
    (rayon.iter.zip.Zip.Insts.RayonIterIndexedParallelIteratorPair
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice SectionClass)
      (rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Std.U32))
    (rayon.slice.IterMut.Insts.RayonIterIndexedParallelIteratorMutT Part))

/-- What a worker does with its chunk. -/
abbrev unhintedCall := unhinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairMut4SliceSectionClassMut5ResultSummaryErrorTuple.call (σ := σ)
abbrev hintedCall := hinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairPairMut5SliceSectionClassMut6SliceU32Mut7ResultSummaryErrorTuple.call (σ := σ)

omit [Foreign σ] [Calls σ] in
theorem first_is {α β : Type} {m : Result α} {x : α} {k : α → Result β} (h : m = ok x) : (m >>= k) = k x := by
  rw [h]
  exact bind_tc_ok _ _

omit [Calls σ] in
/-- The program without the steps that only make iterators. -/
theorem unhinted_is {par} {q : Inputs (σ := σ)} {per : Std.Usize} {classes parts} (pos : 0 < per.val) :
    unhinted_chunks par q per classes parts = (do
      let items ← unhintedOver.drive (⟨⟨⟨par,classes,per⟩,⟨par,parts⟩⟩⟩ : Unhinted)
      let out ← bald_par.each (unhintedCall (q,per)) items.all
      let i ← bald_par.LendsTwo.put (⟨⟨⟨par,classes,per⟩,⟨par,parts⟩⟩⟩ : Unhinted) out
      ok (i.base.a.slice,i.base.b.slice)) := by
  unfold unhinted_chunks
  refine (first_is (ParLaws.chunks_mut_ok _ _ pos)).trans ?_
  refine (first_is (ParLaws.iter_mut_ok par parts)).trans ?_
  refine (first_is (ParLaws.zip_parallel _ (ParLaws.gives_chunks_mut par classes per))).trans ?_
  refine (first_is rfl).trans ?_
  exact (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun items => (bind_assoc_eq _ _ _).trans
    (congrArg (Bind.bind _) (funext fun out => (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun i => bind_tc_ok _ _))))))

omit [Calls σ] in
theorem hinted_is {par} {q : Inputs (σ := σ)} {per : Std.Usize} {classes hints parts} (pos : 0 < per.val) :
    hinted_chunks par q per classes hints parts = (do
      let items ← hintedOver.drive (⟨⟨⟨⟨par,classes,per⟩,⟨par,hints,per⟩⟩,⟨par,parts⟩⟩⟩ : Hinted)
      let out ← bald_par.each (hintedCall (q,per)) items.all
      let i ← bald_par.LendsThree.put (⟨⟨⟨⟨par,classes,per⟩,⟨par,hints,per⟩⟩,⟨par,parts⟩⟩⟩ : Hinted) out
      ok (i.base.a.a.slice,i.base.a.b.slice,i.base.b.slice)) := by
  unfold hinted_chunks
  refine (first_is (ParLaws.chunks_mut_ok _ _ pos)).trans ?_
  refine (first_is (ParLaws.chunks_mut_ok _ _ pos)).trans ?_
  refine (first_is (ParLaws.zip_parallel _ (ParLaws.gives_chunks_mut par classes per))).trans ?_
  refine (first_is (ParLaws.iter_mut_ok par parts)).trans ?_
  refine (first_is (ParLaws.zip_parallel _ (ParLaws.gives_zip (ParLaws.gives_chunks_mut par classes per) (ParLaws.gives_chunks_mut par hints per)))).trans ?_
  refine (first_is rfl).trans ?_
  exact (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun items => (bind_assoc_eq _ _ _).trans
    (congrArg (Bind.bind _) (funext fun out => (bind_assoc_eq _ _ _).trans (congrArg (Bind.bind _) (funext fun i => bind_tc_ok _ _))))))

/-- The result is that of the loop for some run of the sections. -/
def Looped (q : Inputs (σ := σ)) (p : Part) : Prop := ∃ first classes hints r, classify_range q first classes hints = ok r ∧ r.1 = p

omit [Foreign σ] [Calls σ] in
theorem chunks_pos {T : Type} {par : bald_par.Par} {s : Slice T} {per : Std.Usize} {p} (h : par.chunks_mut s per = ok p) : 0 < per.val := by
  by_contra no
  unfold bald_par.Par.chunks_mut at h
  rw [ite_eq_left (by omega)] at h
  simp at h

omit [Calls σ] in
theorem unhinted_tells {par} {q : Inputs (σ := σ)} {per classes parts} : Every (unhinted_chunks par q per classes parts) fun r =>
    r.1.val.length = classes.val.length ∧ ∀ p ∈ r.2.val, Looped q p := by
  intro r run
  have pos : 0 < per.val := by
    unfold unhinted_chunks at run
    peel run with p first
    exact chunks_pos first
  rw [unhinted_is pos] at run
  peel run with items given
  peel run with out called
  peel run with i put
  cases same run
  unfold bald_par.LendsTwo.put at put
  peel put with z kept
  cases same put
  peel kept with a left
  peel kept with b right
  cases same kept
  refine ⟨ParLaws.chunks_mut_put left,?_⟩
  dsimp only
  rw [ParLaws.iter_mut_put right]
  intro p at_
  obtain ⟨o,here,rfl⟩ := List.mem_map.mp at_
  obtain ⟨⟨k,c,_⟩,_,call⟩ := ParLaws.each_from called o here
  unfold unhintedCall unhinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairMut4SliceSectionClassMut5ResultSummaryErrorTuple.call at call
  peel call with at_ _at
  peel call with x _x
  peel call with r ran
  cases same call
  exact ⟨_,_,_,_,ran,rfl⟩

omit [Calls σ] in
theorem hinted_tells {par} {q : Inputs (σ := σ)} {per classes hints parts} : Every (hinted_chunks par q per classes hints parts) fun r =>
    r.1.val.length = classes.val.length ∧ ∀ p ∈ r.2.2.val, Looped q p := by
  intro r run
  have pos : 0 < per.val := by
    unfold hinted_chunks at run
    peel run with p first
    exact chunks_pos first
  rw [hinted_is pos] at run
  peel run with items given
  peel run with out called
  peel run with i put
  cases same run
  unfold bald_par.LendsThree.put at put
  peel put with z kept
  cases same put
  peel kept with ab left
  peel kept with b right
  cases same kept
  peel left with a one
  peel left with b two
  cases same left
  refine ⟨ParLaws.chunks_mut_put one,?_⟩
  dsimp only
  rw [ParLaws.iter_mut_put right]
  intro p at_
  obtain ⟨o,here,rfl⟩ := List.mem_map.mp at_
  obtain ⟨⟨k,⟨c,h⟩,_⟩,_,call⟩ := ParLaws.each_from called o here
  unfold hintedCall hinted_chunks.closure.Insts.CoreOpsFunctionFnTuplePairUsizePairPairMut5SliceSectionClassMut6SliceU32Mut7ResultSummaryErrorTuple.call at call
  peel call with at_ _at
  peel call with r ran
  cases same call
  exact ⟨_,_,_,_,ran,rfl⟩

omit [Foreign σ] [Calls σ] in
/-- An error of the whole is that of some chunk. -/
theorem join_tells {it : alloc.vec.into_iter.IntoIter Part} {sum : Summary} :
    Every (classify_chunks_loop it sum) fun r => ∀ e, r = .Err e → ∃ e', .Err e' ∈ it.val := by
  intro z run
  unfold classify_chunks_loop at run
  refine loop_ok (fun q => ∀ x ∈ q.1.val, x ∈ it.val) (fun q => q.1.val.length) (fun r => ∀ e, r = .Err e → ∃ e', .Err e' ∈ it.val) ?_ ?_ _ _
    (fun _ here => here) run
  · rintro ⟨it1,sum⟩ y inside step
    unfold classify_chunks_loop.body at step
    peel step with n next
    obtain ⟨o,it2⟩ := n
    obtain rfl | ⟨x,rfl,cut⟩ := vec_next next
    · cases same step
    peel step with cf went
    cases cf with
    | Continue v =>
      peel step with _a _a'
      peel step with _b _b'
      peel step with _c _c'
      peel step with _d _d'
      cases same step
      exact ⟨fun w here => inside w (by dsimp only; rw [cut]; simp [here]),by dsimp only; rw [cut]; simp⟩
    | Break e => peel step with _r _r'; cases same step
  · rintro ⟨it1,sum⟩ z inside step
    unfold classify_chunks_loop.body at step
    peel step with n next
    obtain ⟨o,it2⟩ := n
    obtain rfl | ⟨x,rfl,cut⟩ := vec_next next
    · cases same step; exact nofun
    peel step with cf went
    obtain ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp went
    · peel step with _a _a'
      peel step with _b _b'
      peel step with _c _c'
      peel step with _d _d'
      cases same step
    · exact fun _ _ => ⟨e,inside _ (by dsimp only; rw [cut]; simp)⟩

omit [Calls σ] in
/-- The chunks refuse what the loop refuses. -/
theorem chunks_tells {par} {q : Inputs (σ := σ)} {per classes hints} : Every (classify_chunks (σ := σ) par q per classes hints) fun r =>
    (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.1.val.length = classes.val.length := by
  unfold classify_chunks
  dsimp only
  refine .step fun count _ => .step fun parts _ => .step fun b _ => ?_
  refine .next (Q := fun r => r.1.val.length = classes.val.length ∧ ∀ p ∈ r.2.2.val, Looped q p) (.either (fun _ => ?_) fun _ => ?_) ?_
  · refine .step fun p opened => ?_
    cases same opened
    refine .next unhinted_tells fun r tells => ?_
    obtain ⟨cs,ps⟩ := r
    exact .value ⟨tells.1,fun p here => tells.2 p here⟩
  · refine .step fun p opened => ?_
    cases same opened
    refine .next hinted_tells fun r tells => ?_
    obtain ⟨cs,hs,ps⟩ := r
    exact .value ⟨tells.1,fun p here => tells.2 p here⟩
  rintro ⟨cs,hs,ps⟩ ⟨size,made⟩
  dsimp only [Std.uncurry] at size made ⊢
  refine .step fun sum _ => .step fun it turn => ?_
  cases same turn
  refine .next join_tells fun r tells => .value ⟨fun e is => ?_,size⟩
  obtain ⟨e',here⟩ := tells e is
  obtain ⟨_,_,_,_,ran,is⟩ := made _ here
  exact (range_tells _ ran).1 _ is

#print axioms chunks_tells

end bald_input_parse
