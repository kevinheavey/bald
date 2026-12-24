import BaldJoinLayout
import BaldStageSpots
import FrameCovers
import FrameImage
import LinkReferenceRuntimeImage

/-! No two functions with unwind records overlap at Bald's addresses. The reference refuses input sections in which two do, and
the layout keeps different sections apart. -/
open BaldStage LinkObjects LinkPlan LinkReference LinkReference.Frames Relr.Elf
open FrameImage (Piece spots pieceRows owned)
namespace FrameApart
variable {σ : Type} [bald_output_apply_types.Foreign σ]

/-- Two ranges do not meet. -/
def Clear (a b : Unwind.Span) : Prop := a.start+a.size ≤ b.start ∨ b.start+b.size ≤ a.start

theorem Clear.symm {a b : Unwind.Span} (h : Clear a b) : Clear b a := Or.symm h

theorem indexed_from {α : Type} {x : α} : ∀ {l : List α} (n : Nat), x ∈ l → ∃ i, (i,x) ∈ l.indexedFrom n
  | y :: ys, n, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨n,by simp [List.indexedFrom]⟩
    · obtain ⟨i,m⟩ := indexed_from (n+1) h
      refine ⟨i,?_⟩
      simp only [List.indexedFrom,List.zipIdx_cons,List.map_cons] at m ⊢
      exact List.mem_cons_of_mem _ m

/-- The reference places every ordinary part. -/
theorem placed_part (pos file tls : Nat) (ps : List Part) {p : Part} (mem : p ∈ ps) :
    ∃ b ∈ ((((Packing.allocate pos file (Packing.runs (Packing.ordinary ps))).flatMap Packing.Region.outputs).indexedFrom tls).flatMap members).map
      Slot.base, b.id = p.block.id := by
  obtain ⟨g,hg,hp⟩ := List.mem_flatMap.mp ((Packing.ordinary_perm ps).mem_iff.mpr mem)
  rw [← Packing.allocated_groups pos file (Packing.ordinary ps)] at hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,hi⟩ := indexed_from tls hs
  have hp : p ∈ s.placed.pieces.map (·.part) := by
    rw [show s.placed.pieces.map (·.part) = s.placed.group.parts from Packing.preserved ..]; exact hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  exact ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,hi,List.mem_map_of_mem hx⟩),rfl⟩

theorem same_base {l : Layout} {u v : Record} {c : Base} (mem : c ∈ l) (own : c.id = u.code) (same : u.code = v.code)
    (h : ∀ b, retain l u = some b → ∀ b', retain l v = some b' → Clear b.span b'.span) :
    u.addend+u.len ≤ v.addend ∨ v.addend+v.len ≤ u.addend := by
  obtain ⟨c',found⟩ := Option.isSome_iff_exists.mp (List.find?_isSome (p := fun b => b.id == u.code).mpr
    ⟨c,mem,beq_iff_eq.mpr own⟩)
  have := h ⟨⟨c'.address+u.addend,u.len⟩,u.instructions⟩ (by simp only [retain,found]; rfl) ⟨⟨c'.address+v.addend,v.len⟩,v.instructions⟩
    (by simp only [retain,← same,found]; rfl)
  simp only [Clear] at this
  omega

/-- **The reference links no two functions of one section that overlap.** -/
theorem inside_section {r : Request} {b : ByteArray} {x : Audit.Input} (ok : Runtime.link r = .ok b) (plain : r.options.script = none)
    (ready : Audit.prepare r = .ok x) :
    x.records.Pairwise fun u v => u.code = v.code → u.addend+u.len ≤ v.addend ∨ v.addend+v.len ≤ u.addend := by
  obtain ⟨img,made,_⟩ := FrameCells.ok_bind ok
  have apart : img.ranges.Pairwise Clear := by
    by_cases none_ : img.ranges = []
    · rw [none_]; exact .nil
    · have pass := Runtime.link_correct ok
      simp only [Runtime.check,made,Bool.and_eq_true] at pass
      have pass := pass.2
      have ⟨t,perm,_,before⟩ : ∃ t, Unwind.Consistent img.ranges t := by
        cases read : Unwind.output b true with
        | error e => simp [Frames.check,read,none_] at pass
        | ok t => exact ⟨t,by simpa [Frames.check,read,none_] using pass⟩
      refine (perm.pairwise_iff fun h => h.symm).mp (List.pairwise_map.mpr (before.imp fun h => .inl h))
  unfold Runtime.prepare at made
  obtain ⟨⟨j,files⟩,input,made⟩ := FrameCells.ok_bind made
  simp only [plain] at made
  unfold Audit.prepare at ready
  obtain ⟨⟨j',files'⟩,input',ready⟩ := FrameCells.ok_bind ready
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj (input.symm.trans input'))
  simp only [plain,Option.isSome_none,Bool.false_eq_true,ite_false] at ready
  obtain ⟨reserved,_,ready⟩ := FrameCells.ok_bind ready
  obtain ⟨all,read,ready⟩ := FrameCells.ok_bind ready
  simp only [pure,Except.pure,Except.ok.injEq] at ready
  subst ready
  unfold Runtime.place at made
  dsimp only at made read
  obtain ⟨_,_,made⟩ := FrameCells.ok_bind made
  obtain ⟨all',read',made⟩ := FrameCells.ok_bind made
  obtain rfl := Except.ok.inj (read.symm.trans read')
  obtain ⟨_,_,made⟩ := FrameCells.ok_bind made
  obtain ⟨_,_,made⟩ := FrameCells.ok_bind made
  simp only [pure,Except.pure,Except.ok.injEq] at made
  subst made
  dsimp only at apart
  rw [List.pairwise_map,List.pairwise_filterMap] at apart
  refine List.pairwise_filter.mpr (apart.imp fun {u v} h hu _ same => ?_)
  obtain ⟨p,hp,id⟩ := List.any_eq_true.mp hu
  have id := beq_iff_eq.mp id
  obtain ⟨c,hc,own⟩ := placed_part _ _ _ _ hp
  exact same_base (List.mem_append_left _ (List.mem_append_right _ hc)) (own.trans id) same h

variable {d : Demand} {raw : List ByteArray} {m : Match} {b : Binding σ} {s : Sections} {a : Addresses} {t : Target} {g : Plan}
  {sizes : List Nat}

/-- A part that is not divided keeps its number and size. -/
theorem whole_code {p : Part} (mem : p ∈ t.job.parts) (whole : ∀ e ∈ g.entries, e.owner ≠ p.block.id) :
    ∃ q ∈ (g.cut t).parts, q.block.id = p.block.id ∧ q.size = p.size := by
  have size : (Named.stored g.stored p).size = p.size := by unfold Named.stored; split <;> rfl
  have mem' : Named.stored g.stored p ∈ (Named.store t.job g.stored).parts := store_parts .. ▸ List.mem_map_of_mem mem
  unfold Plan.cut Frames.Audit.cut
  split
  · exact ⟨_,mem',stored_id ..,size⟩
  · obtain ⟨q,mq,id,same⟩ : ∃ q ∈ Entities.parts (LinkPlan.oracle (Named.store t.job g.stored).source.input) g.entries (Named.stored g.stored p),
        q.block.id = (Named.stored g.stored p).block.id ∧ q.size = (Named.stored g.stored p).size := by
      unfold Entities.parts
      rw [List.filter_eq_nil_iff.mpr fun e me => by simpa [stored_id] using whole e me]
      exact ⟨_,List.mem_singleton_self _,rfl,rfl⟩
    exact ⟨q,List.mem_flatMap.mpr ⟨_,mem',mq⟩,id.trans (stored_id ..),same.trans size⟩

/-- **No two functions overlap at Bald's addresses**, unless one lies in a mergeable section that Bald divides. -/
theorem functions_apart (arranged : Arranged d sizes s m b t g) (merged : Merged s m b t g) (placed : Addressed d raw m s a t g)
    {x : Audit.Input} (job : t.job = x.job) (code : Audit.InCode x)
    (solid : ∀ r ∈ x.records, ∀ e ∈ g.entries, e.owner ≠ r.code)
    (one : x.records.Pairwise fun u v => u.code = v.code → u.addend+u.len ≤ v.addend ∨ v.addend+v.len ≤ u.addend) :
    x.records.Pairwise fun u v => Clear (Audit.placed (g.layout a t) u).span (Audit.placed (g.layout a t) v).span := by
  have part (u) (hu : u ∈ x.records) : ∃ q ∈ (g.cut t).parts, q.block.id = u.code ∧ u.addend+u.len ≤ q.size ∧ ¬g.divided u.code := by
    obtain ⟨p,mp,id,_,_,_,fit⟩ := code u hu
    have mine := job ▸ mp
    obtain ⟨q,mq,own,size⟩ := whole_code (g := g) mine (id ▸ solid u hu)
    refine ⟨q,mq,own.trans id,size ▸ fit,fun ⟨e,me,eq⟩ => ?_⟩
    exact merged.alone (List.mem_append_left _ mine) (id ▸ solid u hu) e me (eq.trans id.symm)
  refine one.imp_of_mem fun {u v} hu hv h => ?_
  obtain ⟨p,mp,idp,fitp,wp⟩ := part u hu
  obtain ⟨q,mq,idq,fitq,wq⟩ := part v hv
  have atp := at_part (a := a) merged (List.mem_append_left _ mp : p ∈ g.parts t)
  have atq := at_part (a := a) merged (List.mem_append_left _ mq : q ∈ g.parts t)
  rw [idp] at atp
  rw [idq] at atq
  simp only [Clear,Audit.placed]
  by_cases same : u.code = v.code
  · have := h same
    rw [same]; omega
  · have away := apart arranged merged placed mp mq (clear arranged merged mp mq (by rwa [idp,idq]) fun both => wp (idp ▸ both.1))
    unfold ApartAt at away
    dsimp only at away
    rw [atp,atq]
    omega

/-- Records whose functions do not overlap have an index in order. -/
theorem sorted {l : Layout} {x : Audit.Input} {ps : List Piece} (frames : Nat) (some_ : ∀ r ∈ x.records, 0 < r.len)
    (apart : x.records.Pairwise fun u v => Clear (Audit.placed l u).span (Audit.placed l v).span)
    (same : (x.records.map (Audit.placed l)).Perm ((owned ps).map (·.2))) :
    (index (pieceRows frames (spots 0 ps))).Pairwise Unwind.Before := by
  have perm : ((index (pieceRows frames (spots 0 ps))).map (·.span)).Perm ((x.records.map (Audit.placed l)).map (·.span)) := by
    refine ((List.mergeSort_perm _ _).map _).trans ?_
    rw [FrameImage.owned_spans]
    simpa only [List.map_map,Function.comp_def] using (same.map (·.span)).symm
  have clear : (index (pieceRows frames (spots 0 ps))).Pairwise fun a b => Clear a.span b.span := by
    refine List.pairwise_map.mp ((perm.pairwise_iff fun h => h.symm).mpr ?_)
    simpa only [List.pairwise_map] using apart
  have full (r) (hr : r ∈ index (pieceRows frames (spots 0 ps))) : 0 < r.span.size := by
    have := perm.mem_iff.mp (List.mem_map_of_mem hr)
    simp only [List.map_map,List.mem_map,Function.comp_apply] at this
    obtain ⟨u,hu,is⟩ := this
    rw [← is]; exact some_ u hu
  refine ((clear.and (FrameImage.index_sorted _)).imp_of_mem fun {u v} hu hv h => ?_)
  have := full u hu; have := full v hv
  obtain ⟨h,le⟩ := h
  simp only [Clear,Unwind.Before] at *
  omega

/-- The reference links the inputs of an ordinary command, so its rule about the functions of one section holds. -/
theorem linked {files : CoreLink.Files} {args : List String} (asks : Equivalence.Asks files args d) (linked : BaldStage.Linked files args)
    {x : Audit.Input} (runtime : t.runtime = some x) (selects : Selects d t) :
    t.job = x.job ∧ Audit.InCode x ∧
      x.records.Pairwise fun u v => u.code = v.code → u.addend+u.len ≤ v.addend ∨ v.addend+v.len ≤ u.addend := by
  obtain ⟨img,ok⟩ := Option.isSome_iff_exists.mp linked
  obtain ⟨own,built,_⟩ := Equivalence.reference_link asks ok
  cases selects with
  | ordinary => cases runtime
  | runtime mode ready =>
    cases runtime
    rw [mode] at built
    have plain : d.request.options.script = none := by cases asks; assumption
    exact ⟨rfl,FrameCovers.covers ready,inside_section built plain ready⟩

#print axioms inside_section
#print axioms linked
#print axioms functions_apart
#print axioms sorted
end FrameApart
