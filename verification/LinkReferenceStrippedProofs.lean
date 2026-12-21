import LinkReferenceStripped
import LinkReferenceCommon
import LinkReferenceHints

/-! A path from the entry point suffices to locate a contribution.
The validation result is independent of the availability of such paths. -/
namespace LinkReference.Stripped
open LinkPlan LinkObjects LinkObjects.Hints LinkReference.Hints Relr.Elf Relr.Mapping

theorem audit_iff (j : Job) (b : ByteArray) (l : Layout) :
    audit j b = .ok l ↔ placements j b = some l ∧ Implements j l b := by
  cases h : placements j b with
  | none => simp [audit,h]
  | some k =>
    by_cases good : verifyAt j k b = true <;>
      simp [audit,h,Except.pure,pure,good,← verifyAt_iff]
    all_goals rintro rfl <;> simp [good]

variable {j : Job} {b : ByteArray} {l : Layout}

theorem agrees {r : Request} {ref : ByteArray}
    (built : link r = .ok ref) (parsed : prepare r = .ok j) (pass : audit j b = .ok l) :
    Implements j (layout j) ref ∧ Implements j l b ∧
    Agree j.source (observed j.source (layout j) ref) (observed j.source l b) := by
  obtain ⟨_,h,first⟩ := linked built
  rw [parsed] at h
  cases h
  have second := ((audit_iff ..).mp pass).2
  exact ⟨first,second,agree first.2 second.2⟩

/-- Reachability is an input-side condition on the live relocation
graph. The numerical value of the seed is immaterial to the path. -/
def Reachable (j : Job) :=
  ∀ p ∈ j.parts, Located j [(j.start.sectionId,0)] j.parts.length p.block.id

private theorem rebase {id n : Nat} (path : Located j [(j.start.sectionId,0)] n id)
    (b : ByteArray) : Located j (seed j b) n id := by
  induction path with
  | root mem =>
    simp only [List.mem_singleton,Prod.mk.injEq] at mem
    apply Located.root (addr := number b 24 8 - j.start.value)
    simp [seed,mem.1]
  | edge _ live key win kind ih => exact .edge ih live key win kind

theorem addresses (ok : Implements j l b) (scope : Supported j) (reach : Reachable j)
    (p : Part) (live : p ∈ j.parts) :
    (known j b).lookup p.block.id = some (atId l p.block.id).address := by
  apply located _ ok scope (rebase (reach p live) b)
  have start : number b 24 8 = target l j.start := ok.1.1.2.2.2.2.1
  simp [Accurate,seed,start,target]

/-- A convention on the witness, independent of the order of loads.
File locations for zero-filled memory have no byte interpretation.
The witness uses the file end of its load in this case. -/
def Ordered (j : Job) (l : Layout) (b : ByteArray) :=
  l = j.parts.map (fun p => atId l p.block.id) ++ j.absoluteBases ∧
  ∀ p ∈ j.parts, 0 < p.size ∧
    (p.zeroFill → ∃ s ∈ segments b, resident (atId l p.block.id).address s ∧
      (atId l p.block.id).file = s.offset + s.filesz)

private theorem id_eq (l : Layout) (id : Nat) : (atId l id).id = id := by
  unfold atId
  cases h : l.find? (fun b => b.id == id) with
  | none => rfl
  | some v =>
    have hit := List.find?_some h
    exact eq_of_beq (show (v.id == id) = true from hit)

private theorem rebuild (l : Layout) (id : Nat) :
    Base.mk id (atId l id).address (atId l id).file = atId l id := by
  have h := id_eq l id
  generalize atId l id = v at *
  rw [← h]

theorem recovered_base (ok : Implements j l b) (scope : Supported j)
    (reach : Reachable j) (order : Ordered j l b) (p : Part) (live : p ∈ j.parts) :
    base (segments b) (known j b) p = some (atId l p.block.id) := by
  obtain ⟨pos,tail⟩ := order.2 p live
  rw [base,addresses ok scope reach p live]
  cases z : p.zeroFill with
  | true =>
    obtain ⟨s,mem,contains,file⟩ := tail z
    simp only [Option.bind_eq_bind,Option.bind_some,
      resident_selected (mapped ok.1) mem contains, Option.pure_def, ite_true]
    rw [← file,rebuild]
  | false =>
    obtain ⟨h,mem,kind,_,lo,span,_⟩ := ok.1.2.2.2.2 p live
    simp only [z,Bool.false_eq_true,ite_false] at span
    have m : h.segment ∈ segments b := List.mem_map_of_mem mem
    have contains : resident (atId l p.block.id).address h.segment := by
      have fit := (ok.1.2.2.1 h mem).2.2.2 kind
      simp only [resident,decide_eq_true_eq]
      exact ⟨kind,lo,by omega⟩
    simp only [Option.bind_eq_bind,Option.bind_some,
      resident_selected (mapped ok.1) m contains, Option.pure_def,
      Bool.false_eq_true,ite_false,translate]
    rw [← span.2,rebuild]

private theorem collect {α β : Type} (f : α → Option β) (g : α → β)
    (xs : List α) (all : ∀ x ∈ xs, f x = some (g x)) :
    xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.forall_mem_cons] at all
    simp [all.1,ih all.2]

theorem complete (ok : Implements j l b) (scope : Supported j)
    (reach : Reachable j) (order : Ordered j l b) : audit j b = .ok l := by
  apply (audit_iff ..).mpr
  refine ⟨?_,ok⟩
  have hdr := ok.1.1
  unfold Header at hdr
  have table : bounded b := by
    simp only [bounded,decide_eq_true_eq]
    omega
  rw [placements,ite_eq_left table,collect _ _ _ (recovered_base ok scope reach order)]
  exact congrArg some order.1.symm

theorem ordered_reference (cert : Executable j b) (nonempty : ∀ p ∈ j.parts, 0 < p.size) :
    Ordered j (layout j) b := by
  constructor
  · have parts := (layout_exact j).1
    rw [← parts,List.map_map]
    unfold layout
    exact congrArg (· ++ j.absoluteBases)
      (List.map_congr_left fun _ mem => (address cert.2.placed mem).symm)
  · intro p live
    refine ⟨nonempty p live,?_⟩
    have pos := nonempty p live
    rw [← (layout_exact j).1] at live
    obtain ⟨s,mem,rfl⟩ := List.mem_map.mp live
    obtain ⟨load,addr,_⟩ := image_load cert s mem
    intro z
    rw [addr]
    refine ⟨s.load,List.mem_map_of_mem load,?_,?_⟩
    · simpa [resident,Slot.load] using pos
    · simp [Slot.load,Slot.base,fileSize,z]

/-- An input section with no bytes never becomes a part. Synthesized
COMMON has the size of one of its nonempty declarations. -/
theorem positive {r : Request} (parsed : prepare r = .ok j) (p : Part) (live : p ∈ j.parts) :
    0 < p.size := by
  obtain ⟨_,_,_,_,origins⟩ := prepared parsed
  rcases origins p live with ⟨c,allocated,rfl⟩ | ⟨_,_,_,s,_,_,_,_,size,_,_,⟨_,_,read⟩,_⟩
  · obtain ⟨d,mem,eq⟩ := (LinkResolve.maxima allocated).1.1
    change 0 < c.size
    exact eq ▸ (common_requirement parsed mem).1
  · rw [size]
    apply Classical.byContradiction
    intro zero
    have h : s.size = 0 := by omega
    simp [readPart,h,pure,Except.pure] at read

theorem link_complete {r : Request} (built : link r = .ok b) (parsed : prepare r = .ok j)
    (reach : Reachable j) :
    audit j b = .ok (layout j) := by
  obtain ⟨_,h,cert⟩ := link_correct built
  rw [parsed] at h
  cases h
  have scope := supported parsed
  exact complete (implements cert scope) scope reach (ordered_reference cert (positive parsed))

private theorem extend {id n : Nat} {xs : Addresses} (path : Located j xs n id) :
    Located j xs (n+1) id := by
  induction path with
  | root mem => exact .root mem
  | edge _ live key win kind ih => exact .edge ih live key win kind

private theorem entry_of_lookup {xs : Addresses} {id a : Nat} (hit : xs.lookup id = some a) :
    (id,a) ∈ xs := by
  obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp hit
  rw [eq]
  simp

/-- Every address offered by the walk has an actual path. The
argument needs no assumptions about the bytes being audited. -/
theorem path {id a n : Nat}
    (m : (id,a) ∈ propagate j b (segments b) n (seed j b)) :
    Located j [(j.start.sectionId,0)] n id := by
  induction n generalizing id a with
  | zero =>
    simp [propagate,seed] at m
    exact .root (addr := 0) (by simp [m.1])
  | succ n ih =>
    rw [walk_step] at m
    rcases List.mem_append.mp m with inferred | prev
    · obtain ⟨s,live,found⟩ := List.mem_filterMap.mp (List.mem_eraseDups.mp inferred)
      let xs := propagate j b (segments b) n (seed j b)
      change follow j b (segments b) xs s = some (id,a) at found
      cases key : s.key with
      | none => simp [follow,key] at found
      | some k =>
        cases win : LinkResolve.lookup j.source.input k with
        | none => simp [follow,key,win] at found
        | some d =>
          cases old : xs.lookup d.sectionId with
          | some _ => simp [follow,key,win,old] at found
          | none =>
            cases read : xs.lookup s.owner with
            | none => simp [follow,key,read] at found
            | some addr =>
              cases size : s.kind.isSize with
              | true => simp [follow,key,read,recover,size] at found
              | false =>
                cases value : recover b (segments b) s addr d.value with
                | none => simp [follow,key,win,old,read,value] at found
                | some _ =>
                  simp [follow,key,win,old,read,value] at found
                  rw [← found.1]
                  exact .edge (ih (entry_of_lookup read)) live key win size
    · exact extend (ih prev)

private theorem mapped_entry {xs : Addresses} {ps : List Segment} {parts : List Part}
    {bases : Layout} (run : parts.mapM (base ps xs) = some bases) {p : Part} (mem : p ∈ parts) :
    ∃ a, (p.block.id,a) ∈ xs := by
  induction parts generalizing bases with
  | nil => contradiction
  | cons q qs ih =>
    rw [List.mapM_cons] at run
    cases h : base ps xs q with
    | none => simp [h] at run
    | some _ =>
      rcases List.mem_cons.mp mem with rfl | tail
      · cases entry : xs.lookup p.block.id with
        | none => simp [base,entry] at h
        | some _ => exact ⟨_,entry_of_lookup entry⟩
      · cases done : qs.mapM (base ps xs) with
        | none => simp [h,done] at run
        | some _ => exact ih done tail

theorem necessary (ok : audit j b = .ok l) : Reachable j := by
  intro p live
  have pass := ((audit_iff ..).mp ok).1
  unfold placements at pass
  split at pass
  · cases h : j.parts.mapM (base (segments b) (known j b)) with
    | none => simp [h] at pass
    | some _ =>
      obtain ⟨_,m⟩ := mapped_entry h live
      exact path m
  · contradiction

theorem audit_link_iff {r : Request} (built : link r = .ok b) (parsed : prepare r = .ok j) :
    (∃ l, audit j b = .ok l) ↔ Reachable j :=
  ⟨fun ⟨_,ok⟩ => necessary ok, fun reach => ⟨_,link_complete built parsed reach⟩⟩

end LinkReference.Stripped
