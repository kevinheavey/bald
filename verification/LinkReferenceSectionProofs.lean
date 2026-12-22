import LinkReferenceSectionBounds
import LinkReferenceAbsentProofs
import LinkReferenceMergeSymbols

/-! Connect each generated endpoint to an unresolved reference in
the original input and the unique output group covering its members.
Dead declarations cannot appear in the directory or any live use. -/
namespace LinkReference.SectionBounds
open LinkObjects LinkPlan LinkResolve Relr.Elf
set_option maxRecDepth 4096
set_option maxHeartbeats 500000

variable {r : Request} {v : View} {p : Plan} {j : Job} {s : Edge} {x : Binding}

private theorem bound_edges {known es xs} (ok : List.mapM (binding v j known) es = .ok xs) :
    xs.map Binding.edge = es := by
  induction es generalizing xs with
  | nil => cases ok; rfl
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,rest⟩ := bind_read ok
    obtain ⟨_,_,same⟩ := bind_read first
    cases same
    obtain ⟨ys,tail,last⟩ := bind_read rest
    cases last
    exact congrArg (e :: ·) (ih tail)

def Unresolved (r : Request) (j : Job) (s : Edge) :=
  ∃ ms i ps abs, r.members = .ok ms ∧
    decodeWith r.regular ms r.options .reference = .ok (i,ps,abs) ∧
    (select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
    named s.secName = true ∧ s.name.bytes = spelling s.secName s.stop ∧
    s.ids = ((surviving i ps r.options).filter (fun p => LinkArrays.canonical p.name == s.secName)).map (·.block.id) ∧
    lookup i (key s.name.bytes) = none ∧
    ∃ ref ∈ (select i).flatMap Object.refs, ref.key = key s.name.bytes

private theorem demanded {ms i ps abs}
    (members : r.members = .ok ms)
    (input : decodeWith r.regular ms r.options .reference = .ok (i,ps,abs))
    (same : (select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot)
    (mem : s ∈ requests r.options i ps) : Unresolved r j s := by
  obtain ⟨candidate,required⟩ := List.mem_filter.mp mem
  simp only [Bool.and_eq_true,List.any_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at required
  obtain ⟨name,named,found⟩ := List.mem_flatMap.mp candidate
  obtain ⟨stop,_,eq⟩ := List.mem_filterMap.mp found
  have valid := (List.mem_filter.mp (List.mem_eraseDups.mp named)).2
  dsimp only [edge] at eq
  split at eq <;> try contradiction
  cases eq
  exact ⟨ms,i,ps,abs,members,input,same,valid,rfl,rfl,required.2,required.1⟩

/-- Absence is determined before adding any synthetic definitions.
The original archive selection must agree with the final file slots. -/
def Missing (r : Request) (j : Job) (s : Edge) :=
  ∃ ms i ps abs, r.members = .ok ms ∧
    decodeWith r.regular ms r.options .reference = .ok (i,ps,abs) ∧
    (select j.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
    s ∈ Absent.find r.options i ps (requests r.options i ps)

theorem provided (ok : provide r v = .ok (some p)) :
    Stable p v ∧
    Boundaries.resolveWith (supply (WeakDynamic.supply r p.weakDynamic) p.omitted p.supplied) v.loadMap = .ok p.final ∧
    (∀ e ∈ p.ignored, Unresolved r p.job e) ∧
    Absent.check v p.absent = true ∧ (∀ e ∈ p.absent, Missing r p.job e) ∧
    (∃ ms i ps abs, r.members = .ok ms ∧
      decodeWith r.regular ms r.options .reference = .ok (i,ps,abs) ∧
      (select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
      p.weakDynamic = WeakDynamic.missing r.options i ∧ WeakDynamic.check v p.weakDynamic) ∧
    ∀ y ∈ p.supplied, Unresolved r p.job y.edge ∧
      ∀ e ∈ p.omitted, e.name.bytes ≠ y.edge.name.bytes := by
  unfold provide at ok
  split at ok
  · cases ok
  split at ok
  case h_2 => cases ok
  rename_i ms members
  split at ok
  case h_2 => cases ok
  rename_i i ps abs input
  dsimp only at ok
  split at ok
  · cases ok
  obtain ⟨trial,_,more⟩ := bind_read ok
  obtain ⟨xs,bound,more⟩ := bind_read more
  obtain ⟨final,resolved,more⟩ := bind_read more
  obtain ⟨_,same,more⟩ := bind_read more
  obtain ⟨_,checkedAbsent,more⟩ := bind_read more
  obtain ⟨_,dyn,more⟩ := bind_read more
  obtain ⟨_,stable,last⟩ := bind_read more
  cases last
  have chosen := bound_edges bound
  refine ⟨of_decide_eq_true (checked stable),resolved,fun e m =>
    demanded members input (of_decide_eq_true (checked same)) (List.mem_filter.mp m).1,
    checked checkedAbsent,fun _ m => ⟨ms,i,ps,abs,members,input,of_decide_eq_true (checked same),m⟩,
    ⟨ms,i,ps,abs,members,input,of_decide_eq_true (checked same),rfl,checked dyn⟩,?_⟩
  intro y mem
  have enabled : y.edge ∈ active r i ps (requests r.options i ps) := by
    rw [← chosen]
    exact List.mem_map_of_mem mem
  have req : y.edge ∈ requests r.options i ps := by
    unfold active at enabled
    split at enabled
    · exact enabled
    exact (List.mem_filter.mp enabled).1
  refine ⟨demanded members input (of_decide_eq_true (checked same)) req,?_⟩
  intro e h eq
  rcases List.mem_append.mp h with dead | missing
  · have other := (List.mem_filter.mp dead).2
    simp only [Bool.not_eq_true',List.any_eq_false,beq_iff_eq] at other
    exact other y.edge enabled eq.symm
  · obtain ⟨_,_,_,_,_,_,_,_,apart⟩ := Absent.missing missing
    exact apart y.edge req eq.symm

theorem omitted (m : s ∈ p.omitted) :
    ∀ a ∈ p.job.options.definitions, s.name.bytes ≠ a.name.bytes := by
  intro a h
  have skip := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).1
  simp only [Bool.not_eq_true',List.any_eq_false,beq_iff_eq] at skip
  exact skip s m

private theorem assignment_base_shown {req : Request} {a : Assignment}
    (parsed : prepare req = .ok p.final.job) (assigned : a ∈ req.options.definitions) :
    0 ∈ p.job.absoluteIds := by
  obtain ⟨_,_,_,left,_⟩ := input_declarations parsed
  rw [Job.absoluteIds,List.mem_eraseDups]
  apply List.mem_append_left
  have base : p.final.job.source.input.regular.head?.any
      (fun o => o.defs.any (·.sectionId == 0)) = true := by
    rw [left]
    exact List.any_eq_true.mpr ⟨a.defn,List.mem_map_of_mem assigned,beq_iff_eq.mpr rfl⟩
  unfold Job.assignmentIds
  rw [show p.job.source = p.final.job.source from rfl,base]
  simp

/-- The zero target exists only in the internal lookup. The original
selected declarations must all be weak. -/
theorem dynamic_zero (ok : provide r v = .ok (some p)) (absent : p.weakDynamic) :
    (∃ ms i ps abs, r.members = .ok ms ∧
      decodeWith r.regular ms r.options .reference = .ok (i,ps,abs) ∧
      (select p.job.source.input).map Object.fileSlot = (select i).map Object.fileSlot ∧
      WeakDynamic.missing r.options i) ∧
    WeakDynamic.check v true ∧
    (∀ a ∈ p.job.options.definitions, a.name.bytes ≠ WeakDynamic.name.bytes) ∧
    0 ∈ p.job.absoluteIds ∧
    lookup p.job.source.input (key WeakDynamic.name.bytes) = some WeakDynamic.zero.defn := by
  obtain ⟨_,resolved,_,_,_,⟨ms,i,ps,abs,read,decoded,same,dyn,check⟩,_⟩ := provided ok
  obtain ⟨loads,parsed,_⟩ := Boundaries.resolvedWith resolved
  have assigned : WeakDynamic.zero ∈
      (Boundaries.supply (supply (WeakDynamic.supply r p.weakDynamic) p.omitted p.supplied)
        p.final.supplied loads).options.definitions := by
    apply List.mem_append_left
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (by simp [absent])
  refine ⟨⟨ms,i,ps,abs,read,decoded,same,dyn ▸ absent⟩,absent ▸ check,?_,?_,assignment_wins parsed assigned⟩
  · intro a h
    have skip := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h).2).2
    simpa [WeakDynamic.omitted,absent] using skip
  exact assignment_base_shown parsed assigned

theorem weak_zero (ok : provide r v = .ok (some p)) (m : s ∈ p.absent) :
    Missing r p.job s ∧ (∀ a ∈ p.job.options.definitions, s.name.bytes ≠ a.name.bytes) ∧
    0 ∈ p.job.absoluteIds ∧
    lookup p.job.source.input (key s.name.bytes) = some (dormant s).defn := by
  obtain ⟨_,resolved,_,_,absent,_⟩ := provided ok
  obtain ⟨ps,parsed,_⟩ := Boundaries.resolvedWith resolved
  have hidden : s ∈ p.omitted := List.mem_append_right _ m
  have assigned : dormant s ∈
      (Boundaries.supply (supply (WeakDynamic.supply r p.weakDynamic) p.omitted p.supplied)
        p.final.supplied ps).options.definitions :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hidden)))
  refine ⟨absent s m,omitted hidden,?_,assignment_wins parsed assigned⟩
  exact assignment_base_shown parsed assigned

theorem unused (ok : provide r v = .ok (some p)) (m : s ∈ p.ignored) :
    (∀ a ∈ p.job.options.definitions, s.name.bytes ≠ a.name.bytes) ∧
    (∀ a ∈ sites p.job.source (oracle p.job.source.input), a.key ≠ some (key s.name.bytes)) ∧
    (∀ a ∈ (kept p.job.source (oracle p.job.source.input)).flatMap Block.markers,
      a.key ≠ key s.name.bytes) := by
  have dead := (provided ok).1.2.1 s m
  simp only [Edge.used,Bool.or_eq_false_iff,List.any_eq_false] at dead
  refine ⟨omitted (List.mem_append_left _ m),?_,?_⟩
  · intro a h eq
    obtain ⟨block,kept,uses⟩ := List.mem_flatMap.mp h
    exact dead.2 block kept ((Bool.or_eq_true _ _).mpr
      (.inl (List.any_eq_true.mpr ⟨a,uses,beq_iff_eq.mpr eq⟩)))
  · intro a h eq
    obtain ⟨block,kept,uses⟩ := List.mem_flatMap.mp h
    exact dead.2 block kept ((Bool.or_eq_true _ _).mpr
      (.inr (List.any_eq_true.mpr ⟨a,uses,beq_iff_eq.mpr eq⟩)))

private theorem distinctDynamic (name : Name) (stop : Bool) :
    spelling name stop ≠ WeakDynamic.name.bytes := by
  unfold spelling
  split
  · rename_i k _
    cases k <;> cases stop <;> decide
  · intro eq
    have h := congrArg (List.take 2) eq
    cases stop <;> cases h

theorem winner (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied) :
    Unresolved r p.job x.edge ∧ x.assignment ∈ p.job.options.definitions ∧
    p.job.options.marked x.edge.name.bytes ∧
    lookup p.job.source.input (key x.edge.name.bytes) = some x.assignment.defn := by
  obtain ⟨_,resolved,_,_,_,_,claims⟩ := provided ok
  obtain ⟨ps,parsed,_⟩ := Boundaries.resolvedWith resolved
  have assigned : x.assignment ∈
      (Boundaries.supply (supply (WeakDynamic.supply r p.weakDynamic) p.omitted p.supplied)
        p.final.supplied ps).options.definitions :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m))
  refine ⟨(claims x m).1,List.mem_filter.mpr ⟨?_,?_⟩,?_,assignment_wins parsed assigned⟩
  · rw [options_eq parsed]
    exact assigned
  · obtain ⟨_,_,_,_,_,_,_,_,spell,_⟩ := (claims x m).1
    apply (Bool.and_eq_true _ _).mpr
    constructor
    · simp only [Bool.not_eq_true',List.any_eq_false,beq_iff_eq]
      exact (claims x m).2
    · simp [WeakDynamic.omitted,Binding.assignment,spell,distinctDynamic]
  · change p.final.job.options.marked x.edge.name.bytes
    rw [options_eq parsed]
    exact List.any_eq_true.mpr ⟨x.marker,List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)),
      beq_iff_eq.mpr rfl⟩

/-- The group's extent is determined after grouping and alignment.
Every piece is present exactly as often as in the selected inputs. -/
def Extent (v : View) (j : Job) (s : Edge) (h : Packing.OutputSection) :=
  (outputs (v.physical j)).filter (·.row.name == s.secName) = [h] ∧
  (h.placed.pieces.map (·.part.block.id)).Perm s.ids

theorem extent (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied) :
    ∃ h base, Extent v p.job x.edge h ∧
      baseAt p.job v (evidence v p.job (p.supplied.map Binding.edge)) x.edge h = .ok base ∧
      x.target = x.edge.atBase h base := by
  have measured := ((provided ok).1.2.2.1 x m).2
  cases test : measure v p.job (evidence v p.job (p.supplied.map Binding.edge)) x.edge with
  | error => rw [test] at measured; cases measured
  | ok val =>
    rw [test] at measured
    cases measured
    obtain ⟨h,row,next⟩ := bind_read test
    obtain ⟨base,read,last⟩ := bind_read next
    refine ⟨h,base,?_,read,(Except.ok.inj last).symm⟩
    unfold region at row
    split at row <;> try contradiction
    rename_i found
    obtain ⟨_,valid,done⟩ := bind_read row
    cases done
    have facts := checked valid
    simp only [List.isPerm_iff] at facts
    exact ⟨found,facts⟩

theorem constructed (ok : provide r .ordinary = .ok (some p)) (m : x ∈ p.supplied) :
    ∃ h, Extent .ordinary p.job x.edge h ∧
      x.target.value = h.row.addr + (if x.edge.stop then h.row.size else 0) := by
  obtain ⟨h,base,valid,read,eq⟩ := extent ok m
  refine ⟨h,valid,?_⟩
  cases read
  rw [eq]
  rfl

/-- Each selected member, including anonymous sections, becomes a GC
root. A generated end symbol retains the same inputs as a start. -/
theorem rooted (ok : provide r v = .ok (some p)) (m : x ∈ p.supplied) {id : Nat}
    (member : id ∈ x.edge.ids) : id ∈ p.job.source.roots := by
  obtain ⟨h,base,valid,_,eq⟩ := extent ok m
  obtain ⟨part,slot,idEq⟩ := List.mem_map.mp (valid.2.mem_iff.mpr member)
  have hint : id ∈ x.marker.bases.map Prod.fst := by
    rw [Binding.marker,eq,Edge.atBase,List.map_map]
    exact List.mem_map.mpr ⟨part,slot,idEq⟩
  obtain ⟨ps,parsed,_⟩ := Boundaries.resolvedWith (provided ok).2.1
  obtain ⟨_,_,read⟩ := prepared_inputs parsed
  have seen := parsed_plan read
  obtain ⟨_,decoded⟩ := seen.inputs
  change id ∈ p.final.job.source.roots
  rw [(seen.roots decoded).1,LinkOptions.roots]
  apply List.mem_append_left
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  obtain ⟨pair,present,rfl⟩ := List.mem_map.mp hint
  exact List.mem_map.mpr ⟨pair,List.mem_eraseDups.mpr (List.mem_flatMap.mpr
    ⟨x.marker,List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem m)),present⟩),rfl⟩

end LinkReference.SectionBounds
