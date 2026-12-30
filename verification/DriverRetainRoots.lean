import DriverOwesJoinStatic
import ImageStageJoin
import SelectionStage

/-! From selection's lost-section check to the kept sections of the opened image.
Use the actual lookup after binding. No choice between definitions is needed. -/
namespace LinkReference.Equivalence.DriverRetainRoots
open Std SystemLink SystemLink.Stages SystemLink.Meaning

variable {p : Selection} {ch : Chosen} {a : Atom}

/-- This includes entry, init, fini and export targets as well as -u. -/
def Root (p : Selection) (a : Atom) : Prop :=
  Live.implicit a.data = true ∨
    ∃ k ∈ Chosen.roots p, ∃ off, p.link.place k = .inside a.file a.data.index off

theorem undefinedRoot {name : String} {k : Key} {off : Nat}
    (arg : name ∈ p.options.undefined) (lookup : p.link.source.index[name]? = some k)
    (loc : p.link.place k = .inside a.file a.data.index off) : Root p a := by
  refine .inr ⟨k,List.mem_append_left _ (List.mem_filterMap.mpr ⟨name,?_,lookup⟩),off,loc⟩
  simp [arg]

/-- The implicit list excludes frames. The named list checks membership
in the selected atoms, even for a symbol with a known definition. -/
theorem kept (fits : ch.Fits p) (mem : a ∈ p.atoms) (size : a.data.size ≠ 0)
    (one : Case.whole a.data = true) (root : Root p a) :
    ch.keeps p (a.file,a.data.index) = true := by
  have none_ : (ch.lost p).isEmpty = true := fits _
    (List.getElem_mem (l := ch.conditions p) (n := 5) (by simp [Chosen.conditions]))
  have empty := List.isEmpty_iff.mp none_
  unfold Chosen.lost at empty
  have keep := List.filter_eq_nil_iff.mp empty (a.file,a.data.index) (by
    simp only [List.mem_append,List.mem_flatMap]
    rcases root with imp | ⟨k,hk,off,loc⟩
    · refine .inl (.inl (List.mem_map.mpr ⟨a,?_,rfl⟩))
      rw [Array.mem_toList_iff,Array.mem_filter]
      exact ⟨mem,by simp [size,(Bool.and_eq_true_iff.mp one).2,imp]⟩
    · have known : (Chosen.known p).contains (a.file,a.data.index) = true := by
        rw [Chosen.known,HashSet.ofArray_eq_ofList,HashSet.contains_ofList,List.contains_iff_mem,
          Array.mem_toList_iff,Array.mem_map]
        exact ⟨a,mem,rfl⟩
      exact .inr ⟨k,.inl (.inl hk),.inl (by simp [Chosen.target,loc,known])⟩)
  simpa [Chosen.keeps] using keep

/-- Slots.source may restore original code bytes. Only the SHF_MERGE bit
of matching original code matters here. The name is preserved by construction. -/
def MergeStable (p : Selection) : Prop :=
  ∀ a ∈ p.atoms, a.data.code = true →
    let d := Chosen.original p a
    d.size = a.data.size → d.name = a.data.name →
    Case.mergeable d = Case.mergeable a.data

theorem sourceWhole (stable : MergeStable p) (mem : a ∈ p.atoms)
    (one : Case.whole a.data = true) : whole (Slots.source p a) = true := by
  unfold Slots.source
  dsimp only
  split
  · next test =>
    simp only [Bool.and_eq_true,beq_iff_eq] at test
    change whole (Chosen.original p a) = true
    unfold whole Frames.named
    rw [stable a mem test.1.1 test.1.2 test.2,show (Chosen.original p a).name = _ from test.2]
    exact one
  · exact one

variable {c : Case} {x : LayoutInput} {l : LayoutResult} {more : List (Nat × Nat)}

/-- Exhibit the actual piece address, including for roots with no incoming edges. -/
theorem placedRoot (fits : ch.Fits c.program) (stable : MergeStable c.program)
    (laid : Laid c (ch.keeps c.program) x l more)
    (mem : a ∈ c.program.atoms) (size : a.data.size ≠ 0)
    (one : Case.whole a.data = true) (root : Root c.program a) :
    ∃ s ∈ l.pieces, c.places.base[((a.file,a.data.index) : Section)]? = some (l.address s) := by
  have keep := kept fits mem size one root
  have src := sourceWhole stable mem one
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp mem
  have get : c.program.atoms[i]! = c.program.atoms[i] := getElem!_pos ..
  have mi : i ∈ placed c.program (ch.keeps c.program) := mem_placed.mpr
    ⟨lt,by rw [get]; exact keep,by rw [get]; exact src⟩
  obtain ⟨n,is⟩ := List.mem_iff_getElem?.mp mi
  obtain ⟨s,piece,_⟩ := laid.piece is
  have found := laid.found (laid.rowed is piece)
  rw [get] at found
  exact ⟨s,List.mem_iff_getElem?.mpr ⟨n,piece⟩,found⟩

theorem required (fits : ch.Fits c.program) (stable : MergeStable c.program)
    (laid : Laid c (ch.keeps c.program) x l more) : c.required = true := by
  unfold Case.required
  simp only [Array.all_eq_true_iff_forall_mem,Bool.or_eq_true,beq_iff_eq]
  intro a mem
  by_cases z : a.data.size = 0
  · exact .inl (.inl (.inl (.inl z)))
  by_cases w : Case.whole a.data = true
  case neg => exact .inl (.inl (.inr (by simpa using w)))
  by_cases root : Root c.program a
  case neg =>
    refine .inl (.inr ?_)
    simp only [Bool.not_eq_true',Bool.or_eq_false_iff]
    refine ⟨by simpa using fun e => root (.inl e),?_⟩
    rw [Bool.eq_false_iff]
    intro named
    rw [HashSet.contains_ofList,List.contains_iff_mem,List.mem_filterMap] at named
    obtain ⟨name,mn,is⟩ := named
    cases at_ : c.link.source.index[name]? with
    | none => simp [at_] at is
    | some key =>
      simp only [at_,Option.bind_eq_bind,Option.bind_some] at is
      split at is
      · next f n off e => cases is; exact root (undefinedRoot mn at_ e)
      · cases is
  obtain ⟨s,_,found⟩ := placedRoot fits stable laid mem z w root
  refine .inr ?_
  rw [HashMap.contains_eq_isSome_getElem?,found]
  rfl

/-- Supply three fields of the static layout join from the same placements. -/
theorem layout (fits : ch.Fits c.program) (stable : MergeStable c.program)
    (laid : Laid c (ch.keeps c.program) x l more)
    (entry : c.enters = true) (ranges : c.ranges = true) (walked : c.walked = true)
    (headers : c.headers = true) (stepped : c.stepped = true) (pages : c.pages = true) :
    DriverOwesJoin.Layout c :=
  ⟨addresses laid,overlaps laid,required fits stable laid,entry,ranges,walked,headers,stepped,pages⟩

#print axioms undefinedRoot
#print axioms kept
#print axioms sourceWhole
#print axioms placedRoot
#print axioms required
#print axioms layout
end LinkReference.Equivalence.DriverRetainRoots
