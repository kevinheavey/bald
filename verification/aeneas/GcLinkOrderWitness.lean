import GcLinkOrder

/-! A skipped file followed by two dependents of the same owner. File
number one finishes first. The last flagged header has sh_link zero. -/
namespace BaldStage.GcLinkOrder.Witness
open Aeneas Aeneas.Std bald_gc_mark.bald_gc_unwind

private instance : bald_gc_mark.Foreign Unit := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

private def header (flags : Std.U64) (link : Std.U32) : bald_gc_mark.bald_elf_abi.Shdr :=
  ⟨0#u32,1#u32,flags,0#u64,0#u64,8#u64,link,0#u32,8#u64,0#u64⟩

private def plain : GcFile Unit :=
  ⟨toStr "",none,.new _,62#u16,false,false,0#u32,(),0#u8,0#u16,none,false,none,
    .new _,.new _,.new _,.new _,.new _,0#usize,none,(),.new _,(),0#usize,.new _,.new _,
    Array.repeat 17#usize 0#u32,.new _,.new _,.new _,.new _,0#u64,(),0#u64,false,(),
    false,false,false,false,.new _,.new _,.new _,none⟩

private def input : GcFile Unit := { plain with
  sections := .from [header 0#u64 0#u32,header 6#u64 0#u32,header 130#u64 1#u32,
    header 130#u64 1#u32,header 130#u64 0#u32] (by simp; scalar_tac)
  may_have_link_order := true
  link_order_sections := .from [2#u32,3#u32,4#u32] (by simp; scalar_tac) }

private def sec (i : Std.U32) : GcSection := ⟨1#u32,i⟩

private theorem sizes : ∀ o ∈ [plain,input], Sized o := by
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  constructor
  · exact ⟨by decide,by decide,by decide⟩
  · exact ⟨by decide,by decide,by decide⟩

/-- The exact conditional edge relation for the suffix, with an arbitrary
frame prefix. Both dependents are reachable and there are no other edges. -/
theorem two (frames : List ArmedFdeGroup) :
    ∃ groups, Appended [plain,input] frames (frames ++ groups) ∧
      (∀ g ∈ groups, OwnedSections.Tight g) ∧
      ∀ a t, ChaseWaiting.Kept groups a t ↔ a = sec 1#u32 ∧ (t = sec 2#u32 ∨ t = sec 3#u32) := by
  have swap : List.Perm [(input,1),(plain,0)] [plain,input].zipIdx := List.Perm.swap ..
  obtain ⟨gs,ran,_⟩ := total (by decide) sizes swap
  have schedule : Scheduled [plain,input] gs :=
    ⟨_,swap,fun _ h => Option.some.inj (ran.symm.trans h)⟩
  obtain ⟨app,tight⟩ := schedule.append (by decide) sizes frames
  refine ⟨gs,app,tight,fun a t => ?_⟩
  rw [kept app (by decide) sizes]
  have empty : edges plain 0 = [] := by
    unfold edges
    rw [ite_eq_left (by exact ⟨rfl,by decide⟩)]
  have pairs : edges input 1 = [(sec 1#u32,sec 2#u32),(sec 1#u32,sec 3#u32)] := by
    unfold edges
    rw [ite_eq_right (by decide),ite_eq_left (by exact ⟨by decide,by decide⟩)]
    rfl
  change (∃ p ∈ [(plain,0),(input,1)], (a,t) ∈ edges p.1 p.2) ↔ _
  simp [empty,pairs,and_or_left]

/-- A worker that renumbers after filtering would put the owner in file
zero. A reversed edge or a zero-link record would also change the result. -/
theorem controls :
    ∃ groups, Appended [plain,input] [] groups ∧
      ChaseWaiting.Kept groups (sec 1#u32) (sec 3#u32) ∧
      ¬ChaseWaiting.Kept groups ⟨0#u32,1#u32⟩ (sec 3#u32) ∧
      ¬ChaseWaiting.Kept groups (sec 2#u32) (sec 1#u32) ∧
      ¬ChaseWaiting.Kept groups (sec 0#u32) (sec 4#u32) := by
  obtain ⟨gs,app,_,exact_⟩ := two []
  refine ⟨gs,app,(exact_ ..).mpr ⟨rfl,.inr rfl⟩,?_,?_,?_⟩
  · intro k
    exact (show (0#u32 : Std.U32) ≠ 1#u32 by decide) (congrArg (·.file) ((exact_ ..).mp k).1)
  · intro k
    exact (show (2#u32 : Std.U32) ≠ 1#u32 by decide) (congrArg (·.section) ((exact_ ..).mp k).1)
  · intro k
    exact (show (0#u32 : Std.U32) ≠ 1#u32 by decide) (congrArg (·.section) ((exact_ ..).mp k).1)

/-- The least marking with just these conditional edges, for any roots.
A live owner retains both dependents. Even making both dependents roots
cannot retain an otherwise dead owner or the section with no owner. -/
theorem marks :
    ∃ groups, Appended [plain,input] [] groups ∧
      ∀ (roots : Set GcSection) t, t ∈ LateMarks.Least (ChaseWaiting.Kept groups) (fun _ => ∅) roots ↔
        t ∈ roots ∨ sec 1#u32 ∈ roots ∧ (t = sec 2#u32 ∨ t = sec 3#u32) := by
  obtain ⟨gs,app,_,exact_⟩ := two []
  refine ⟨gs,app,fun roots t => ⟨fun h => ?_,?_⟩⟩
  · refine h {u | u ∈ roots ∨ sec 1#u32 ∈ roots ∧ (u = sec 2#u32 ∨ u = sec 3#u32)}
      (fun _ m => .inl m) ?_ (Set.empty_subset _)
    intro a b edge held
    obtain ⟨rfl,target⟩ := (exact_ a b).mp edge
    exact .inr ⟨held.elim id And.left,target⟩
  · intro held s sub closed _
    rcases held with root | ⟨owner,target⟩
    · exact sub root
    · exact closed _ _ ((exact_ _ _).mpr ⟨rfl,target⟩) (sub owner)

/-- Filtering out the second file, or silently wrapping a file number,
would give the wrong suffix even with an existing frame prefix. -/
theorem reject (frames : List ArmedFdeGroup) :
    ¬Appended [plain,input] frames frames ∧ gather [(input,2^32)] = none := by
  constructor
  · intro lost
    have app : Appended [plain,input] frames (frames ++ []) := by simpa using lost
    obtain ⟨gs,ok,_,rel⟩ := two frames
    have live := (rel _ _).mpr ⟨rfl,Or.inl rfl⟩
    have missing := (kept app (by decide) sizes _ _).mpr ((kept ok (by decide) sizes _ _).mp live)
    obtain ⟨_,mem,_⟩ := missing
    cases mem
  · simp [gather,job]

#print axioms reject
#print axioms marks
#print axioms two
#print axioms controls
end BaldStage.GcLinkOrder.Witness
