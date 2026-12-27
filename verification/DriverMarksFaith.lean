import DriverMarks
import DriverNoGrowPairRoute
import DriverHomePair
import DriverPCNumberExamples

/-! Marking on the static ld.bfd PC32 pair. The route takes keepAll. To test
the stronger, guard-only premise of Faithful.overlap, expose both marking
operations even when the scheduler skips them. These are model calls, not
a translation of Rust queues, allocation failures or writers. -/
namespace LinkReference.Equivalence.DriverMarksFaith
open DriverMarks LinkRoutes
open DriverPositiveExample.PC (first files program bfd)
open DriverRouteEvidence.Witness (args stages types o1)
open DriverPCNumber.Examples (chosen pc32 allRows)
open DriverNoGrowPair (pair selection)
open LinkShared (second)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option cbv.maxSteps 100000000

/-- Project the two regular definitions in input order. The model has
no assignments or version fold. Symbol rows and section indices are
different coordinates even though both defining rows have index one. -/
def spelling (s : String) : DriverMarks.Bytes := s.toList.map Char.toNat

noncomputable def rows : Table :=
  ["_start","f"].map fun n => (spelling n,DriverHomePair.binding.winners[n]?)

theorem rows_eq : rows = [(spelling "_start",some (0,1)),(spelling "f",some (1,1))] := by
  obtain ⟨_,_,_,_,_,win⟩ := DriverHomePair.lookup
  have start : DriverHomePair.binding.winners["_start"]? = some (0,1) := by
    obtain ⟨f,j,w,owner⟩ := DriverHomePair.boundEntry.position
    have eq : program.link.source.globals[DriverHomePair.entry]!.owner = .regular 0 1 := by kernel_rfl
    rw [eq] at owner
    cases owner
    exact w.lookup
  simp only [rows,List.map_cons,List.map_nil,start,win]

noncomputable def binding : DriverMarks.Binding where
  mid := rows
  assigned := rows
  final := rows
  versions := []
  accepted := by rw [rows_eq]; decide
  assignment := by
    refine ⟨DriverMarks.Bytes × Option DriverMarks.Id,Prod.fst,Prod.snd,rows,rows,?_,?_,
      fun _ _ g h => ⟨g,h,rfl,rfl⟩⟩ <;> rw [rows_eq] <;> rfl
  fresh := fun _ _ h => h
  fold := fun _ _ h => .inl h

noncomputable def prepared : DriverMarks.Prepared where
  binding := binding
  home sym := match chosen[sym.1]!.symbols[sym.2]!.location with
    | .inside n => some (sym.1,n)
    | _ => none
  slot f n := if (f,n) = (0,pc32.symbol) then some 1 else none
  valid := by
    intro f n i h
    split at h
    · cases h
      change 1 < rows.length
      rw [rows_eq]
      decide
    · cases h
  ref f k := if f = 0 then ((DriverPCNumber.numbered chosen)[k]?).map (·.2.2.2.symbol) else none
  entry := spelling (program.options.entry.getD "_start")

theorem target : prepared.early 0 0 = some (1,1) := by
  unfold DriverMarks.Prepared.early
  dsimp only [prepared,binding]
  rw [allRows,rows_eq]
  kernel_rfl

/-- One ordinary edge, no frames or marker groups. The late pass
looks the entry up again in the final table. -/
def graph (sweep : Roots → Option Mask) (p : DriverMarks.Prepared) : Graph where
  frames _ _ := False
  pins _ := False
  late := p.root p.binding.final
  edge ts x y := x = (0,1) ∧ ts 0 0 = some y
  names _ _ := False
  sweep := sweep

abbrev markedTypes := { types with Marks := Roots }

noncomputable def calls (sweep : Roots → Option Mask) : Calls markedTypes.types :=
  let p := prepared
  let g := graph sweep p
  { stages with
    overlaps _ _ _ := allowed p.binding.mid p.binding.versions
    markEarly _ _ _ _ _ := p.root p.binding.mid
    drain _ m := DriverMarks.Path (g.edge p.early) m
    finishMarks _ _ _ _ held := sweep (g.least p.early (fun a => held a ∨ g.late a))
    collect _ _ _ _ _ := sweep (g.least p.bound (g.roots p.bound (p.root p.binding.final)))
    collects _ := program.options.gc
  }

noncomputable def view (sweep : Roots → Option Mask) : DriverMarks.View markedTypes.types where
  prepare _ _ _ _ _ _ := prepared
  graph _ _ _ _ _ := graph sweep prepared
  held := id

theorem runs (sweep : Roots → Option Mask) : Runs (calls sweep) files args (view sweep) := by
  intro x xs raw us d s e b _ _ _ _ _ _ _ _
  refine ⟨fun _ h => h,?_,?_,rfl,rfl⟩
  · funext n
    change prepared.root prepared.binding.mid n = ((False ∨ False) ∨ prepared.root prepared.binding.mid n)
    simp
  · let edge := (graph sweep prepared).edge prepared.early
    let start := prepared.root prepared.binding.mid
    refine ⟨edge,fun _ _ => False,DriverMarks.Path edge start,fun _ _ h => h.resolve_left id,rfl,?_⟩
    funext n
    apply propext
    refine ⟨fun h => .root h,?_⟩
    intro h
    induction h with
    | root h => exact h
    | next _ e ih => exact .next ih (e.resolve_left id)

theorem faithful (sweep : Roots → Option Mask) : Faithful (calls sweep) files args := by
  apply DriverMarks.faithful _ _ _ (runs sweep)
  intro p o a one two three four five _ _ _ h₁ h₂ h₃ h₄ h₅
  cases h₁; cases h₂; cases h₃; cases h₄; cases h₅
  simp [LinkRoutes.Apart]

/-- The original fixture has trivial writers and two total keep-all
operations. Their equality holds even without its false overlap guard. -/
theorem routeFaithful : Faithful stages files args := by
  constructor
  · intros; rfl
  · intro p o a one two three four five _ _ _ h₁ h₂ h₃ h₄ h₅
    cases h₁; cases h₂; cases h₃; cases h₄; cases h₅
    simp [LinkRoutes.Apart]

/-- The actual command disables GC both before and after selection.
Even a failing sweep cannot affect the route's live mask. -/
theorem disabled (sweep : Roots → Option Mask) :
    o1.gc = false ∧ program.options.gc = false ∧
    (calls sweep).collects () = stages.collects () ∧
    LinkRoutes.Stage.live (calls sweep) () pair.files () = some pair.live ∧
    (driven stages).select files args = some pair := by
  refine ⟨by kernel_rfl,selection.off,selection.off,?_,DriverNoGrowPair.run⟩
  have off : (calls sweep).collects () = false := selection.off
  simp only [LinkRoutes.Stage.live,off,Bool.false_eq_true,ite_false]
  rfl

/-- The enlarged calls return the same selected bytes and mask, including
the allocated-section interpretation of that mask on the two inputs. -/
theorem selected (sweep : Roots → Option Mask) :
    (driven (calls sweep)).select files args = some ⟨(),pair.files,(),pair.live⟩ ∧
    ∀ s, DriverNoGrowPair.marks pair program.link.source.files s = true ↔ s ∈ program.sections := by
  constructor
  · exact congrFun (show (fun s => (driven (calls s)).select files args) =
      (fun _ => some ⟨(),pair.files,(),pair.live⟩) by kernel_rfl) sweep
  · rw [DriverNoGrowPair.objects]
    exact DriverNoGrowPair.exact_marks DriverNoGrowPair.run

noncomputable def early (sweep : Roots → Option Mask) :=
  let c := calls sweep
  c.finishMarks () pair.files () () (c.drain pair.files (c.markEarly () pair.files () () ()))

noncomputable def serial (sweep : Roots → Option Mask) :=
  (calls sweep).collect () pair.files () () ()

/-- Exercise every premise of the field on the two bytestrings. In
particular, edges here is the raw call, not Ideal.edges after scheduling. -/
theorem agreement (sweep : Roots → Option Mask) : early sweep = serial sweep := by
  exact (faithful sweep).overlap () ["a.o","b.o"] [first,second] pair.files () () () ()
    rfl rfl rfl rfl rfl rfl binding.accepted rfl

/-- An observation for testing the model. Refuse a missing cross-file
target or insufficient room for the allocated positions. -/
noncomputable def probe (capacity : Nat) (r : Roots) : Option Mask := by
  classical
  exact if r (1,1) ∧ (DriverNoGrowPair.allocated program.link.source.files).length ≤ capacity
    then some pair.live else none

theorem serial_probe (capacity : Nat) :
    serial (probe capacity) = if 6 ≤ capacity then some pair.live else none := by
  let g := graph (probe capacity) prepared
  let reached := g.least prepared.bound (g.roots prepared.bound (prepared.root prepared.binding.final))
  have root : prepared.root prepared.binding.final (0,1) := by
    refine ⟨(0,1),?_,by kernel_rfl⟩
    change (prepared.entry,some (0,1)) ∈ rows
    rw [rows_eq]
    exact List.mem_cons.mpr (.inl (by kernel_rfl))
  have hit : reached (1,1) := by
    intro t inc closed _
    exact closed (0,1) (1,1) ⟨rfl,by rw [← prepared.targets]; exact target⟩
      (inc _ (.inr root))
  change probe capacity reached = _
  simp only [probe,hit,true_and,DriverNoGrowPair.objects,DriverNoGrowPair.positions,List.length_cons,
    List.length_nil]

theorem controls :
    AsksSystemFor (.driver "ld.bfd") files args program ∧ ¬ Excused program ∧
    (calls (probe 6)).overlaps () pair.files () = true ∧
    early (probe 6) = some pair.live ∧ serial (probe 6) = some pair.live ∧
    early (probe 5) = none ∧ serial (probe 5) = none := by
  rw [agreement,agreement,serial_probe,serial_probe]
  exact ⟨bfd.1,bfd.2.2,binding.accepted,rfl,rfl,rfl,rfl⟩

#print axioms faithful
#print axioms routeFaithful
#print axioms disabled
#print axioms selected
#print axioms agreement
#print axioms controls
end LinkReference.Equivalence.DriverMarksFaith
