import DriverLoadPairExamples
import DriverStaticOpenFinishExample
import DriverSlotPair
import DriverNoGrowPair

/-! Replace the unit layout in DriverStaticOpenFinish.Example by numbered
pieces and room coordinates. As in that fixture the image is supplied by
the Lean linker. The Rust writer remains outside the model. -/
namespace LinkReference.Equivalence.DriverPairAddresses
open SystemLink SystemLink.Meaning SystemLink.Stages
open DriverPositiveExample.PC
open DriverRouteEvidence.Witness (args)
open DriverStaticOpenFinish (disabled)
open DriverStaticOpenFinish.Example (run)
open DriverWitness (between)
noncomputable section
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Addresses where
  rooms : LayoutImage
  startup : Option (Nat × Nat)

abbrev Placement := List Piece × Addresses

/-- Keep the room index separate from the input section number. A zero-size
piece still has a base, even when it shares it with another piece. -/
def numbered (ps : List Piece) (im : LayoutImage) : List (Section × Nat) :=
  ps.map fun s => ((s.file,s.index),im.places[s.room]!.addr + s.offset)

def interpret (l : Placement) : SystemLink.Meaning.Places :=
  {base := .ofList (numbered l.1 l.2.rooms),startup := l.2.startup}

/-- The piece order checked by Serves lets us dispense with the selection
when reading the returned placement. No second enumeration at write time. -/
theorem base {c : Case} {keep : Section → Bool} {x : LayoutInput} {l : LayoutResult}
    (laid : Laid c keep x l []) (startup : Option (Nat × Nat)) :
    (interpret (l.pieces,⟨l.image,startup⟩)).base = c.places.base := by
  rw [laid.base,List.append_nil]
  unfold bases
  change Std.HashMap.ofList (numbered l.pieces l.image) = _
  congr 1
  unfold LayoutResult.rows numbered
  rw [List.map_map]
  have parts := laid.contents.trans laid.parts
  generalize placed c.program keep = ids at parts ⊢
  generalize l.pieces = ps at parts ⊢
  induction ids generalizing ps with
  | nil => cases ps <;> simp_all
  | cons i ids ih =>
    cases ps with
    | nil => simp at parts
    | cons s ps =>
      simp only [List.map_cons,List.cons.injEq] at parts
      simp only [List.zip_cons_cons,List.map_cons,List.cons.injEq]
      refine ⟨?_,ih ps parts.2⟩
      change ((s.toLayoutPart.file,s.toLayoutPart.index),l.address s) = _
      rw [parts.1]
      rfl

def types : Between :=
  {between with
    Placed := List Piece, Shape := List Piece, Sections := List Piece,
    Addresses := Addresses}

abbrev Run := LinkRoutes.Program types.types

def layout : LayoutResult :=
  DriverLoadPair.project case.program image.layout (LinkReference.loads file)

theorem projected : layout = LoadPair.result := LoadPair.delivered.2.2.1

def result : Placement := (LoadPair.result.pieces,⟨LoadPair.result.image,image.startup⟩)

private abbrev original := DriverStaticOpenFinish.Example.calls

/-- Keep the example's selection, scan and byte stores. Carry the pieces
through the shape and frame calls and assign their projected rooms. -/
def calls : LinkRoutes.Calls types.types where
  openInputs := original.openInputs
  select := original.select
  parse := original.parse
  comdat := original.comdat
  globals := original.globals
  edges := original.edges
  winners := original.winners
  bind := original.bind
  overlaps := original.overlaps
  markEarly := original.markEarly
  drain := original.drain
  finishMarks := original.finishMarks
  collect := original.collect
  collects := original.collects
  kept := original.kept
  classify := original.classify
  undefined := original.undefined
  bin := original.bin
  references := original.references
  scan := original.scan
  place _ _ _ _ _ := some layout.pieces
  shape _ _ _ ps _ _ := some ps
  frames _ _ _ ps _ := some ps
  assign _ _ _ _ _ := some ⟨layout.image,image.startup⟩
  first := original.first
  next _ _ _ _ _ := none
  count := original.count
  sizes ps := ps.map (·.size)
  sections ps := ps
  extent x os y _ _ := original.extent x os y () ()
  contents x os y _ _ := original.contents x os y () ()
  dynamic x os y _ _ := original.dynamic x os y () ()
  unwind x os y _ _ := original.unwind x os y () ()
  tables x os y _ _ := original.tables x os y () ()
  headers x os y _ _ := original.headers x os y () ()
  identify := original.identify

def prior (x : Run) : LinkRoutes.Program between.types :=
  ⟨x.settings,x.files,x.binding,x.live⟩

def meaning : Meanings Run types.Slots Placement where
  invocation := .driver "ld.bfd"
  on := DriverStaticOpenFinish.Example.meaning.on
  knows x := DriverStaticOpenFinish.Example.meaning.knows (prior x)
  slots := JoinWitness.Run.slots
  changes x := JoinWitness.Run.changes x.settings
  places _ := interpret

def pair : Run := ⟨run,[],(),fun _ _ => true⟩

theorem selected : (driven (disabled calls)).select files args = some pair := rfl

theorem placed (x : Run) (t : types.Slots) :
    (driven (disabled calls)).place x t = some result := by
  have step : (driven (disabled calls)).place x t =
      some (layout.pieces,⟨layout.image,image.startup⟩) := rfl
  rw [step,projected]
  rfl

theorem agrees : interpret result = places := by
  have h : (interpret result).base = places.base := base LoadPair.laid image.startup
  change ({base := (interpret result).base,startup := image.startup} : SystemLink.Meaning.Places) = _
  rw [h,← startup_same]
  kernel_rfl

/-- No assumptions on scan soundness or placement success for this pair. -/
theorem ready : Ready (driven (disabled calls)) meaning files args program []
    (fun _ => true) pair run result := by
  have ref : (referenceFor (.driver "ld.bfd") files args).isSome := by rw [bfd.2.1]; rfl
  have chose : Chose meaning files args program [] (fun _ => true) pair :=
    ⟨⟨⟨rfl,rfl⟩,bfd.1,ref⟩,rfl,rfl,rfl,rfl⟩
  exact ⟨chose,rfl,DriverSlotPair.sound rfl chose run,placed _ _⟩

/-- Every Ready result maps to the original writer interface with exactly
the same Places. In particular no choice of a scan value can substitute
a different base map for the one reconstructed from placement. -/
theorem downstream {fs argv p extra kept x t l}
    (r : Ready (driven (disabled calls)) meaning fs argv p extra kept x t l) :
    Ready (driven (disabled original)) DriverStaticOpenFinish.Example.meaning
      fs argv p extra kept (prior x) t ((),()) ∧
    meaning.places t l = DriverStaticOpenFinish.Example.meaning.places t ((),()) := by
  refine ⟨⟨⟨r.chose.linked,r.chose.allowed,r.chose.knows⟩,r.scanned,r.enough,rfl⟩,?_⟩
  have scan : x.settings = t := Option.some.inj r.scanned
  have setting : x.settings = run :=
    congrArg LinkRoutes.Program.settings r.chose.knows.1
  rw [Option.some.inj (r.placed.symm.trans (placed x t)),← scan,setting]
  exact agrees

/-- Use the layout conditions established from the decoded LOADs on the
file actually returned by the example's stores. -/
theorem owes : Owes (driven (disabled calls)) meaning .layout := by
  intro fs argv p extra kept x t l b f r made _ read
  obtain ⟨old,same⟩ := downstream r
  obtain ⟨fixed,grown,_⟩ := old.chose.knows
  have write : (driven (disabled original)).write (prior x) t ((),()) = some b := made
  rw [fixed] at write
  have eq := Option.some.inj (write.symm.trans (DriverStaticOpenFinish.Example.written _ _))
  have scan : run = t := by
    have h : (prior x).settings = t := Option.some.inj old.scanned
    rw [fixed] at h
    exact h
  rw [eq] at read
  subst t
  rw [same] at read ⊢
  change File.open file places.startup = .ok f at read
  have openedEq := Except.ok.inj (read.symm.trans LoadPair.delivered.2.1)
  subst f
  change Delivers .layout ⟨p.grown extra,places,opened⟩
  rw [grown,case_is]
  exact LoadPair.layout.delivers

/-- Resolve the numbered caller and target through the returned value.
The reader maps the four bytes at the caller's offset into the RX load. -/
theorem field {fs argv p extra kept x t l}
    (r : Ready (driven (disabled calls)) meaning fs argv p extra kept x t l) :
    ∃ src dst, (meaning.places t l).base[(0,1)]? = some src ∧
      (meaning.places t l).base[(1,1)]? = some dst ∧
      case.near (src + 3) 4 = some 4099 ∧
      src + 7 + Relr.Elf.number file 4099 4 = dst := by
  rw [Option.some.inj (r.placed.symm.trans (placed x t))]
  obtain ⟨near,value,_⟩ := LoadPair.displacement
  refine ⟨0x401000,0x401008,?_,?_,near,?_⟩
  · exact Std.HashMap.getElem?_ofList_of_mem (k := (0,1))
      (l := numbered result.1 result.2.rooms) (by simp)
      (by decide +kernel) (by decide +kernel)
  · exact Std.HashMap.getElem?_ofList_of_mem (k := (1,1))
      (l := numbered result.1 result.2.rooms) (by simp)
      (by decide +kernel) (by decide +kernel)
  · rw [value]

/-- Both text sections have index one. Dropping the second file's pieces
loses the target while the caller still has its original address. -/
theorem controls :
    ¬ Excused program ∧ (driven (disabled calls)).write pair run result = some file ∧
    (numbered result.1 result.2.rooms).map Prod.fst =
      DriverNoGrowPair.allocated #[a,SystemExample.b] ∧
    let cut := interpret (result.1.filter (fun s => s.file == 0),result.2)
    cut.base[(0,1)]? = some 0x401000 ∧ cut.base[(1,1)]? = none := by
  refine ⟨bfd.2.2,DriverStaticOpenFinish.Example.written run ((),()),?_,?_,?_⟩
  · rw [DriverNoGrowPair.positions]; kernel_rfl
  · exact Std.HashMap.getElem?_ofList_of_mem (k := (0,1))
      (l := numbered (result.1.filter (fun s => s.file == 0)) result.2.rooms) (by simp)
      (by decide +kernel) (by decide +kernel)
  · exact Std.HashMap.getElem?_ofList_of_contains_eq_false
      (l := numbered (result.1.filter (fun s => s.file == 0)) result.2.rooms) (by kernel_rfl)

#print axioms field
#print axioms base
#print axioms ready
#print axioms downstream
#print axioms owes
#print axioms controls
end
end LinkReference.Equivalence.DriverPairAddresses
