import ImageStageRoutines

/-! A static program whose `.init` has two pieces from two files, of 3 bytes and of 1 byte, with a no-op of 5 bytes between them. All assumptions of `routine_parts` hold for it. -/
namespace SystemLink.Stages.RoutinesExample
open Std SystemLink SystemLink.Meaning SystemLink.Stages

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000
set_option cbv.maxSteps 12000000

def first : Contribution :=
  {index := 1,name := ".init",kind := 1,flags := 6,align := 8,size := 3,stride := 0,link := 0,data := ⟨#[0x48,0xff,0xc0]⟩,relocs := #[]}
def second : Contribution := {first with size := 1,data := ⟨#[0xc3]⟩}

private def object (path : String) (d : Contribution) (names : Array InputSymbol) : ObjectFile :=
  {(default : ObjectFile) with path,machine := .x86,sections := #[default,d],symbols := #[default]++names}

def program : Selection :=
  {options := {fixed := true},atoms := #[⟨0,first⟩,⟨1,second⟩],named := {0,1}
   link := {bases := #[2,2],source := {
     files := #[object "one.o" first #[{name := "_start",binding := 1,kind := 2,visibility := 0,location := .inside 1,value := 0,size := 3}],object "two.o" second #[]]
     dropped := #[{},{}],names := #[#[none,some 0],#[none]]
     globals := #[{name := "_start",owner := .regular 0 1,regular := true,strong := true}],index := {("_start",0)}}}}

def kept : Section → Bool := fun _ => true

def input : LayoutInput := .of program kept false [] []

def result : LayoutResult :=
  {rooms := #[{name := ".init",size := 9,align := 8,code := true}],pieces := [⟨.of program 0,0,0⟩,⟨.of program 1,0,8⟩],seats := [],names := []
   image := {places := #[⟨0x400078,120,9⟩],headers := [(⟨1,0,0x400000,129,129⟩,5,4096)],finish := 129,pointer := 0}}

def places : Places := {base := bases program (result.rows program kept ++ []),edge := .ofList result.names,startup := some (0,0)}

theorem laid (f : File) : Laid ⟨program,places,f⟩ kept input result [] := by
  refine ⟨?_,rfl,rfl,by simp,rfl,?_⟩
  · unfold LayoutResult.Serves
    decide_cbv
  · dsimp only
    decide +kernel

/-- Bald keeps both pieces. -/
theorem there : ∀ i < program.atoms.size, i ∈ placed program kept := by decide_cbv

/-- Each file has only one. -/
theorem orderly : ∀ i j, i < program.atoms.size → j < program.atoms.size → program.atoms[i]!.file = program.atoms[j]!.file →
    (i < j ↔ program.atoms[i]!.data.index < program.atoms[j]!.data.index) := by
  intro i j hi hj same
  change i < 2 at hi
  change j < 2 at hj
  have : i = 0 ∨ i = 1 := by omega
  have : j = 0 ∨ j = 1 := by omega
  rcases ‹i = 0 ∨ i = 1› with rfl|rfl <;> rcases ‹j = 0 ∨ j = 1› with rfl|rfl <;> first | exact absurd same (by decide) | decide

def bytes : ByteArray := ⟨#[
  127,69,76,70,2,1,1,0,0,0,0,0,0,0,0,0,2,0,62,0,1,0,0,0,120,0,64,0,0,0,0,0,64,0,0,0,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,0,0,64,0,56,0,1,0,64,0,0,0,0,0,1,0,0,0,5,0,0,0,0,0,0,0,0,0,0,0,
  0,0,64,0,0,0,0,0,0,0,64,0,0,0,0,0,129,0,0,0,0,0,0,0,129,0,0,0,0,0,0,0,0,16,0,0,0,0,0,0,
  72,255,192,15,31,68,0,0,195]⟩

theorem opens : ∃ f, File.open bytes places.startup = .ok f ∧ f.bytes = bytes ∧ f.view.offset bytes 0x40007b 5 = some 123 := by
  have ok : ((View.read bytes .x86 places.startup).toOption.map fun v => v.offset bytes 0x40007b 5) = some (some 123) := by decide +kernel
  unfold File.open
  split
  · next v e => rw [e] at ok; exact ⟨_,rfl,rfl,Option.some.inj ok⟩
  · next e => rw [e] at ok; cases ok

/-- The two pieces as the claim finds them. -/
theorem pieces (f : File) : Case.parts ⟨program,places,f⟩ (·.name == ".init") = some [(0,0x400078),(1,0x400080)] ∧
    Case.parts ⟨program,places,f⟩ (·.name == ".fini") = some [] := by
  refine ⟨?_,?_⟩ <;> cbv

theorem in_turn (f : File) : ∀ t ∈ [".init",".fini"], ∃ ps, Case.parts ⟨program,places,f⟩ (·.name == t) = some ps ∧
    Case.inTurn (Case.ordered ⟨program,places,f⟩) ps = true ∧ ∀ y ∈ ps.zip (ps.drop 1), y.1.2+(Case.data ⟨program,places,f⟩ y.1.1).size ≤ y.2.2 := fun _ mem =>
  routine_parts (laid f) mem (fun i lt _ _ => there i lt) orderly

#print axioms in_turn
end SystemLink.Stages.RoutinesExample
