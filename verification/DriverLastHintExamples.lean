import DriverLastHint

/-! A one-object stage model. Changing only the recount moves the text
past one more unwind row. Slot and section results record the round too. -/
namespace DriverLastHint.Examples
open LinkRoutes SystemLink.Stages
open LinkReference.Equivalence (Between driven)

abbrev types : Between :=
  ⟨Setting,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Nat,Nat,Nat,Nat,Nat,Nat,Nat⟩

def setting : Setting :=
  {shared := false, moves := false, page := 4096, relro := false, now := false, stack := none}

def program : Program types.types := ⟨setting,[()],(),fun _ _ => true⟩
def base := 0x400100

def report (rows addr : Nat) : Report where
  image := ⟨#[⟨base,256,addr-base⟩,⟨addr,addr-0x400000,16⟩],[],addr-0x400000+16,0⟩
  dynamicInfo := false
  generatedPltUnwind := false
  rows := some rows
  reserved := (addr-base)/8
  relax := true
  noRelaxableAddresses := false
  wideSymbols := false

def calls (rows : Nat) : Calls types.types where
  openInputs _ _ := some (setting,())
  select _ _ _ := some [()]
  parse _ := some ()
  comdat _ _ := some ()
  globals _ _ := some ()
  edges _ _ := some ()
  winners _ _ _ _ := ()
  bind _ _ _ _ := some ()
  overlaps _ _ _ := false
  markEarly _ _ _ _ _ := ()
  drain _ _ := ()
  finishMarks _ _ _ _ _ := some fun _ _ => true
  collect _ _ _ _ _ := some fun _ _ => true
  collects _ := false
  kept _ _ _ := true
  classify _ _ _ := some ()
  undefined _ _ _ _ := some ()
  bin _ _ _ _ := some ()
  references _ _ _ h := some h
  scan _ _ _ _ refs _ := some refs
  place _ _ _ _ h := some (Nat.mul 8 h)
  shape _ _ _ bytes _ _ := some bytes
  frames _ _ _ bytes _ := some bytes
  assign _ _ _ bytes _ := some (Nat.add base bytes)
  first := (1 : Nat)
  next q _ _ _ addr := retry q (report rows addr) id (some (0 : Nat))
  count := id
  sizes n := [n]
  sections := id
  extent _ _ _ _ _ := none
  contents _ _ _ _ _ := none
  dynamic _ _ _ _ _ := none
  unwind _ _ _ _ _ := none
  tables _ _ _ _ _ := none
  headers _ _ _ _ _ := none
  identify _ b := some b

def policy (n : Nat) : Policy (calls n) program :=
  ⟨setting,report n,fun _ => id,fun _ => some (0 : Nat),fun _ => rfl⟩

theorem ordinary : Ordinary (policy 1).setting ((policy 1).report (base+8)) := by
  refine ⟨rfl,rfl,rfl,rfl,?_,fun _ _ => rfl,?_⟩
  · have short : small (report 1 (base+8)) = true := by decide +kernel
    simp only [small,Array.all_eq_true_iff_forall_mem,decide_eq_true_eq] at short
    exact short
  · intro n h
    exact (Option.some.inj h).symm

theorem one (files : CoreLink.Files) :
    Stage.inputs (calls 1) files [] = some program ∧
    Ideal.settled (calls 1) files [] (1 : Nat) = some () ∧
    Stage.Last (calls 1) program (1 : Nat) ∧
    (driven (calls 1)).scan program = some (1 : Nat) ∧
    (driven (calls 1)).place program (1 : Nat) = some (8,base+8) := by
  have last := (first_last (policy 1) ordinary rfl).1
  refine ⟨rfl,settled (policy 1) ordinary rfl rfl,last,?_,?_⟩ <;>
    simp only [driven,Stage.arrange,Stage.assign,last_eq last] <;> rfl

theorem two :
    ¬ Stage.Last (calls 2) program (1 : Nat) ∧
    Stage.Last (calls 2) program (2 : Nat) ∧
    Stage.slots (calls 2) program (1 : Nat) = some (1 : Nat) ∧
    Stage.addresses (calls 2) program (1 : Nat) = some (base+8) ∧
    (driven (calls 2)).scan program = some 2 ∧
    (driven (calls 2)).place program (2 : Nat) = some (16,base+16) := by
  have first : Stage.addresses (calls 2) program (1 : Nat) = some (base+8) := rfl
  have second : Stage.addresses (calls 2) program (2 : Nat) = some (base+16) := rfl
  have last : Stage.Last (calls 2) program (2 : Nat) := by
    have more : retry setting (report 2 (base+8)) id (some 0) = some 2 := by decide +kernel
    refine ⟨.next .first first more,fun a ha => ?_⟩
    rw [second] at ha
    cases ha
    change retry setting (report 2 (base+16)) id (some 0) = none
    decide +kernel
  refine ⟨fun h => ?_,last,rfl,first,?_,?_⟩
  · have bad : (1 : Nat) = 2 := last_unique h last
    contradiction
  · simp only [driven,last_eq last]
    rfl
  · simp only [driven,Stage.arrange,Stage.assign,last_eq last]
    rfl

/-- Even successful assignment does not discharge the undefined-symbol gate. -/
def missing : Calls types.types := {calls 1 with undefined := fun _ _ _ _ => none}

example : Stage.assign missing program = some (base+8) ∧ (driven missing).scan program = none := by
  let adapter : Policy missing program :=
    ⟨setting,report 1,fun _ => id,fun _ => some (0 : Nat),fun _ => rfl⟩
  have ok : Ordinary adapter.setting (adapter.report (base+8)) := ordinary
  obtain ⟨_,_,_,_,scan,_⟩ := results adapter ok rfl
  exact ⟨(first_last adapter ok rfl).2,scan⟩

def failed : Calls types.types := {calls 1 with assign := fun _ _ _ _ _ => none}

example : Stage.Last failed program (1 : Nat) ∧ Stage.assign failed program = none := by
  have last : Stage.Last failed program (1 : Nat) := ⟨.first,fun _ h => by cases h⟩
  exact ⟨last, by rw [Stage.assign,last_eq last]; rfl⟩

example : fast setting (report 1 (limit - 16)) = false := by decide +kernel
example : fast setting {report 1 (base+8) with wideSymbols := true} = false := by decide +kernel

#print axioms ordinary
#print axioms one
#print axioms two
end DriverLastHint.Examples
