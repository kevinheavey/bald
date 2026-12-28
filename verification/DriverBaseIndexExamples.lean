import DriverBaseIndexLayout
import DriverOpenStaticWitness

/-! Two distinct input files both use section number one. The rows are
deliberately reversed relative to selection order. -/
namespace SystemLink.Stages.DriverBaseIndex.Examples
open Meaning Std.HashMap

set_option maxRecDepth 8192

def code : Atom :=
  ⟨0,{ (default : Contribution) with
    index := 1, name := ".text", kind := 1,
    flags := 6, align := 1, size := 1, data := ⟨#[0xc3]⟩ }⟩

def data : Atom :=
  ⟨1,{ (default : Contribution) with
    index := 1, name := ".data", kind := 1,
    flags := 3, align := 8, size := 8, data := ⟨Array.replicate 8 0⟩ }⟩

def program : Selection :=
  { options := {fixed := true}, link := default, named := {0,1}, atoms := #[code,data] }

def rows : List (Nat × Nat) := [(1,0x4010b8),(0,0x4000b0)]
def places := install program rows { startup := some (0x4000b8,0x4000b8) }

theorem valid : Indexed program rows := by
  refine ⟨by decide,by decide,?_⟩
  simp [rows,program]

theorem two : ∃ b f, File.open b places.startup = .ok f ∧
    (Case.mk program places f).listed = true ∧
    (Case.mk program places f).present.Perm rows ∧
    places.base[(0,1)]? = some 0x4000b0 ∧ places.base[(1,1)]? = some 0x4010b8 := by
  obtain ⟨b,f,_,ok⟩ := DriverOpenStatic.Witness.opens
  refine ⟨b,f,ok,listed valid (.refl _),(addresses valid _ f).2,?_,?_⟩
  · exact (valid.lookup _ _).mpr ⟨0,by decide,rfl⟩
  · exact (valid.lookup _ _).mpr ⟨1,by decide,rfl⟩

def image : Image :=
  { (default : Image) with
    plan := program.plan
    layout := { (default : Layout) with atoms := #[0x4000b0,0x4010b8] } }

theorem folded (f : File) :
    let c : Case := ⟨program,ofLayout image program f.view f.bytes,f⟩
    c.listed = true ∧ c.present.Perm [(0,0x4000b0),(1,0x4010b8)] :=
  ofLayout_addresses image program f rfl valid.distinct

theorem repeated : ¬ Indexed program [(0,10),(0,20)] :=
  fun h => (by decide : ¬ ([(0,10),(0,20)].map Prod.fst).Nodup) h.once

theorem outside : ¬ Indexed program [(2,10)] :=
  fun h => (by decide : ¬ 2 < program.atoms.size) (h.small (2,10) (by decide))

/-- A duplicate key causes present to count the same map entry twice. -/
theorem aliasing (f : File) :
    let p := {program with atoms := #[code,code]}
    (Case.mk p (install p [(0,10)] {}) f).listed = false := by
  simp [Case.listed,Case.present,install,bases,ofList_cons,size_insert]
  simp only [getElem?_insert,getElem?_empty]
  decide +kernel

theorem extra (f : File) :
    (Case.mk program {places with base := places.base.insert (2,1) 10} f).listed = false := by
  simp [Case.listed,Case.present,places,install,bases,rows,ofList_cons,insertMany_cons,size_insert,mem_insert]
  simp only [getElem?_insert,getElem?_empty]
  decide +kernel

/-- A wrong address survives the cardinality check but fails exact coverage. -/
theorem changed (f : File) :
    let c := Case.mk program {places with base := places.base.insert (0,1) 10} f
    c.listed = true ∧ ¬ c.present.Perm rows := by
  refine ⟨?_,fun perm => ?_⟩
  · simp [Case.listed,Case.present,places,install,bases,rows,ofList_cons,insertMany_cons,size_insert,mem_insert]
    simp only [getElem?_insert,getElem?_empty]
    decide +kernel
  have mem := perm.mem_iff.mpr (by decide : (0,0x4000b0) ∈ rows)
  obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨a,found,eq⟩ := Option.map_eq_some_iff.mp hit
  cases eq
  change (places.base.insert (0,1) 10)[(0,1)]? = some 0x4000b0 at found
  simp at found

#print axioms two
#print axioms folded
#print axioms repeated
#print axioms outside
#print axioms aliasing
#print axioms extra
#print axioms changed
end SystemLink.Stages.DriverBaseIndex.Examples
