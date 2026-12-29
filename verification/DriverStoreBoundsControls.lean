import DriverStoreBoundsOutput
import DriverExtentExamples

/-! A stripped table tail, an eight-byte text share and a PC32 store
ending exactly at its right edge. The output has three unloaded bytes
and five bytes of alignment before the section names. -/
namespace DriverStoreBounds.Controls
open LinkRoutes DriverWriters DriverWriters.Separation DriverExtent.Examples
open LinkReference.Equivalence.DriverProductionObserve

def plan : Plan := ⟨rooms,image 136,fun _ _ => .inputs,144,216⟩
def tail : Tail := ⟨zeros 0,zeros 0,⟨#[0,46,97,0]⟩,zeros 64⟩
def field : ByteArray := ⟨#[1,0,0,0]⟩
def textJob (off : Nat) : Share := ⟨120,zeros 8,[(off,field)]⟩
def debugJob : Share := ⟨136,⟨#[7,8,9]⟩,[]⟩
def inputs := [textJob 4,debugJob].flatMap Share.trace
def tables := stores (tail.pieces plan.base)
def headers := stores [(0,zeros 64),(64,zeros 56)]

def writer : Calls types.types := {calls (some 216) with
  contents := fun _ _ _ _ _ => some ⟨inputs,[]⟩
  tables := fun _ _ _ _ _ => some tables
  headers := fun _ _ _ _ _ => some headers}

def jobs : Writers writer () [] () () () :=
  ⟨216,⟨inputs,[]⟩,[],[],tables,headers,rfl,rfl,rfl,rfl,rfl,rfl⟩

def evidence : Evidence jobs := by
  refine ⟨plan,3,tail,[textJob 4,debugJob],[],zeros 64,zeros 56,valid,by decide,
    by decide,?_,?_,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · intro q m
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact .inl ⟨text,⟨0x400078,120,8⟩,List.mem_cons_self,rfl,rfl,by decide,by decide⟩
    · exact .inr ⟨rfl,by decide,by decide⟩
  · intro j m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact Share.pc32 (base := 8) (off := 12) (field := field) rfl rfl (by decide) (by decide)
    · exact ⟨debugJob.source,rfl⟩
  · intro q m; contradiction

theorem positive : DriverFreshZeros.Bounded 216 [inputs,[],[],[],tables,headers] :=
  bounded evidence rfl rfl

/-- Crossing into the next room still fits the file, but fails the
local write contract required for the share. -/
theorem crossed : ¬ ∃ out, CoreLink.Patch.puts (textJob 5).source (textJob 5).edits = .ok out := by
  rintro ⟨out,ok⟩
  have bad := Share.interval (j := textJob 5) ok (x := (128,0)) (by decide)
  exact (by decide : ¬ (128 < (textJob 5).start + (textJob 5).source.size)) bad.2

theorem short : ¬ DriverFreshZeros.Bounded 215 [inputs,[],[],[],tables,headers] := by
  intro h
  have last : (215,0) ∈ tables :=
    List.mem_flatMap.mpr ⟨(152,tail.sections),.tail _ (.tail _ (.tail _ List.mem_cons_self)),
      by decide⟩
  exact Nat.lt_irrefl 215 (h tables (by simp) _ last)

#print axioms positive
#print axioms crossed
#print axioms short
end DriverStoreBounds.Controls
