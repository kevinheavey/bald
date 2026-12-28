import DriverMissingStrongExamples

/-! A report for the actual selected pair, with diagnostic IDs in a
different order from reference keys. -/
namespace DriverMissingStrong.Pair
open SystemLink SystemLink.Meaning SystemLink.Stages
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 100000000
attribute [local cbv_eval] Std.HashSet.ofArray_eq_ofList Std.HashSet.contains_ofList
attribute [local cbv_opaque] LinkReference.System.named
reach prefixChars splitVersionChars from DriverMissingStrongSelection in DriverMissingStrong.Pair
attribute [local cbv_eval] prefixChars splitVersionChars

def report : Chosen where
  files := [("m.o",0),("b.o",0)]
  kept := .ofList [(("m.o",0),1),(("m.o",0),3),(("b.o",0),1),(("b.o",0),2)]
  homes := .ofList [("_start",.inside ("m.o",0) 1 0),("f",.inside ("b.o",0) 1 0),("v",.missing)]
  exports := .ofList [("_start",none),("f",none)]
  visibility := .ofList [("_start",0),("f",0)]

def dataRef : Reloc := ⟨0,1,1,0,none,none⟩
theorem uses : report.uses program = [(0,call),(0,load),(0,dataRef)] := by cbv

theorem fits : report.Fits program := by
  apply List.all_eq_true.mp
  have exports : (exported program.options program.link).map (Chosen.exportOf program) =
      [("_start",none),("f",none)] := by cbv
  have same : report.misexported program = [] := by
    unfold Chosen.misexported
    rw [exports]
    change report.exports.toList.filter (fun x => !report.exports.contains x) ++
      report.exports.toList.filter (fun x => !report.exports.contains x && !Chosen.incidental program x) = []
    apply List.append_eq_nil_iff.mpr
    constructor <;> apply List.filter_eq_nil_iff.mpr <;> intro x hx <;>
      simp [Std.HashSet.contains_iff_mem.mpr (Std.HashSet.mem_toList.mp hx)]
  unfold Chosen.conditions
  rw [same]
  simp only [Chosen.moved,Chosen.used,Chosen.lost,uses]
  cbv

def table : Table where
  globals := #[⟨"v",0,true,3,0⟩,⟨"f",1,false,3,0⟩,⟨"_start",1,false,0,0⟩]
  undefined := [0]
  tail := 3
  lookup f s := if f = 0 then [none,some 2,some 1,none,some 0][s]?.join else none
  fail := true
  reportObjects := true
  ignored := []

theorem tracks : Tracks program report table := by
  constructor
  · intro i g row lt rank
    change i < 3 at lt
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact List.mem_cons_self
    · have h : g = ⟨"f",1,false,3,0⟩ := Option.some.inj row.symm
      rw [h] at rank; cases rank
    · have h : g = ⟨"_start",1,false,0,0⟩ := Option.some.inj row.symm
      rw [h] at rank; cases rank
  · intro f r used k _
    unfold k
    rw [uses] at used
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at used
    rcases used with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨1,table.globals[1],rfl,rfl,by decide_cbv⟩
    · exact ⟨0,table.globals[0],rfl,rfl,by decide_cbv⟩
    · exact ⟨2,table.globals[2],rfl,rfl,by decide_cbv⟩
  · exact fun _ => ⟨rfl,rfl,rfl⟩

theorem found : ∃ i, table.lookup code.file load.symbol = some i ∧ i ∈ table.errors (report.uses program) :=
  diagnostic (evidence rooted fits lacks) tracks (fun _ h => h)

theorem controls :
    table.errors (report.uses program) = [0] ∧
    {table with undefined := [], tail := 0}.errors (report.uses program) = [0] ∧
    {table with ignored := ["v"]}.errors (report.uses program) = [] ∧
    {table with fail := false}.errors (report.uses program) = [] ∧
    {table with globals := table.globals.modify 0 (fun g => {g with strong := 0})}.errors (report.uses program) = [] ∧
    table.errors [(0,call),(0,dataRef)] = [] := by
  rw [uses]; decide +kernel

#print axioms found
#print axioms controls
end DriverMissingStrong.Pair
