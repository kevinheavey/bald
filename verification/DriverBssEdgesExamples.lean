import DriverBssEdges
import DriverBssMemoryExamples

namespace DriverBssEdges.Examples
open SystemLink SystemLink.Meaning

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

-- The last four stored bytes and the eight-byte zero tail of the RW load
-- in DriverBssMemory.Examples. The initialized part starts at offset four.
private def data : Contribution :=
  ⟨1,".data.x",1,3,4,4,0,0,⟨#[0,0,0,0]⟩,#[]⟩
private def zeros : Contribution :=
  ⟨2,".bss.y",8,3,8,8,0,0,.empty,#[]⟩

private def d : OutputSection :=
  {name := ".data", kind := 1, flags := 3, region := .data, addr := 65656,
   size := 8, pieces := #[(0,4)]}
private def z : OutputSection :=
  {name := ".bss", kind := 8, flags := 3, region := .data, addr := 65664,
   size := 8, pieces := #[(1,0)]}

private def x : Image :=
  { (default : Image) with layout := { (default : Layout) with
      base := 65536, sections := #[d,z], atoms := #[65660,65664], defined := {} } }

private def placed (f : File) (edata start stop : Nat) : Case :=
  ⟨{options := {fixed := true}, link := default, atoms := #[⟨0,data⟩,⟨0,zeros⟩]},
   {base := (({} : Std.HashMap Section Nat).insert (0,1) 65660).insert (0,2) 65664
    edge := ((((({} : Std.HashMap String Nat).insert "_edata" edata).insert "edata" 65664).insert
      "__bss_start" start).insert "_end" stop).insert "end" 65672
    startup := some (0,0)},f⟩

private def good (f : File) := placed f 65664 65664 65672

private theorem addresses (f : File) (a b c : Nat) :
    (placed f a b c).present = [(0,65660),(1,65664)] := by
  simp [Case.present,placed,List.range_succ,data,zeros,Std.HashMap.getElem?_insert]

private theorem contributions (f : File) (a b c : Nat) :
    (placed f a b c).data 0 = data ∧ (placed f a b c).data 1 = zeros := by
  simp [Case.data,placed,data,zeros,Contribution.code]

private theorem inputs (f : File) :
    (good f).data 0 = data ∧ (good f).data 1 = zeros :=
  contributions f _ _ _

theorem nonempty (f : File) :
    (good f).present = [(0,65660),(1,65664)] ∧
    stored ((good f).data 0) = true ∧ bss ((good f).data 1) = true ∧
    ((good f).data 0).size = 4 ∧ ((good f).data 1).size = 8 ∧
    Case.whole ((good f).data 0) = true ∧ Case.whole ((good f).data 1) = true := by
  rw [(inputs f).1,(inputs f).2]
  refine ⟨?_,by decide +kernel⟩
  exact addresses f _ _ _

theorem packed (f : File) : Packed (good f) x.layout := by
  constructor
  · intro i a mem _ _
    rw [(nonempty f).1] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨d,by simp [x],4,?_⟩
      rw [(inputs f).1]
      constructor <;> decide +kernel
    · refine ⟨z,by simp [x],0,?_⟩
      rw [(inputs f).2]
      constructor <;> decide +kernel
  · change Run 65536 [d,z]
    exact .cons (by decide) (by simp [d,OutputSection.zero])
      (.cons (by decide) (by simp) .nil)

theorem positive (f : File) : (good f).edges = true := by
  apply image_edges x (packed f)
  intro n a ha
  simp only [good,placed,Std.HashMap.getElem?_insert,beq_iff_eq] at ha
  repeat' split at ha
  all_goals simp at ha
  all_goals subst n; subst a
  all_goals
    refine ⟨by simp [splitName,endName],by simp [x],?_⟩
    rw [Image.boundary,show x.layout.defined = {} from rfl,Std.HashMap.getElem?_empty]
    rfl

/-- Keep all placements fixed and move just one symbol per control. -/
theorem controls (f : File) :
    (placed f 65663 65664 65672).edges = false ∧
    (placed f 65664 65665 65672).edges = false ∧
    (placed f 65664 65664 65671).edges = false := by
  refine ⟨?_,?_,?_⟩
  all_goals apply Bool.eq_false_iff.mpr; intro ok
  · have edge : (placed f 65663 65664 65672).places.edge["_edata"]? = some 65663 := by
      simp only [placed,Std.HashMap.getElem?_insert]
      decide +kernel
    unfold Case.edges at ok
    have bad := List.all_eq_true.mp ok ("_edata",65663) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr edge)
    have row := List.all_eq_true.mp bad (0,65660)
      (by simp [addresses])
    simp only [(contributions f 65663 65664 65672).1] at row
    revert row
    decide +kernel
  · have edge : (placed f 65664 65665 65672).places.edge["__bss_start"]? = some 65665 := by
      simp only [placed,Std.HashMap.getElem?_insert]
      decide +kernel
    unfold Case.edges at ok
    have bad := List.all_eq_true.mp ok ("__bss_start",65665) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr edge)
    have row := List.all_eq_true.mp bad (1,65664)
      (by simp [addresses])
    simp only [(contributions f 65664 65665 65672).2] at row
    revert row
    decide +kernel
  · have edge : (placed f 65664 65664 65671).places.edge["_end"]? = some 65671 := by
      simp only [placed,Std.HashMap.getElem?_insert]
      decide +kernel
    unfold Case.edges at ok
    have bad := List.all_eq_true.mp ok ("_end",65671) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr edge)
    have row := List.all_eq_true.mp bad (1,65664)
      (by simp [addresses])
    simp only [(contributions f 65664 65664 65671).2] at row
    revert row
    decide +kernel

theorem witness : ∃ b f, File.open b (some (0,0)) = .ok f ∧
    (good f).options.static = true ∧ (good f).edges = true ∧
    (placed f 65664 65665 65672).edges = false ∧
    ∀ i < 8, (Short.Image.fixed b (Short.choicesOf f.view)).memory (65664+i) = some (.byte 0) := by
  obtain ⟨f,opened,_,tail⟩ := DriverBssMemory.Examples.boundary
  exact ⟨_,f,opened,rfl,positive f,(controls f).2.1,tail⟩

#print axioms nonempty
#print axioms packed
#print axioms positive
#print axioms controls
#print axioms witness
end DriverBssEdges.Examples
