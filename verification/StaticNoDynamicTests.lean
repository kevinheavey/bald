import StaticNoDynamicTables
import StaticNoDynamicRooms

/-! A loadable ELF64 header, a second program header and an exit syscall.
Changing PT_NULL to PT_DYNAMIC points at a single DT_NULL record. -/
namespace SystemLink.Meaning.StaticNoDynamic.Tests
open Relr.Elf LinkReference.Equivalence

def image (second : Nat) : ByteArray :=
  let base := 0x400000
  let header := ({} : Format).ident ++ digits 9 0 ++ digits 2 2 ++ digits 2 62 ++ digits 4 1 ++
    digits 8 (base+192) ++ digits 8 64 ++ digits 12 0 ++ digits 2 64 ++ digits 2 56 ++ digits 2 2 ++
    digits 2 64 ++ digits 4 0
  let segment := fun kind flags off size align =>
    digits 4 kind ++ digits 4 flags ++ digits 8 off ++ digits 8 (base+off) ++ digits 8 (base+off) ++
    digits 8 size ++ digits 8 size ++ digits 8 align
  ⟨(header ++ segment 1 5 0 201 4096 ++ segment second 4 176 16 8 ++ digits 16 0 ++
    [0x31,0xff,0xb8,60,0,0,0,0x0f,0x05]).toArray⟩

def program (n : Nat) : Selection :=
  { options := {}, link := ⟨{},#[]⟩
    atoms := #[⟨0,{ (default : Contribution) with name := ".init_array.100", size := n }⟩] }

def places (stop : Nat) : Places :=
  { startup := some (0,0)
    edge := (∅ : Std.HashMap String Nat).insert "__init_array_start" 0x400100 |>.insert "__init_array_end" stop }

def accepts (b : ByteArray) (range : Option (Nat × Nat)) : Bool :=
  match File.open b range with
  | .ok f => f.view.kind == 2 && f.view.interp.isNone
  | .error _ => false

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

private theorem controls : accepts (image 0) none = false ∧
    accepts (image 2) (some (0,0)) = false ∧ accepts (image 2) none = true ∧
    accepts (image 0) (some (0,0)) = true := by decide +kernel

example : accepts (image 0) none = false := controls.1
example : accepts (image 2) (some (0,0)) = false := controls.2.1
example : accepts (image 2) none = true := controls.2.2.1

open Stages

/-- A fitting room of another type cannot be relabelled SHT_DYNAMIC. -/
example : ([(1,⟨0,0,0⟩)] : List (Nat × Stages.Room)).lookup dynamicSection = none :=
  noRoom (rooms := [(1,⟨0,0,0⟩)]) (a := ⟨default,[(1,0)]⟩) (segments := []) (size := 0) rfl (by decide +kernel)

example : Fits [(1,0)] [(dynamicSection,⟨0,0,0⟩)] [] 0 = false := by decide +kernel

theorem witness : ∃ f, File.open (image 0) (some (0,0)) = .ok f ∧
    Delivers Stage.tables ⟨program 0,places 0x400100,f⟩ ∧
    Case.startsAndStops ⟨program 0,places 0x400108,f⟩ = false ∧
    Case.startsAndStops ⟨program 8,places 0x400100,f⟩ = false ∧
    Case.versioned ⟨program 0,{places 0x400100 with count := 1},f⟩ = false := by
  have ok : accepts (image 0) (some (0,0)) = true := controls.2.2.2
  unfold accepts at ok
  split at ok
  case h_2 => cases ok
  rename_i f opened
  simp only [Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
  obtain ⟨_,tags,versions,_⟩ := startup opened
  refine ⟨f,opened,ordinary (b := image 0) (a := 0) ?_ opened rfl,?_,?_,?_⟩
  · refine ⟨rfl,rfl,ok.1,ok.2,rfl,⟨?_,?_⟩⟩
    · intro t _ i hi _
      have : i < 1 := hi
      have : i = 0 := by omega
      subst i
      rfl
    · intro t mem a b left right
      simp only [Case.arrays,List.mem_cons,List.not_mem_nil,or_false] at mem
      have same : (places 0x400100).edge[s!"__{t.1}_start"]? =
          (places 0x400100).edge[s!"__{t.1}_end"]? := by
        rcases mem with rfl | rfl | rfl <;>
          simp only [places,Std.HashMap.getElem?_insert,Std.HashMap.getElem?_empty] <;> decide +kernel
      exact Option.some.inj (left.symm.trans (same.trans right))
  · rw [Case.startsAndStops,List.all_eq_false]
    refine ⟨("init_array",25,27),by decide,?_⟩
    simp [Case.parts,program,places,Case.view,tags,Case.fills,Std.HashMap.getElem?_insert,List.range_succ]
    intro _
    decide +kernel
  · rw [Case.startsAndStops,List.all_eq_false]
    refine ⟨("init_array",25,27),by decide,?_⟩
    have name : outputName ".init_array.100" = "." ++ "init_array" := by decide +kernel
    simp [Case.parts,program,places,List.range_succ,name]
  · simp [Case.versioned,Case.view,tags,versions,View.attributes]

#print axioms witness
end SystemLink.Meaning.StaticNoDynamic.Tests
