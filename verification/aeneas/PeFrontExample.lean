import PeHeadersExample

/-! **`headers_stage` for the program of `PeLinkShown`.** The command asks for a console program for x64 that isn't moved and starts at `f`, which one object defines. -/
open Aeneas Aeneas.Std Result bald_pe_write_headers PeHeaderStage
open PeLink PeLink.Meaning PeLink.Link
namespace PeFrontExample

def text : PeLink.Section := { (default : PeLink.Section) with «name» := ".text", flags := 0x60000020, align := some 16, size := 11 }
def object : ObjectFile := { (default : ObjectFile) with path := "f.obj", machine := some .x64, sections := #[text], symbols := #[⟨"f",.inside 0,0,3,true,none⟩] }
def names : CoreLink.Table Claim := { files := #["own","f.obj"], globals := #[{ «name» := "f", chosen := some { file := 1, symbol := 0, claim := .regular } }], index := ({} : Std.HashMap String Nat).insert "f" 0 }
def link : Meaning.Link :=
  ⟨{ job := { Style.microsoft.job with machine := some .x64, base := 0x140000000, subsystem := some 3, fixed := true, protections := 0x8100 } },some "f",
    { table := names, files := #[.object { (default : ObjectFile) with path := "own" },.object object] }⟩
def image : Image := { place := ({} : Std.HashMap Thing Nat).insert (.part 1 0) 4096 }

private theorem found : names.find? "f" = some { «name» := "f", chosen := some { file := 1, symbol := 0, claim := .regular } } := by
  simp [CoreLink.Table.find?,names]

private theorem named : link.named "f" = .ok (.place (.part 1 0) 0) := by
  have direct : link.resolved.definition 1 0 = some (1,0) := by
    unfold Resolved.definition
    rw [show 2*link.resolved.table.globals.size+2 = 3+1 from rfl]
    unfold Resolved.follow
    simp [link,object,found]
  unfold Link.named Resolved.named
  rw [show link.resolved.table.find? "f" = _ from found]
  simp only [Option.bind_some]
  rw [direct]
  show link.meaning 1 0 = _
  rfl

theorem means : Means link image PeHeadersExample.inputs where
  program := fun _ h => by cases h
  machine := rfl
  library := rfl
  base := .inl rfl
  subsystem := .inl rfl
  protections := by decide
  fixed := rfl
  stack := .inl rfl
  heap := rfl
  version := ⟨.inl rfl,.inl rfl⟩
  large := rfl
  others := by simp [PeHeadersExample.inputs,PeHeaderStage.plan,PeHeaderStage.image]
  entryless := fun h => by cases h
  entry := fun title h => by
    cases h
    exact ⟨by decide,_,_,named,by simp [Image.reach,Image.at,image,PeHeadersExample.inputs]⟩
  guarded := fun ⟨os,m,w,_⟩ => by
    simp [PeHeadersExample.inputs] at m
    rcases m with rfl | rfl | rfl <;> exact absurd w (by decide)

#guard match (write_headers_inner PeHeadersExample.blank PeHeadersExample.inputs).match with
  | .ok (.Ok (),file) => file.val == PeHeadersExample.written.val
  | _ => false

/-- The headers of that file say what the command asks for. -/
theorem fronted (run : write_headers_inner PeHeadersExample.blank PeHeadersExample.inputs = ok (.Ok (),PeHeadersExample.written)) : Fronted link Shown.output image :=
  headers_stage means run PeHeadersExample.finished Shown.formed

#print axioms fronted
end PeFrontExample
