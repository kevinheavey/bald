import DriverOpenStaticRead

/-! A fixed-address ELF64 image with a code load, a BSS tail in a
second load and a section table ending exactly at EOF. -/
namespace DriverOpenStatic.Witness
open LinkReference Relr.Elf SystemLink.Meaning

def cells : List Cell :=
  elfHeader 3 0x4000b0 2 192 1 ++
  programCells 64 (.linear ⟨1,0,0x400000,177,177⟩ 5 4096) ++
  programCells 120 (.linear ⟨1,184,0x4010b8,8,16⟩ 6 4096) ++
  [⟨176,1,0xc3⟩]

theorem packed : ∃ b, Cell.pack 256 cells = some b ∧ Headers b := by
  obtain ⟨b,ok⟩ := (Cell.pack_iff 256 cells).mpr ((Cell.ready_iff ..).mp (by decide))
  obtain ⟨size,at_⟩ := Cell.pack_correct ok
  have field (p n v : Nat) (mem : (⟨p,n,v⟩ : Cell) ∈ cells) : number b p n = v := at_ _ mem
  have rows : loads b = [.linear ⟨1,0,0x400000,177,177⟩ 5 4096,
      .linear ⟨1,184,0x4010b8,8,16⟩ 6 4096] := by
    unfold loads
    rw [field 56 2 2 (by decide),show List.range 2 = [0,1] by decide]
    simp only [List.map_cons,List.map_nil,readProgram,header,field 32 8 64 (by decide),
      field 54 2 56 (by decide),Nat.reduceMul,Nat.reduceAdd]
    simp only [Program.linear,List.cons.injEq,Program.mk.injEq,Relr.Mapping.Segment.mk.injEq,and_true]
    repeat' first | apply And.intro | exact field _ _ _ (by decide) | rfl
  refine ⟨b,ok,⟨⟨?_,field 18 2 62 (by decide),?_,?_,?_,?_,?_⟩,?_⟩⟩
  · rw [field 0 8 (elfIdent 3) (by decide),elfIdent_magic]
  · unfold Stripped.bounded
    simp only [size,field 32 8 64 (by decide),field 54 2 56 (by decide),field 56 2 2 (by decide)]
    decide
  · unfold SectionsFit
    rw [field 40 8 192 (by decide),field 60 2 1 (by decide),size]
    exact .inr (by simp)
  · rw [rows]
    decide
  · rw [rows,size]
    decide
  · rw [rows]
    decide
  · rw [size]
    decide

theorem opens : ∃ b f, Cell.pack 256 cells = some b ∧ File.open b (some (0x4000b8,0x4000b8)) = .ok f := by
  obtain ⟨b,ok,h⟩ := packed
  obtain ⟨f,opened,_⟩ := h.opened 0x4000b8
  exact ⟨b,f,ok,opened⟩

private def image := (Cell.pack 256 cells).getD .empty

private def result (b : ByteArray) (startup : Option (Nat × Nat) := some (0,0)) : String :=
  match File.open b startup with
  | .ok _ => "ok"
  | .error e => e

#guard result image == "ok"
#guard result (image.set! 40 0) == "ok"
#guard result ((image.set! 60 0).set! 224 1) == "ok"
#guard result ((image.set! 60 0).set! 224 2) == "truncated section headers"
#guard result (image.set! 0 0) == "invalid ELF header"
#guard result (image.set! 54 32) == "invalid ELF header"
#guard result image none == "expected one dynamic segment or none"
#guard result image (some (1,0)) == "invalid startup relocations"
#guard result image (some (0,24)) == "unmapped startup relocations"
#guard result (image.set! 18 3) == "invalid ELF header"
#guard result (image.set! 56 4) == "truncated program headers"
#guard result (image.set! 120 2) == "expected one dynamic segment or none"
#guard result (image.set! 128 0) == "overlapping load segments"
#guard result (image.set! 60 2) == "truncated section headers"

#print axioms opens
end DriverOpenStatic.Witness
