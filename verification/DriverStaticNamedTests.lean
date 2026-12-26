import DriverStaticNamed
import DriverOpenStaticWitness

namespace DriverStaticNamed.Tests
open DriverOpenStatic.Witness SystemLink.Meaning SystemLink.Stages
open LinkReference LinkRoutes Relr.Elf

private def places : Places := { startup := some (0x4000b8,0x4000b8) }
private def patch : Stores := [(176,0x90)]

/-- Change the first code byte immediately after the last program header.
The same patched bytes witness both opening and the named obligation. -/
theorem witness (p : Selection) :
    ∃ b f, Cell.pack 256 cells = some b ∧ b ≠ write b patch ∧
      File.open (write b patch) places.startup = .ok f ∧ f.bytes = write b patch ∧
      f.view.entries = [] ∧ ∀ s : Spots, s.Named ⟨p,places,f⟩ := by
  obtain ⟨b,ok,h⟩ := packed
  obtain ⟨size,at_⟩ := Cell.pack_correct ok
  have field (i n v : Nat) (mem : (⟨i,n,v⟩ : Cell) ∈ cells) : number b i n = v := at_ _ mem
  have outside : ∀ x ∈ patch, ¬protectedByte b x.1 := by
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    unfold protectedByte
    rw [field 32 8 64 (by decide),field 56 2 2 (by decide),field 60 2 1 (by decide)]
    simp
  obtain ⟨f,opened,eq,empty,_⟩ := written (p := p) (w := places) h patch outside
    (a := 0x4000b8) rfl
  have len := (DriverOpenStatic.write_size b patch).trans size
  refine ⟨b,f,ok,?_,opened,eq,empty,?_⟩
  · have before := field 176 1 0xc3 (by decide)
    intro unchanged
    rw [unchanged] at before
    simp only [number,Relr.Store.read,bytes,len] at before
    simp [patch,write,store,ByteArray.get,Relr.value] at before
  · intro s
    apply named (zone := fun _ _ i => i = 176)
      (before := fun _ _ w _ => w.startup = places.startup)
      (rest := fun _ _ bytes => bytes.size = 256)
      (apply := fun _ _ _ _ old => some (write old patch))
      (fun _ _ _ _ start => ⟨0x4000b8,start⟩) p (fun _ => true) places s b (write b patch) f rfl rfl
    · rw [eq]
      exact ⟨rfl,fun _ _ => rfl⟩
    · exact eq.symm ▸ len
    · rw [eq]
      exact opened

private def image := (Cell.pack 256 cells).getD .empty

private def rows (b : ByteArray) (stop : Nat) : Option (List Nat) :=
  match File.open b (some (0x400030,stop)) with
  | .ok f => some (f.view.entries.map (·.row))
  | .error _ => none

#guard rows (write image patch) 0x400030 == some []
-- No PT_DYNAMIC alone is insufficient. Interpreting 24 mapped bytes as
-- a startup relocation reads the section count as the symbol index.
#guard rows image 0x400048 == some [1]
#guard rows (write image [(120,2)]) 0x400030 == none
#guard rows (write image [(60,0),(224,2)]) 0x400030 == none

#print axioms witness
end DriverStaticNamed.Tests
