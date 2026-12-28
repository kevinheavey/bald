import DriverHeaderLoads

namespace DriverHeaderLoads.Tests
open LinkReference Relr.Elf Relr.Dynamic.Place SystemLink SystemLink.Meaning

private def selection : Selection :=
  {options := {fixed := true}, link := ⟨{},#[]⟩, atoms := #[]}

private def places : Places := {startup := some (0,0)}

-- The first LOAD ends at the table boundary. The executable LOAD
-- shares its file page, with the same displacement on the next VM page.
private def code : Group := ⟨.after false 1,5,[⟨1,1,6,false,false,false⟩]⟩
private def ro : Load := ⟨0x400000,0,0x400000,4,288,288,[]⟩
private def rx : Load := ⟨0x401120,288,0x401120,5,1,1,[⟨0x401120,288,0x401120⟩]⟩

private def cells : List Cell :=
  elfHeader 0 0x401120 4 0 0 ++
    programCells 64 (.linear ⟨6,64,0x400040,224,224⟩ 4 8) ++
    programCells 120 (.linear ⟨1,0,0x400000,288,288⟩ 4 4096) ++
    programCells 176 (.linear ⟨1,288,0x401120,1,1⟩ 5 4096) ++
    programCells 232 (.linear ⟨0x6474e551,0,0,0,0⟩ 6 16) ++
    [⟨288,1,0xc3⟩]

private def good : ByteArray := ⟨(cells.flatMap fun c => digits c.width c.val).toArray⟩

-- Compare decoded rows in the same kernel reduction as the other file facts.
private local instance : DecidableEq Program
  | ⟨s,f,a,p⟩, ⟨t,g,b,q⟩ =>
    decidable_of_iff (s = t ∧ f = g ∧ a = b ∧ p = q)
      ⟨fun ⟨rfl,rfl,rfl,rfl⟩ => rfl,Program.mk.inj⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

#guard Cell.pack 289 cells == some good

theorem witness : ∃ f, File.open good places.startup = .ok f ∧ f.bytes = good ∧
    (Case.mk selection places f).headers = true ∧
    (Case.mk selection places f).stepped = true ∧ (Case.mk selection places f).pages = true := by
  apply opened selection places (a := 0) (base := 0x400000) (flags := 4)
    (xs := []) (gs := [code]) (l := ro) (ls := [rx]) rfl
  · have facts : number good 0 8 % 2^56 = 0x00010102464c457f ∧ number good 18 2 = 62 ∧
        number good 16 2 = 2 ∧ number good 32 8 = 64 ∧ number good 54 2 = 56 ∧
        number good 40 8 = 0 ∧ good.size = 289 ∧
        LinkReference.loads good = table 0x400000 selection.options.execStack [ro,rx] := by
      decide +kernel
    obtain ⟨magic,machine,fixed,start,stride,sections,size,rows⟩ := facts
    refine ⟨magic,machine,fixed,start,stride,.inl sections,?_,rows,by decide,?_,?_⟩
    · rw [size]; decide
    · rw [size]
      intro x m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl <;> decide
    · simp [ro,rx]
  · decide +kernel
  · simp [DriverLoadPages.Ordinary,code]
  · decide +kernel

private def checks (b : ByteArray) : Option (Bool × Bool × Bool) :=
  (File.open b places.startup).toOption.map fun f =>
    let c := Case.mk selection places f
    (c.headers,c.stepped,c.pages)

-- Change only the low byte of PT_PHDR.p_vaddr. The table still maps,
-- but to offset 63. Both checks on LOADs must keep passing.
theorem shifted : checks (good.set! (64+16) 0x3f) = some (false,true,true) := by
  decide +kernel

-- Double the code LOAD alignment without moving the code.
theorem overAligned : checks (good.set! (176+49) 0x20) = some (true,false,true) := by
  decide +kernel

-- Keep congruence but move code onto the read-only LOAD's virtual page.
theorem sharedPage : checks (good.set! (176+17) 1) = some (true,true,false) := by
  decide +kernel

#print axioms witness
#print axioms shifted
#print axioms overAligned
#print axioms sharedPage
end DriverHeaderLoads.Tests
