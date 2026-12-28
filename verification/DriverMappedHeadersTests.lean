import DriverMappedHeaders

namespace DriverMappedHeaders.Tests
open LinkReference Relr.Elf SystemLink.Meaning

/- The read-only LOAD ends exactly after the four rows. Code lives
in a different LOAD. Shortening p_filesz leaves p_memsz unchanged. -/
private def image (tag addr size : Nat) : ByteArray :=
  let cells := elfHeader 0 0x401120 4 0 0 ++
    programCells 64 (.linear ⟨tag,64,addr,224,224⟩ 4 8) ++
    programCells 120 (.linear ⟨1,0,0x400000,size,288⟩ 4 4096) ++
    programCells 176 (.linear ⟨1,288,0x401120,1,1⟩ 5 4096) ++
    programCells 232 (.linear ⟨0x6474e551,0,0,0,0⟩ 6 16) ++
    [⟨288,1,0xc3⟩]
  ⟨(cells.flatMap fun c => digits c.width c.val).toArray⟩

private def sample (f : File) : Case :=
  ⟨{options := {fixed := true}, link := ⟨{},#[]⟩, atoms := #[]},{startup := some (0,0)},f⟩

private def good := image 6 0x400040 288
private def first : Relr.Dynamic.Place.Load := ⟨0x400000,0,0x400000,4,288,288,[]⟩

private def features : Relr.Dynamic.Headers.Features := {lld := true, stack := true}
private def code : Relr.Dynamic.Place.Group :=
  ⟨.after false 1,5,[⟨1,1,6,false,false,false⟩]⟩
private def second : Relr.Dynamic.Place.Load :=
  ⟨0x401120,288,0x401120,5,1,1,[⟨0x401120,288,0x401120⟩]⟩

-- Compare decoded rows in the same kernel reduction as the other file facts.
private local instance : DecidableEq Program
  | ⟨s,f,a,p⟩, ⟨t,g,b,q⟩ =>
    decidable_of_iff (s = t ∧ f = g ∧ a = b ∧ p = q)
      ⟨fun ⟨rfl,rfl,rfl,rfl⟩ => rfl,Program.mk.inj⟩

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem witness : ∃ f, File.open good (some (0,0)) = .ok f ∧
    (sample f).headers = true ∧ (sample f).near 0x400040 224 = some 64 := by
  have facts : number good 32 8 = 64 ∧ loads good = [.linear ⟨6,64,0x400040,224,224⟩ 4 8,
      .linear ⟨1,0,0x400000,288,288⟩ 4 4096, .linear ⟨1,288,0x401120,1,1⟩ 5 4096,
      .linear ⟨0x6474e551,0,0,0,0⟩ 6 16] := by decide +kernel
  obtain ⟨start,read⟩ := facts
  have h : DriverOpenStatic.Headers good := by
    refine ⟨⟨?_,?_,?_,.inl ?_,?_,?_,?_⟩,?_⟩
    all_goals try rw [read]
    all_goals decide +kernel
  have p : Placement good first 0x400000 4 := by
    refine Placement.ofLayout (page := 4096) (features := features) (gs := [code])
      (flags := 4) (xs := []) (ls := [second]) (by decide +kernel) (fun _ => rfl) ?_ ?_ start
    · rw [read]; rfl
    · unfold segments
      rw [read]
      exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨f,ok,_,_,segs,_⟩ := h.opened 0
  refine ⟨f,ok,headers h p (by rfl) (c := sample f) (a := 0) ok ?_ ?_,
    p.near h (c := sample f) segs⟩
  · rw [read]
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),rfl⟩
  · rw [read]
    intro r mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · refine .inr (.inr ⟨firstLoad first,p.written,rfl,by decide,by decide,rfl⟩)
    · exact .inl ⟨rfl,.inl rfl⟩
    · exact .inl ⟨rfl,.inr (.inl rfl)⟩
    · exact .inr (.inl ⟨rfl,rfl⟩)

private def result (b : ByteArray) : Option Bool :=
  (File.open b (some (0,0))).toOption.map fun f => (sample f).headers

-- PT_NULL isolates the extent check from the PT_PHDR row check.
theorem noPhdr : result (image 0 0x400040 288) = some true := by decide +kernel
theorem short : result (image 0 0x400040 287) = some false := by decide +kernel
-- Moving back one byte still maps the entire range, at the wrong offset.
theorem shifted : result (image 6 0x40003f 288) = some false := by decide +kernel

#print axioms witness
#print axioms noPhdr
#print axioms short
#print axioms shifted
end DriverMappedHeaders.Tests
