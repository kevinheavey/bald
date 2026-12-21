import LinkReferenceDynamicBinding

/-! Connect the requested protection policy to the physical headers,
the emitted PLT slots and the group's post-relocation memory. -/
namespace LinkReference.Dynamic.Protection
open Relr.Dynamic Relr.Mapping Relr.Store

variable {j : Job} {b : ByteArray} {m : Map} {h : Segment}

/-- The actual program header table contains the checked page range.
This statement also applies to libc and TLS profiles. -/
theorem physical (ok : Matches j m b) (enabled : j.output.relro) :
    ∃ h ∈ Dir.headers b, Valid j m b h := by
  simpa [Matches,enabled] using ok

private theorem aligned (v : Valid j m b h) :
    Lazy.protectedPages 0 h = (h.vaddr,h.memsz) := by
  obtain ⟨_,_,start,size,_⟩ := v
  unfold page at start size
  unfold Lazy.protectedPages
  dsimp only
  congr 1 <;> omega

/-- Each planned jump has an actual dynamic request. Its entire
eight-byte word is protected in eager mode and beyond the protected
pages in lazy mode. -/
theorem slot {i sym : Nat} {o : Dso} {extra : List (Option Request)}
    (v : Valid j m b h) (pub : PublishesAt j o m extra) (row : j.jumps[i]? = some sym) :
    let p := PltX86.slot (bases m) i
    (∃ s, o.symbols[sym]? = some s ∧ Request.mk p (.jump s) ∈ o.rs) ∧
      if j.now then contains h p 8 else h.vaddr+h.memsz ≤ p := by
  obtain ⟨s,entry,req⟩ := publishedRequest pub row
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,words⟩ := v
  exact ⟨⟨s,entry,List.mem_of_getElem? req⟩,
    words i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp row).1)⟩

/-- Every byte in the emitted range is stable after startup, for
arbitrary histories of cold, hot and eager PLT dispatch. -/
theorem stable (c : Certificate j b) (enabled : j.output.relro) :
    ∃ h ∈ Dir.headers b, Valid j (plan j).spots b h ∧ ∀ calls,
      read (c.group.after c.obj calls).mem h.vaddr h.memsz =
      read (c.group.after c.obj []).mem h.vaddr h.memsz := by
  obtain ⟨h,mem,v⟩ := physical c.protection enabled
  refine ⟨h,mem,v,?_⟩
  intro calls
  have src : c.obj.src.bytes = b := congrArg Source.bytes c.group.rootRead
  have bias : c.obj.src.bias = 0 := congrArg Source.bias c.group.rootRead
  have present : h ∈ c.obj.dir.ss := by rw [(header_sound c.obj.directoryRead).headers,src]; exact mem
  have fixed := Lazy.relro_stable c.group c.obj (inScope c) present v.1 calls
  rw [bias,aligned v] at fixed
  exact fixed

end LinkReference.Dynamic.Protection
