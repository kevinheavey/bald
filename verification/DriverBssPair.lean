import DriverBssBoundary

/-! Relate the file offset at the end of stored output to both virtual
limits of the decoded RW LOAD. The section directory may follow fileEnd. -/
namespace DriverBssPair
open SystemLink SystemLink.Meaning DriverBssBoundary DriverBssEdges DriverBssMemory
open DriverMemoryImage

variable {x : Image} {d : Contribution} {s z : OutputSection} {b : ByteArray}
  {f : File} {r : Short.Header}

/-- The stored section starts at its translated offset. Allow the header
to include some of the following directory, but require a nonempty tail. -/
structure Pair (x : Image) (s z : OutputSection) (b : ByteArray) (r : Short.Header) : Prop where
  load : r ∈ Short.loads b
  flags : r.flags = 6
  begins : r.offset ≤ s.offset
  translated : s.addr + r.offset = r.address + s.offset
  fileEnd : x.layout.fileEnd = s.offset + s.size
  covered : x.layout.fileEnd ≤ r.offset + r.stored
  tail : r.stored < r.size
  extent : r.offset + r.size = x.layout.fileEnd + z.size

theorem limits (h : Shape x d s z) (p : Pair x s z b r) :
    limit x.layout (!·.zero) + r.offset = r.address + x.layout.fileEnd ∧
    limit x.layout (·.solid) = r.address + r.size := by
  rw [h.endpoints.1,h.endpoints.2]
  have := h.adjacent
  have := h.size
  have := p.translated
  have := p.fileEnd
  have := p.extent
  omega

/-- An exact file limit suffices for the symbols, section checks and
post-startup bytes. The two addresses are calculated from the LOAD. -/
theorem exactPair (h : Shape x d s z) (p : Pair x s z b r)
    (opened : File.open b x.startup = .ok f) (loads : Short.Loads false b)
    (allowed : Permitted b x.plan.options.relro z.addr z.size)
    (tight : r.offset + r.stored = x.layout.fileEnd) :
    let c := placed x b f
    c.edges = true ∧
    c.places.edge["__bss_start"]? = some (r.address+r.stored) ∧
    c.places.edge["_end"]? = some (r.address+r.size) ∧
    Tail b r z.addr d.size ∧ Memory b c (r.address+r.stored) (r.address+r.size) := by
  obtain ⟨a,e⟩ := limits h p
  rw [h.endpoints.1] at a
  rw [h.endpoints.2] at e
  have eq : z.addr = r.address+r.stored := by omega
  obtain ⟨_,_,edges,start,stop,mem⟩ := DriverBssBoundary.boundary h opened loads p.load p.flags
    (by omega) (by rw [h.size]; omega) allowed
  have first := (h.symbols b f "__bss_start" (.inl (.inr (.inr rfl)))).2
  have last := (h.symbols b f "_end" (.inr (.inl rfl))).2
  simp at first last
  rw [first,last,e,eq] at mem
  exact ⟨edges,by rwa [eq] at start,by rwa [e] at stop,
    ⟨p.load,by rw [p.flags]; rfl,by omega,by omega⟩,mem⟩

/-- Even one extra stored byte breaks sections while the edge checks
still pass. No hypothesis about the value of that byte is needed. -/
theorem sharp (h : Shape x d s z) (p : Pair x s z b r)
    (opened : File.open b x.startup = .ok f) :
    (placed x b f).edges = true ∧
    ((placed x b f).sections = true ↔ r.offset + r.stored = x.layout.fileEnd) := by
  obtain ⟨a,e⟩ := limits h p
  rw [h.endpoints.1] at a
  rw [h.endpoints.2] at e
  rw [h.startup] at opened
  obtain ⟨present,data,k,_⟩ := (h.placement b f).facts
  refine ⟨h.edges b f,?_,?_⟩
  · intro ok
    apply Classical.byContradiction
    intro bad
    have := p.covered
    have := p.tail
    have := p.begins
    have := p.fileEnd
    have fail := overlap (c := placed x b f) opened k
      (by rw [data]; simp [Case.mergeable,h.flags]) p.load (by omega) (by omega)
      (by rw [data]; omega) (by rw [data]; omega)
    simp [ok] at fail
  · intro eq
    apply sections (c := placed x b f) opened k (h := r)
    · rw [data]
      exact ⟨p.load,by rw [p.flags]; rfl,by omega,by omega⟩
    · intro t mem ne
      exact (ne (by simpa [present] using mem)).elim

#print axioms limits
#print axioms exactPair
#print axioms sharp
end DriverBssPair
