import SystemLinkMeaning

/-! Stream 126. With RELRO disabled, even an empty GNU_RELRO header is
observable. Startup writes still need permission for the entire word. -/
namespace SystemLink.Meaning.DriverStaticProtection
open Case

variable {c : Case}

theorem guarded_iff (off : c.options.relro = false) :
    c.guarded = true ↔ ∀ s ∈ c.view.segments, s.kind ≠ 0x6474e552 := by
  simp [guarded, off, sealed, List.find?_eq_none]

/-- The startup table consists of ELF64 Rela records, with both linker
symbols identifying it whenever it is nonempty. -/
structure Table (c : Case) (first stop : Nat) : Prop where
  startup : c.places.startup = some (first,stop)
  size : stop = first + 24 * c.view.entries.length
  startName : first ≠ stop → c.places.edge["__rela_iplt_start"]? = some first
  endName : first ≠ stop → c.places.edge["__rela_iplt_end"]? = some stop

/-- At a fixed address, startup cannot fall back on a loader for any row. -/
theorem applied_iff {first stop : Nat} (table : Table c first stop)
    (exec : c.options.kind = .exec) (fixed : c.view.kind = 2) (bare : c.view.interp = none) :
    c.applied = true ↔ ∀ e ∈ c.view.entries, c.view.machine.request e.code = some .indirect := by
  have names : first = stop ∨ c.places.edge["__rela_iplt_start"]? = some first ∧
      c.places.edge["__rela_iplt_end"]? = some stop := by
    by_cases h : first = stop
    · exact .inl h
    · exact .inr ⟨table.startName h, table.endName h⟩
  have size : stop - first = 24 * c.view.entries.length := by rw [table.size, Nat.add_sub_cancel_left]
  simp [applied, table.startup, loaded, shared, exec, fixed, bare, size, names]
  intro empty
  simp [empty]

/-- Evidence from the permission-bearing program headers, including the
zero-fill tail of a load. The last byte must be in the same load. -/
def Writable (c : Case) (e : Entry) : Prop :=
  ∃ s flags align, (s,flags,align) ∈ c.view.access ∧ s.kind = 1 ∧ flags &&& 2 = 2 ∧
    s.vaddr ≤ e.site ∧ e.site + 8 ≤ s.vaddr + s.memsz

theorem protection {first stop : Nat} (table : Table c first stop)
    (exec : c.options.kind = .exec) (fixed : c.view.kind = 2) (bare : c.view.interp = none)
    (arch : c.view.machine = .x86) (off : c.options.relro = false)
    (absent : ∀ s ∈ c.view.segments, s.kind ≠ 0x6474e552)
    (rows : ∀ e ∈ c.view.entries, e.code = 37 ∧ Writable c e) :
    c.guarded = true ∧ c.applied = true ∧ c.fillable = true := by
  refine ⟨(guarded_iff off).2 absent, (applied_iff table exec fixed bare).2 ?_, ?_⟩
  · intro e mem
    rw [arch, (rows e mem).1]
    rfl
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [List.all_eq_true]
    intro e mem
    obtain ⟨code,s,f,a,access,load,write,lo,hi⟩ := rows e mem
    have width : c.view.written c.bytes e = 8 := by rw [View.written, arch, code]; rfl
    rw [width, View.allows, List.any_eq_true]
    exact ⟨(s,f,a), access, by simp [load, write, lo, hi]⟩

end SystemLink.Meaning.DriverStaticProtection
