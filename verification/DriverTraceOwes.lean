import DriverFramesPair
import DriverLoadAlign
import ShortImageProofs

/-! SFrame for the static GNU path. Keep the input test on selected object
bytes and the output test on ELF program headers, independent of the
reader's success at parsing a trace table. -/
namespace LinkReference.Equivalence.DriverTraceOwes
open SystemLink SystemLink.Meaning DriverGnuDomain

def noHeader (b : ByteArray) : Bool :=
  (DriverLoadAlign.rows b).all fun h => h.1.kind != 0x6474e554

/-- The check excludes malformed headers too. Startup relocations need
not be empty for this correspondence. -/
theorem bare_iff {b : ByteArray} {f : File} {lo hi : Nat}
    (read : File.open b (some (lo,hi)) = .ok f) :
    TraceCoverage.bare f.view = noHeader b := by
  have access := (DriverLoadAlign.opened read).1
  unfold File.open at read
  split at read
  · rename_i v ok
    cases read
    have seen := (Short.view_reads ok).1
    change v.access = _ at access
    change TraceCoverage.bare v = _
    rw [TraceCoverage.bare,noHeader,← access,seen.access,seen.segments,List.all_map,List.all_map]
    rfl
  · cases read

theorem inputs {disk argv p} (ask : AsksSystemFor inv disk argv p)
    (regular : DriverFramesPair.RegularInputs p) (extra : List Section)
    (w : Meaning.Places) (f : File) : (⟨p.grown extra,w,f⟩ : Case).Untraced :=
  (TraceCoverage.quiet_iff _).mp (DriverDomainNames.quiet (DriverDomainNames.selected ask regular).1)

/-- Growth changes atoms, but the SFrame search still visits the original
resolved files, including sections consumed before collection. -/
theorem delivers {disk argv p} (ask : AsksSystemFor inv disk argv p)
    (regular : DriverFramesPair.RegularInputs p) (extra : List Section)
    {w : Meaning.Places} {b : ByteArray} {f : File}
    (startup : w.startup.isSome = true) (missing : noHeader b = true)
    (read : File.open b w.startup = .ok f) :
    (⟨p.grown extra,w,f⟩ : Case).traced = some ([],[]) ∧
    (⟨p.grown extra,w,f⟩ : Case).traces = none ∧
    Delivers .traces ⟨p.grown extra,w,f⟩ := by
  obtain ⟨⟨lo,hi⟩,eq⟩ := Option.isSome_iff_exists.mp startup
  rw [eq] at read
  have quiet := inputs ask regular extra w f
  have absent := TraceCoverage.absent (c := ⟨p.grown extra,w,f⟩)
    ((bare_iff read).trans missing)
  exact ⟨Case.traced_of_untraced quiet,absent,
    Case.delivers_traces (Case.traceable_of_untraced quiet absent)⟩

theorem owes {σ τ υ : Type} {s : Pipeline σ τ υ} {m : Meanings σ τ υ}
    (gnu : m.invocation = inv)
    (regular : ∀ disk argv p, Linked m disk argv p → DriverFramesPair.RegularInputs p)
    (output : ∀ disk argv p extra kept x t l b,
      Ready s m disk argv p extra kept x t l → s.write x t l = some b →
      (m.places t l).startup.isSome = true ∧ noHeader b = true) :
    Owes s m .traces := by
  intro disk argv p extra kept x t l b f ready wrote _ read
  have linked := ready.chose.linked
  have ask := linked.2.1
  rw [gnu] at ask
  obtain ⟨startup,missing⟩ := output _ _ _ _ _ _ _ _ _ ready wrote
  exact (delivers ask (regular _ _ _ linked) extra (w := m.places t l) startup missing read).2.2

#print axioms delivers
#print axioms owes
end LinkReference.Equivalence.DriverTraceOwes
