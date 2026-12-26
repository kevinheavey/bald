import IncrementalElf

/-! Change the storage of a publication without changing its link, edit,
coverage or write plan. A patch consumes the *previous* publication's readback. -/
namespace IncrementalElf
variable {F N S : Type} {m : Model F N S} {a b c : Revision F N S}

abbrev Reader (F N : Type) := ByteArray → Option (Retained F N)

def Model.reopen (m : Model F N S) (read : Reader F N) := { m with read }

def Revision.persist (a : Revision F N S) (wire : ByteArray) := { a with saved := wire }

structure Publication (read : Reader F N) (a : Revision F N S) where
  wire : ByteArray
  opens : read wire = some ⟨a.cache,a.layout,a.record⟩

variable {read : Reader F N}

theorem Saved.persist (h : Saved m a) (p : Publication read a) :
    Saved (m.reopen read) (a.persist p.wire) := ⟨p.opens,h.notes⟩

theorem Ready.persist (h : Ready m a) (p : Publication read a) :
    Ready (m.reopen read) (a.persist p.wire) :=
  ⟨⟨h.written,h.names⟩,h.toSaved.persist p,h.exactFile,h.placed,h.sound⟩

theorem Step.persist (h : Step m a b .patch) (old : Saved m a)
    (p : Publication read a) (wire : ByteArray) :
    Step (m.reopen read) (a.persist p.wire) (b.persist wire) .patch := by
  cases h with
  | patch opened trust allowed coverage plan =>
    obtain rfl := Option.some.inj (opened.symm.trans old.opens)
    exact .patch p.opens trust allowed coverage plan

/-- The middle file must both be saved successfully and supply the next patch.
No readiness or placement hypothesis is required of either patched output. -/
theorem History.persist_two (start : Ready m a) (run : History m a [b,c] [.patch,.patch])
    (p : Publication read a) (q : Publication read b) (r : Publication read c) :
    History (m.reopen read) (a.persist p.wire) [b.persist q.wire,c.persist r.wire] [.patch,.patch] := by
  cases run with
  | cons spec saved step tail =>
    cases tail with
    | cons spec' saved' step' _ =>
      exact .cons ⟨spec.written,spec.names⟩ (saved.persist q) (step.persist start.toSaved p q.wire)
        (.cons ⟨spec'.written,spec'.names⟩ (saved'.persist r) (step'.persist saved q r.wire) (.nil _))

theorem rejected {wire : ByteArray} (bad : m.read wire = none) :
    ¬ Step m (a.persist wire) b .patch := by
  intro step
  cases step with
  | patch opened _ _ _ _ =>
    change m.read wire = some _ at opened
    rw [bad] at opened
    contradiction

#print axioms History.persist_two
#print axioms rejected
end IncrementalElf
