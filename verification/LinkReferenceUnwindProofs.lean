import LinkReferenceRuntimeImage

namespace LinkReference.Frames
open LinkObjects LinkObjects.Unwind LinkPlan LinkLayout

/-- Decisions are per FDE, even when two records share an input CIE.
The same code section can contribute several distinct addends. -/
theorem retained (l : Layout) (rs : List Record) (x : Live) :
    x ∈ rs.filterMap (retain l) ↔
    ∃ r ∈ rs, ∃ base, l.find? (fun b => b.id == r.code) = some base ∧
      x = ⟨⟨base.address+r.addend,r.len⟩,r.instructions⟩ := by
  simp only [List.mem_filterMap,retain,Bind.bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq]
  simp [eq_comm]

/-- The search order is independent of the physical record order. -/
theorem indexed (rows : List Unwind.Row) : (index rows).Perm rows :=
  List.mergeSort_perm ..

theorem relative_exact {dest base word : Nat} (ok : relative dest base = .ok word) :
    (base : Int) + Form.signed.extend word = dest := by
  obtain ⟨_,valid,result⟩ := bind_read ok
  have fit := checked valid
  simp only [Bool.and_eq_true,decide_eq_true_eq] at fit
  simp only [pure,Except.pure,Except.ok.injEq] at result
  subst word
  simp [Form.bits,Form.width,Form.extend]
  split <;> omega

/-- The independently decoded table in a successful runtime image has
exactly the live input ranges, including their multiplicities. Its search
agrees with the physical FDE scan at every PC. -/
theorem lookup {r : Request} {x : Runtime.Image} {b : ByteArray}
    (ready : Runtime.prepare r = .ok x) (ok : Runtime.link r = .ok b)
    (someFrames : x.ranges ≠ []) :
    ∃ t, output b true = .ok t ∧ Consistent x.ranges t ∧
      (∀ pc row, search t.index pc = some row ↔ row ∈ t.frames ∧ Contains row.span pc) ∧
      ∀ pc s, (∃ row, search t.index pc = some row ∧ row.span = s) ↔
        s ∈ x.ranges ∧ Contains s pc := by
  have pass := Runtime.link_correct ok
  simp only [Runtime.check,ready,Bool.and_eq_true] at pass
  have h := pass.2
  cases read : output b true with
  | error e => simp [check,read,someFrames] at h
  | ok t =>
    have cert : Consistent x.ranges t := by simpa [check,read,someFrames] using h
    exact ⟨t,rfl,cert,cert.index_exact,cert.coverage⟩

end LinkReference.Frames
