import LinkReferenceInput

/-! A PIC link adds fields which have no input section (e.g. the GOT).
Keep the ELF directory separate and reuse the ordinary field writer
and readback contract, including signed range and overlap checks. -/
namespace LinkReference.Pic
open LinkLayout Relr.Elf Relr.Store

structure Plan where
  dir : Directory
  fields : List Field

def Plan.image (p : Plan) (b : ByteArray) : Image := ⟨b.size,p.fields,bytes b⟩

def Plan.ValidFile (p : Plan) (b : ByteArray) :=
  p.dir.Present b ∧ Valid (p.image b)

def Plan.check (p : Plan) (b : ByteArray) : Bool :=
  decide (p.dir.Present b) && decide (Valid (p.image b))

def Plan.write (p : Plan) : Option ByteArray := do
  guard (p.dir.Protected p.fields ∧ Allowed p.dir.size p.fields)
  let base ← Cell.pack p.dir.size p.dir.cells
  Relr.ByteStore.batch base (p.fields.map Field.write)

theorem check_iff (p : Plan) (b : ByteArray) : p.check b ↔ p.ValidFile b := by
  simp [Plan.check,Plan.ValidFile]

theorem write_correct {p : Plan} {b : ByteArray} (ok : p.write = some b) : p.ValidFile b := by
  by_cases ready : p.dir.Protected p.fields ∧ Allowed p.dir.size p.fields
  · simp [Plan.write,guard,ready,Option.bind_eq_some_iff] at ok
    obtain ⟨base,packed,wrote⟩ := ok
    obtain ⟨size,contents⟩ := Cell.pack_correct packed
    obtain ⟨len,eq⟩ := Relr.ByteStore.batchExact _ _ _ wrote
    obtain ⟨safe,allowed⟩ := ready
    have same := len.trans size
    refine ⟨⟨same,?_⟩,?_,?_⟩
    · intro c m
      unfold number
      rw [eq,read_frame]
      · exact contents c m
      intro w hw
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hw
      rw [Field.length]
      obtain ⟨lo,hi⟩ := safe.2.2 f hf
      rcases List.mem_append.mp m with head | tail
      · exact .inr (Nat.le_trans (safe.1 c head) lo)
      · exact .inl (Nat.le_trans hi (safe.2.1 c tail))
    · change Allowed b.size p.fields
      rw [same]
      exact allowed
    · change ∀ f ∈ p.fields, Holds (bytes b) f
      rw [eq]
      have h := selective (fields := p.fields) (fun _ => false) (bytes base) allowed.2 (by simp)
      simpa [writes,List.filter_eq_self.mpr] using h
  · simp [Plan.write,guard,ready,failure] at ok

end LinkReference.Pic
