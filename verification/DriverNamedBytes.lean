import DriverNamedBytesSchedule
import DriverExtent

namespace DriverNamedBytes
open LinkRoutes LinkReference.Equivalence DriverAppliedJobs

variable {i : Between} {c : Calls i.types} {x : Program i.types} {t : i.Slots}
  {l : i.Sections × i.Addresses} {b : ByteArray}

/-- Invert a successful write at the selected placement. The mapped
extent is the returned length. Both uses of contents have one witness. -/
theorem recover (written : (driven c).write x t l = some b) :
    ∃ one dynamic frames tables headers,
      Stage.extent c x l.1 l.2 = some b.size ∧
      c.contents x.settings x.files x.binding l.1 l.2 = some one ∧
      c.dynamic x.settings x.files x.binding l.1 l.2 = some dynamic ∧
      c.unwind x.settings x.files x.binding l.1 l.2 = some frames ∧
      c.tables x.settings x.files x.binding l.1 l.2 = some tables ∧
      c.headers x.settings x.files x.binding l.1 l.2 = some headers ∧
      ∃ ticks log, applyJobs [one.inputs ++ one.notes,dynamic,frames,tables,headers]
        (zeros b.size) ticks = some (log,b) := by
  have size := DriverExtent.written written
  simp only [driven,Stage.extent,size,Stage.apply,Stage.rewrite,Stage.headers,
    Option.bind_eq_bind,Option.bind_some,Option.pure_def,Option.bind_eq_some_iff,
    Option.map_eq_some_iff,Option.some.injEq] at written
  obtain ⟨_,⟨one,inputs,dyn,dynamic,rfl⟩,_,⟨fr,frames,rfl⟩,other,notes,ts,tables,hs,headers,eq⟩ :=
    written
  have same := Option.some.inj (notes.symm.trans inputs)
  subst other
  obtain ⟨ticks,log,exec⟩ := realize one dyn fr ts hs (zeros b.size)
  rw [eq] at exec
  exact ⟨one,dyn,fr,ts,hs,size,inputs,dynamic,frames,tables,headers,ticks,log,exec⟩

#print axioms recover
end DriverNamedBytes
