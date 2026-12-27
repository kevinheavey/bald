import DriverGNUProperties
import DriverMappedHeaders

/-! The static contents check for outputs without PT_GNU_PROPERTY.
Use the program table in the bytes, independently of the proposed places. -/
namespace DriverFeaturePair
open SystemLink SystemLink.Meaning

def NoProperty (b : ByteArray) : Prop :=
  0x6474e553 ∉ (DriverLoadAlign.rows b).map (·.1.kind)

/-- Reuse the writer's static header forms. A PT_PHDR before the
loads is allowed, and the GNU stack header is not a property note. -/
theorem ofRows {b : ByteArray} {n : Nat} {exec : Bool}
    (headers : DriverOpenStatic.Headers b)
    (forms : ∀ r ∈ LinkReference.loads b, DriverMappedHeaders.Row b n exec r) :
    NoProperty b := by
  unfold NoProperty
  rw [DriverMappedHeaders.access headers,List.map_map]
  intro mem
  obtain ⟨r,inside,kind⟩ := List.mem_map.mp mem
  change r.segment.kind = 0x6474e553 at kind
  rcases forms r inside with ⟨load,_⟩ | ⟨stack,_⟩ | ⟨_,_,_,_,_,phdr⟩
  · omega
  · omega
  · rw [phdr] at kind
    exact (by decide : (6 : Nat) ≠ 0x6474e553) kind

theorem missing {b : ByteArray} {f : File} {startup}
    (read : File.open b startup = .ok f) (none : NoProperty b) :
    f.view.access.filter (·.1.kind == 0x6474e553) = [] := by
  rw [(DriverLoadAlign.opened read).1]
  apply List.filter_eq_nil_iff.mpr
  intro row mem eq
  exact none (List.mem_map.mpr ⟨row,mem,eq_of_beq eq⟩)

/-- A single plain object clears the shared bits. On this same opened
file the command can then force exactly the empty mask. -/
theorem featured_iff {b : ByteArray} {f : File} {x : Places}
    (read : File.open b x.startup = .ok f) (none : NoProperty b)
    (p : Selection) (extra : List Section)
    (plain : ∃ obj ∈ p.link.source.files, obj.features = 0) :
    (Case.mk (p.grown extra) x f).featured = true ↔ p.options.forced = 0 := by
  have absent := missing read none
  refine ⟨fun ok => ?_,DriverGNUProperties.absent read absent p extra plain⟩
  have mask := (DriverGNUProperties.featured_iff read (.absent absent) p extra).mp ok
  exact (Nat.or_eq_zero_iff.mp mask.symm).2

/-- No choice of extra sections or startup range can rescue a forced
feature on a file whose program table has no property header. -/
theorem conflict {b : ByteArray} (none : NoProperty b) (p : Selection)
    (forced : p.options.forced ≠ 0) : ¬ Means p b := by
  rintro ⟨extra,x,f,_,read,all⟩
  let c : Case := ⟨p.grown extra,x,f⟩
  have ok : c.featured = true := all ("processor features",c.featured) (by
    unfold Case.conditions
    iterate 18 apply List.mem_cons_of_mem
    exact List.mem_cons_self)
  have mask := (DriverGNUProperties.featured_iff read (.absent (missing read none)) p extra).mp ok
  apply forced
  exact (Nat.or_eq_zero_iff.mp mask.symm).2

end DriverFeaturePair
