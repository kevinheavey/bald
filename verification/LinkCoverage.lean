import LinkClosure

open LinkPlan LinkLayout

namespace LinkClosure
open LinkResolve Relr.Store

/-- Check the actual final whole objects, regardless of how many retries,
promotions or reverse lookups produced them. A skipped site must exist
in the prior source, yield the same physical field, and stay clear of
entries that could have been forwarded. No output bytes enter this test. -/
def coversFields (e : Edit) (whole : List Nat) : Bool :=
  (liveSites e.next).all fun a => decide (owner a ∈ whole ∨
    (a ∈ liveSites e.prior ∧
      place e.after (oracle e.next.input) a = place e.before (oracle e.prior.input) a ∧
      ∀ k ∈ a.key.toList, k ∉ e.force))

def skipFields (e : Edit) (whole : List Nat) (f : Field) :=
  decide (f ∈ omitted e whole)

/-- Coverage at the endpoint suffices even if no round asked for a
particular moved name. This replaces the exhaustive-request premise
when the final whole set and both placements can be recovered. -/
theorem covered_repair {e : Edit} {whole : List Nat} {old now : Image}
    (prior : Prior e old) (current : Valid now) (covers : coversFields e whole) :
    let selected := writes (skipFields e whole) now.fields
    LinkRepair.repairs old now.size now.fields =
      some ⟨now.size,now.fields,queue old.bytes selected⟩ ∧
    ∀ f ∈ now.fields, read (queue old.bytes selected) f.file f.width =
      read now.bytes f.file f.width := by
  intro _selected
  have safe : ∀ f ∈ now.fields, skipFields e whole f → Holds old.bytes f := by
    intro f _ yes
    apply prior.valid.2
    obtain ⟨a,selected,rfl⟩ := List.mem_map.mp (of_decide_eq_true yes)
    obtain ⟨mem,left⟩ := List.mem_filter.mp selected
    have absent : owner a ∉ whole := by simpa using left
    obtain ⟨prev,same,free⟩ := (of_decide_eq_true (List.all_eq_true.mp covers a mem)).resolve_left absent
    rw [same]
    exact prior.includes a prev free
  constructor
  · rw [LinkRepair.repairs_eq,repair,publish,ite_eq_left current.1]
    have same := full_bytes _ current.1.2 safe
    have minimal := full_bytes (keep := reuse old) old.bytes current.1.2
      (fun _ _ h => (of_decide_eq_true h).2)
    change some _ = some (Image.mk _ _ (queue _ (writes _ _)))
    rw [same,minimal]
  · intro f mem
    exact (selective _ _ current.1.2 safe f mem).trans (current.2 f mem).symm

end LinkClosure
