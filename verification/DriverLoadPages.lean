import DriverLoadPagesBounds
import DriverLoadAlign
import ShortImageProofs

/-! Transfer default placement to the static x86-64 reader. No layout
success predicate or page check on the completed image is required. -/
namespace DriverLoadPages
open Relr Relr.Dynamic.Place SystemLink SystemLink.Meaning

def segment (l : Load) : Mapping.Segment := ⟨1,l.f,l.v,l.bytes,l.mem⟩

def decoded (b : ByteArray) := (DriverLoadAlign.rows b).map (·.1)

theorem opened {b first last f} (ok : File.open b (some (first,last)) = .ok f) :
    f.view.segments = decoded b ∧ f.view.segments.filter (·.kind == 2) = [] := by
  have access := (DriverLoadAlign.opened ok).1
  unfold File.open at ok
  split at ok
  · rename_i v read
    cases ok
    obtain ⟨reads,started⟩ := Short.view_reads read
    change v.access = _ at access
    refine ⟨?_,started.static⟩
    change v.segments = _
    rw [decoded,← access,reads.segments,reads.access,List.map_map]
    rfl
  · cases ok

/-- Other rows (e.g. stack and notes) can occur anywhere and can repeat. -/
def uniqueExtras (ss : List Mapping.Segment) : Prop :=
  ((ss.map (·.kind)).filter (fun k => k == 7 || k == 0x6474e552)).Nodup

private theorem once {ks : List Nat} (h : ks.Nodup) (k : Nat) : ks.count k ≤ 1 := by
  induction ks with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨fresh,rest⟩ := List.nodup_cons.mp h
    by_cases eq : x = k
    · subst x
      simp [List.count_eq_zero_of_not_mem fresh]
    · simpa [List.count_cons,eq] using ih rest

/-- The serialization premise matches only the LOAD fields used by the
reader in table order. TLS and RELRO can each have an optional row. -/
theorem ofOpen {cur : Cursor} {gs : List Group} {ls : List Load}
    {b first last f} (ordinary : Ordinary true gs)
    (placed : loads 4096 cur gs = some ls)
    (small : cur.v + (gs.map cost).sum ≤ 2^47)
    (ok : File.open b (some (first,last)) = .ok f)
    (written : (decoded b).filter (·.kind == 1) = ls.map segment)
    (extras : uniqueExtras (decoded b)) (p : Selection) (w : Places) :
    (Case.mk p w f).pages = true := by
  obtain ⟨read,static⟩ := opened ok
  obtain ⟨each,pairs⟩ := placedPages ordinary placed small
  rw [read] at static
  simp only [Case.pages,Case.view,read,written,Bool.and_eq_true,List.all_eq_true,
    beq_iff_eq,decide_eq_true_eq]
  refine ⟨⟨fun s m => ?_,fun pair m => ?_⟩,fun k m => ?_⟩
  · obtain ⟨l,mem,rfl⟩ := List.mem_map.mp m
    exact each l mem
  · rw [← List.map_drop,List.zip_map] at m
    obtain ⟨q,mem,rfl⟩ := List.mem_map.mp m
    exact pairs q mem
  · rcases List.mem_cons.mp m with rfl | other
    · simp [static]
    have special : (k == 7 || k == 0x6474e552) = true := by simpa using other
    have bound := once extras k
    rw [List.count_filter (p := fun n : Nat => n == 7 || n == 0x6474e552) special,
      List.count_eq_countP,List.countP_map,
      List.countP_eq_length_filter] at bound
    exact bound

#print axioms ofOpen
end DriverLoadPages
