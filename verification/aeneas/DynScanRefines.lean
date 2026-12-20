import ScanLocations
import DeferredSites

/-! Aeneas translates the collector called by settle_surviving. The
reported count includes every reference while the display keeps a prefix. -/
open Aeneas Aeneas.Std Result alloc.vec bald_undefined_references
namespace Relr.Dynamic.Scan.Extracted

abbrev Site := Std.Usize × Std.Usize × Std.U64

theorem push (l : Locations) (s : Site) (limit : Std.Usize)
    (fits : l.count.val < Std.Usize.max) :
    l.push s limit ⦃ r =>
      r.count.val = l.count.val + 1 ∧ r.sites.val =
        if l.sites.val.length < limit.val then l.sites.val ++ [s] else l.sites.val ⦄ := by
  simp only [Locations.push,UScalar.lt_equiv,Vec.len_val,Vec.length]
  split
  · apply WP.spec_bind (Vec.push_spec _ _ (by scalar_tac))
    intro v hv
    apply WP.spec_bind (Std.Usize.add_spec (by scalar_tac))
    intro n hn
    simp [hv,hn]
  · simp only [bind_ok]
    apply WP.spec_bind (Std.Usize.add_spec (by scalar_tac))
    intro n hn
    simp [hn]

def collect (limit : Std.Usize) (l : Locations) : List Site → Result Locations
  | [] => ok l
  | s::xs => do
    let next ← l.push s limit
    collect limit next xs

theorem prefixSites (limit : Std.Usize) (l : Locations) (xs : List Site)
    (bounded : l.sites.val.length ≤ limit.val)
    (fits : l.count.val + xs.length ≤ Std.Usize.max) :
    collect limit l xs ⦃ r =>
      r.count.val = l.count.val + xs.length ∧
      r.sites.val = (l.sites.val ++ xs).take limit.val ⦄ := by
  induction xs generalizing l with
  | nil => simp [collect,List.take_of_length_le bounded]
  | cons s xs ih =>
    rw [List.length_cons] at fits
    rw [collect]
    apply WP.spec_bind (push l s limit (by omega))
    rintro next ⟨inc,sites⟩
    have room : next.sites.val.length ≤ limit.val := by
      rw [sites]
      split
      · simp; omega
      · exact bounded
    apply WP.spec_mono (ih next room (by omega))
    rintro out ⟨total,kept⟩
    refine ⟨by rw [List.length_cons]; omega,?_⟩
    rw [kept,sites]
    split
    · simp
    · rw [show limit.val = l.sites.val.length by omega,List.take_left,List.take_left]

theorem diagnostic (l : Locations) (xs : List Site) (empty : l.sites.val = [])
    (fits : l.count.val + xs.length ≤ Std.Usize.max) :
    collect 3#usize l xs ⦃ r =>
      (DeferredSites.recover DeferredSites.report).map
        (Aeneas.Control.Boolean.Expr.eval (fun _ => r.sites.val.isEmpty)) =
      some (Mir.warnDeferred xs.isEmpty) ⦄ := by
  apply WP.spec_mono (prefixSites _ l xs (by simp [empty]) fits)
  rintro out ⟨_,kept⟩
  rw [DeferredSites.report_eq,kept,empty,List.nil_append]
  cases xs <;> rfl

#print axioms push
#print axioms prefixSites
#print axioms diagnostic
end Relr.Dynamic.Scan.Extracted
