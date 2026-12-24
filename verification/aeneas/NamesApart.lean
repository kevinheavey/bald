import OutputLookup

/-! No two merged names share an output section. `finish_merge_dedup` looks up the section of each name once, and the names differ. -/
open Aeneas Aeneas.Std Result
open bald_layout_bin_serial
open bald_layout_script_types (OutSecs)
open bald_layout_merge_types (OutputSectionId)
namespace OutputLookup

theorem names_apart (own : Bool) {out last : OutSecs} {xs : List Input} {is : List OutputSectionId} (b : Binned own out xs is last) (t : Table out)
    (room : out.secs.val.length + xs.length < 2^32) (differ : (xs.map (·.called)).Nodup) (i j : Nat) (a c : OutputSectionId)
    (ia : is[i]? = some a) (jc : is[j]? = some c) (same : a.val = c.val) : i = j := by
  obtain ⟨_,_,places⟩ := binned_exact own b t room
  have of_ (k : Nat) (d : OutputSectionId) (at_ : is[k]? = some d) : ∃ x, xs[k]? = some x ∧ (keys own last)[d.val]? = some (x.key own) := by
    have here := congrArg (·[k]?) places
    simp only [List.getElem?_map,at_,Option.map_some] at here
    cases hx : xs[k]? with
    | none => simp [hx] at here
    | some x => exact ⟨x,rfl,by simpa [hx] using here⟩
  obtain ⟨x,hx,kx⟩ := of_ i a ia
  obtain ⟨y,hy,ky⟩ := of_ j c jc
  rw [same,ky] at kx
  have called : y.called = x.called := congrArg Prod.fst (Option.some.inj kx)
  have li : i < (xs.map (·.called)).length := by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hx).1
  have lj : j < (xs.map (·.called)).length := by rw [List.length_map]; exact (List.getElem?_eq_some_iff.mp hy).1
  refine (List.Nodup.getElem_inj_iff differ (hi := li) (hj := lj)).mp (Option.some.inj ?_)
  rw [← List.getElem?_eq_getElem li,← List.getElem?_eq_getElem lj,List.getElem?_map,List.getElem?_map,hx,hy,Option.map_some,Option.map_some,called]

#print axioms names_apart
end OutputLookup
