import WasmGiven
import WasmSmallFits
import WasmSmallFollowed
import WasmTabledFits
import WasmTabledSaid

/-! The small link with its archive, from the rounds that load the member over the replayed order to the names that Bald defines itself. Every hypothesis of `given_right` is
proved for it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_gc_roots ParseRun WasmModel
open WasmSmallLink (caller callee inline caller' callee' inline' files small slice vec setting)
open WasmSetting (loaded)
open WasmSmallOrder (input replayed)
open WasmSmallFollowed (arrangement tabled)
open WasmSmallFits (mem holds)
namespace WasmSmallReplayed

/-- All of selection. -/
def whole : Result (alloc.vec.Vec WasmWinner.Object × bald_wasm_definitions.definitions.Definitions) := do
  let r ← replayed
  let f ← arrange.follow r.1.met (arrangement r.2) (alloc.vec.Vec.deref r.2.first_definitions) (slice [WasmSmallLink.nothing,WasmSmallLink.nothing,WasmSmallLink.nothing]) WasmSmallLink.rules
  let t ← tabled f.2.1 f.1.1
  let m ← made.names (alloc.vec.Vec.deref f.2.1.objects) (alloc.vec.Vec.deref f.2.1.active) (false,false) t.1
  let a ← made.add m.names (f.2.1.objects,f.2.1.active,t.1) ⟨Unit,⟨⟨⟨fun _ z => ok z⟩,fun _ z => ok (z,())⟩,fun _ z => ok z⟩,()⟩
  ok (a.1,a.2.1)

/-- **Bald's selection is what the later stages ask for,** also with an archive. -/
theorem fitted_replayed {v d} (run : whole = ok (v,d)) : ∃ file order parsed n, small.files.toList = parsed.map file ∧ (WasmFits.whole v.val (look d) order parsed n).Fits small := by
  unfold whole at run
  obtain ⟨⟨r,o⟩,first,run⟩ := bind_ok.mp run
  obtain ⟨⟨⟨firsts,position⟩,st',ins'⟩,follow,run⟩ := bind_ok.mp run
  obtain ⟨⟨defs,st''⟩,table_,run⟩ := bind_ok.mp run
  obtain ⟨m,names,run⟩ := bind_ok.mp run
  obtain ⟨⟨v',d',act'⟩,add,run⟩ := bind_ok.mp run
  cases same run
  obtain ⟨ran,all,_,kept⟩ := WasmSmallFollowed.parts first
  have given := WasmSmallFollowed.given kept
  obtain ⟨parsed,e,fits⟩ : ∃ parsed, small.files.toList = parsed.map (loaded (input r.met r.rows) [caller',inline'] [callee']) ∧
      (WasmFits.whole v'.val (look d') (o.list.val.map (·.val)) parsed st'.objects.val.length).Fits small := by
    refine WasmGiven.given_right (l := small) (objects := [caller',inline']) (placed := [(callee',0)]) (needs := []) WasmSmallFollowed.counted WasmSmallFollowed.links
      rfl (fun z => by simp [small]) WasmSmallOrder.agreed sets fresh WasmSmallFollowed.empty_ (WasmSmallFollowed.kept_ kept) WasmSmallFollowed.scanned given (WasmSmallOrder.native kept)
      (by rw [given.definitions]; exact WasmSmallOrder.provides (WasmSmallFollowed.one kept)) (by simp [input]) rfl (by simp [input]) rfl (zs := []) (by simp [input]; exact ⟨[],.nil,rfl⟩) .nil ran all
      WasmSmallFollowed.once (WasmSmallFollowed.agree kept)
      ⟨lookup,numbered⟩ holds WasmSmallLink.native_rules (by simp [arrangement,WasmSteps.deref_val]) (by simp [arrangement,WasmSteps.deref_val]) (by simp [arrangement,WasmSteps.deref_val])
      follow (WasmSmallFollowed.tabled_exact table_) (fun z y h => by simpa [core.ops.function.Fn.dyn,eq_comm] using h) names add
      (fun c d s a _ hc hd _ _ _ => WasmSmallFollowed.typed kept ran all follow hc hd) (fun f i o s sy h hs hy k => ?_) (fun p i o c z ho _ hn _ _ => ?_) (fun f i s z hs _ _ ch _ _ => ?_)
    · have e : loaded (input r.met r.rows) [caller',inline'] [callee'] f = files f := WasmSmallFollowed.same_file kept f (List.getElem?_eq_some_iff.mp h).1
      rw [show (([(callee',0)] : List (WasmLink.ObjectFile × Nat)).map (·.1)) = [callee'] from rfl,e] at hy ⊢
      exact WasmSmallLink.held h hs hy
    · obtain ⟨_,_,_,_,none_⟩ := WasmSmallFollowed.like_ kept ran all follow ho
      rw [none_] at hn; cases hn
    · -- Each name that a file uses is defined.
      exfalso
      rw [WasmSmallLink.chosen_] at ch
      obtain ⟨o,ho,hi⟩ := Option.bind_eq_some_iff.mp hs
      match f with
      | 0 =>
        cases ho
        match i with
        | 0 => cases hi; exact absurd ch (by decide)
        | 1 => cases hi; exact absurd ch (by decide)
        | _+2 => cases hi
      | 1 =>
        cases ho
        match i with
        | 0 => cases hi; exact absurd ch (by decide)
        | _+1 => cases hi
      | 2 =>
        cases ho
        match i with
        | 0 => cases hi; exact absurd ch (by decide)
        | _+1 => cases hi
      | _+3 => cases ho
  exact ⟨_,_,parsed,_,e,fits⟩

/-- The files of this link need no reference to the table of functions, so it is the same with the references that Bald would add, and what it selects fits both. -/
theorem fitted_tabled {v d} (run : whole = ok (v,d)) : ∃ order parsed n, ∃ l : WasmLink.Meaning.Link, l = {small with files := small.files.map WasmTabledSaid.completed} ∧
    (WasmFits.whole v.val (look d) order parsed n).Fits l ∧ (WasmFits.whole v.val (look d) order parsed n).Fits small := by
  obtain ⟨_,order,parsed,n,_,fits⟩ := fitted_replayed run
  have same_ : {small with files := small.files.map WasmTabledSaid.completed} = small := by
    have each : ∀ o ∈ small.files, WasmTabledSaid.completed o = o := by
      intro o m
      unfold WasmTabledSaid.completed
      refine dite_eq_right fun ⟨k,h⟩ => ?_
      have := h.other
      simp only [small,List.mem_toArray,List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl | rfl | rfl <;> exact absurd this (by decide +kernel)
    have : small.files.map WasmTabledSaid.completed = small.files := by
      refine (Array.map_congr_left each).trans ?_
      simp
    rw [this]
  exact ⟨order,parsed,n,_,rfl,same_.symm ▸ fits,WasmReplay.Tabled.fits_so WasmTabledSaid.adds (same_.symm ▸ fits) WasmSmallOrder.agreed⟩

-- There is such a run. The member's object comes first, and Bald's own last.
#guard (match whole.match with | .ok (v,d) => v.val.length == 4 && look d WasmSmallLink.f_ == some (0,0) && look d WasmSmallLink.main_ == some (1,0) && (look d (toStr "__heap_end")).map (·.1) == some 3 | _ => false)
#print axioms fitted_replayed
#print axioms fitted_tabled
end WasmSmallReplayed
