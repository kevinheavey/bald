import MachoLoadAll
import MachoLoadRun

/-! Bald gives an image the archive members that the Lean linker gives it, in the same order. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open MachoLink (Candidate Resolved Rules)
namespace MachoLoadLink
open MachoLoads MachoLoadRun MachoLoadAll

variable {D F L I : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}

/-- **Bald's objects and the members from `extract` are the files of the Lean linker, in this order.** `e` are the objects and `z` the archive members of a
command line on which no object follows an archive. The numbers that Bald gives to names are those of `setting`. The other hypotheses are what the caller
of `extract` has to give it. -/
theorem link_is {start r : Resolved} {e z : List Candidate} {pools : List (List Candidate)} {names : List String} {rules : Rules} (few : rules.overrides = false)
    (line : rules.byPlace = false) (split : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = e ++ z)
    (he : ∀ c ∈ e, c.always = true) (hz : ∀ c ∈ z, c.always = false) (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2)
    (new : start.table = {}) (none_ : start.files = #[]) (linked : Resolved.run start pools names rules = .ok r)
    {E R I1 I2 : Type} {first : core.iter.traits.collect.IntoIterator E Std.Usize I1} {asked : core.iter.traits.collect.IntoIterator R Std.Usize I2}
    {input : Inputs} {eager : E} {roots : R} {f : F} {l : L} (g : Given many call tell (setting start e z).w (MachoLoadRun.names z).length z.length input.undefined f)
    (forced : input.forced.val = []) (count : input.definers.val.length = (MachoLoadRun.names z).length)
    (definers : ∀ i d, input.definers.val[i]? = some d → (setting start e z).w.definer i = if d.val = Std.Usize.max then none else some d.val)
    {it1 : I1} {eager_ : List Std.Usize} (into1 : first.into_iter eager = ok it1) (read1 : Reads first.iteratorInst.next it1 eager_)
    (small1 : ∀ i ∈ eager_, i.val < (MachoLoadRun.names z).length)
    (eager_is : ∀ i, i ∈ eager_.map (·.val) ↔ i ∈ (others e z).flatMap (setting start e z).w.defines)
    {it2 : I2} {roots_ : List Std.Usize} (into2 : asked.into_iter roots = ok it2) (read2 : Reads asked.iteratorInst.next it2 roots_)
    (small2 : ∀ i ∈ roots_, i.val < (MachoLoadRun.names z).length)
    (roots_is : ∀ i, i ∈ roots_.map (·.val) ↔ i ∈ names.filterMap (setting start e z).number ∨ i ∈ (others e z).flatMap (setting start e z).w.refers) :
    ∃ v, extract many first asked call tell input eager roots f l = ok v ∧
      r.files.toList.map some = (e ++ v.val.map fun x => file e z x.member.val).map fun c => c.file.toOption := by
  obtain ⟨v,t,run,loads,placed,_⟩ := extract_is (l := l) g count definers (fun _ _ => definer_able) into1 read1 small1 into2 read2 small2
    (by rw [forced]; exact .nil) (by rw [forced]; simp)
  refine ⟨v,run,?_⟩
  rw [forced] at loads
  rw [files_are few line split he hz sorted new none_ linked eager_is roots_is loads,← placed,List.map_append,List.map_append,List.map_map,List.map_map]
  congr 1
  conv => rhs; rw [← others_are (e := e) (z := z),List.map_map]
  rfl

#print axioms link_is
end MachoLoadLink
