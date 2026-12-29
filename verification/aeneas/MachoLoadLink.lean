import MachoLoadAll
import MachoLoadListed
import MachoLoadMixed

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

/-- **The same on any command line**, by `ordered::extract`. `all` are the files in the order of the command, `v` has them in the order in which Bald reads them.
In the image they are in the order of the command (`l`). -/
theorem mixed_is {start r : Resolved} {all : List Candidate} {pools : List (List Candidate)} {names : List String} {rules : Rules} (few : rules.overrides = false)
    (line_ : rules.byPlace = true) (is : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = all)
    (sorted : (offers (MachoLoadMixed.members all)).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[])
    (linked : Resolved.run start pools names rules = .ok r) {line : ordered.Line} {roots : Slice Std.Usize} {l : L}
    (i : MachoLoadListed.Input tell (setting start (MachoLoadMixed.objects all) (MachoLoadMixed.members all)).w (MachoLoadRun.names (MachoLoadMixed.members all)).length
      (MachoLoadMixed.members all ++ MachoLoadMixed.objects all).length line)
    (order : line.order.val.map (·.val) = MachoLoadMixed.order all 0 (MachoLoadMixed.members all).length)
    (eager : line.eager.val = List.replicate (MachoLoadMixed.members all).length false ++ List.replicate (MachoLoadMixed.objects all).length true)
    (small : ∀ i ∈ roots.val, i.val < (MachoLoadRun.names (MachoLoadMixed.members all)).length)
    (roots_is : ∀ i, i ∈ roots.val.map (·.val) ↔ i ∈ names.filterMap (setting start (MachoLoadMixed.objects all) (MachoLoadMixed.members all)).number) :
    ∃ (v : alloc.vec.Vec Std.Usize) (l' : List Nat), ordered.extract tell line roots l = ok v ∧ l'.Perm (v.val.map (·.val)) ∧
      (l'.Pairwise fun a b => (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) a).place ≤ (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) b).place) ∧
      r.files.toList.map some = l'.map fun m => (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) m).file.toOption := by
  let e := MachoLoadMixed.objects all
  let z := MachoLoadMixed.members all
  obtain ⟨once,fine⟩ := MachoLoadMixed.order_once all
  have on (f : Nat) (lt : f < (z ++ e).length) : MachoLoadListed.Line.eager line f = decide (z.length ≤ f) := by
    unfold MachoLoadListed.Line.eager
    rw [eager]
    by_cases a : f < z.length
    · rw [List.getElem?_append_left (by simpa using a),List.getElem?_replicate_of_lt a]; simp; omega
    · rw [List.getElem?_append_right (by simpa using a),List.getElem?_replicate_of_lt (by rw [List.length_append] at lt; rw [List.length_replicate]; change _ - z.length < e.length; omega)]
      simp; omega
  obtain ⟨v,t,rest,run,go,loaded,perm⟩ := MachoLoadListed.ordered_is (left := (setting start e z).w.pool z.length) (l := l) i small
    (fun f hf => fine _ (by rw [← order]; exact List.mem_map_of_mem hf)) (by rw [order]; exact once) (fun m lt => by
      rw [pool_work,on m lt]
      by_cases a : m < z.length
      · simp only [a,ite_true,Nat.not_le.mpr a,decide_false,Bool.false_eq_true,ite_false]; rfl
      · simp [a,Nat.not_lt.mp a])
  obtain ⟨t',left',go',⟨_,l',perm',places,files⟩⟩ := MachoLoadMixed.run_is few line_ is sorted new none_ linked
  have same : (line.order.val.map (·.val)).flatMap ((setting start e z).w.entry (MachoLoadListed.Line.eager line)) =
      (MachoLoadMixed.order all 0 z.length).flatMap ((setting start e z).w.entry fun f => decide (z.length ≤ f)) := by
    rw [order]
    refine List.flatMap_congr fun f hf => ?_
    unfold MachoLoading.World.entry
    rw [on f (fine f hf)]
  rw [same] at go
  rw [refers_first _ _ _ rfl] at go'
  have wanted : (fun n => decide (n ∈ roots.val.map (·.val))) = fun n => decide (n ∈ names.filterMap (setting start e z).number) || false := by
    funext n; rw [Bool.or_false]; exact decide_eq_decide.mpr (roots_is n)
  rw [wanted] at go
  have both := go.symm.trans go'
  cases both
  exact ⟨v,l',run,by rw [loaded]; exact perm'.trans perm,places,files⟩

#print axioms link_is
#print axioms mixed_is
end MachoLoadLink
