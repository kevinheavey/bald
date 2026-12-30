import MachoLoadAll
import MachoLoadListed
import MachoLoadRounds

/-! Bald loads the archive members that the Lean linker loads, in the same order. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open MachoLink (Candidate Resolved)
namespace MachoLoadLink
open MachoLoads MachoLoadRun MachoLoadAll MachoLoadTails
open MachoLoadLater (rest)
open MachoLoadLeft (kept)
open MachoLoadRounds (Reads tasks)

variable {D F L I : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}

/-- **`extract` does one round** (`Reads`), with the objects `e` that are there and the archive members `z`. The numbers that Bald gives to names are those of `setting`. The other hypotheses are what
the caller of `extract` has to give it. Bald gets each member's place in the order of reading (`read`) with it. -/
theorem round_is {start : Resolved} {e z : List Candidate} {names : List String} (he : ∀ c ∈ e, c.always = true) (hz : ∀ c ∈ z, c.always = false)
    {E R I1 I2 : Type} {first : core.iter.traits.collect.IntoIterator E Std.Usize I1} {asked : core.iter.traits.collect.IntoIterator R Std.Usize I2}
    {input : Inputs} {eager : E} {roots : R} {f : F} {l : L} (g : Given many call tell (setting start e z).w (MachoLoadRun.names z).length z.length input.undefined f)
    (forced : input.forced.val = []) (count : input.definers.val.length = (MachoLoadRun.names z).length)
    (definers : ∀ i d, input.definers.val[i]? = some d → (setting start e z).w.definer i = if d.val = Std.Usize.max then none else some d.val)
    {it1 : I1} {eager_ : List Std.Usize} (into1 : first.into_iter eager = ok it1) (read1 : IteratorStream.Reads first.iteratorInst.next it1 eager_)
    (small1 : ∀ i ∈ eager_, i.val < (MachoLoadRun.names z).length)
    (eager_is : ∀ i, i ∈ eager_.map (·.val) ↔ i ∈ (others e z).flatMap (setting start e z).w.defines)
    {it2 : I2} {roots_ : List Std.Usize} (into2 : asked.into_iter roots = ok it2) (read2 : IteratorStream.Reads asked.iteratorInst.next it2 roots_)
    (small2 : ∀ i ∈ roots_, i.val < (MachoLoadRun.names z).length)
    (roots_is : ∀ i, i ∈ roots_.map (·.val) ↔ i ∈ names.filterMap (setting start e z).number ∨ i ∈ (others e z).flatMap (setting start e z).w.refers) :
    ∃ (v : alloc.vec.Vec Selected) (x : MachoLoadRounds.Loaded), extract many first asked call tell input eager roots f l = ok v ∧ Reads false start names (e ++ z) x ∧ x.placed = e ++ v.val.map (fun x => file e z x.member.val) ∧
      x.read.length = x.placed.length ∧ (∀ y ∈ v.val, x.read[e.length+y.read.val]? = some (file e z y.member.val)) ∧ x.left = rest z fun m => decide (m ∈ v.val.map (·.member.val)) := by
  obtain ⟨v,t,run,loads,placed,length_,reads⟩ := extract_is (l := l) g count definers (fun _ _ => definer_able) into1 read1 small1 into2 read2 small2
    (by rw [forced]; exact .nil) (by rw [forced]; simp)
  rw [forced] at loads
  obtain ⟨left,go⟩ := loads_go eager_is roots_is loads
  have mem : MachoLoadMixed.members (e ++ z) = z := by rw [members_append,(only_objects he).1,(only_members hz).1,List.nil_append]
  have obj : MachoLoadMixed.objects (e ++ z) = e := by rw [objects_append,(only_objects he).2.1,(only_members hz).2.1,List.append_nil]
  refine ⟨v,_,run,⟨{ t with loaded := others e z ++ t.loaded, placed := others e z ++ t.placed },left,?_,rfl⟩,?_,?_,fun y hy => ?_,?_⟩
  · unfold tasks
    simp only [mem,obj,Bool.false_eq_true,ite_false]
    exact go
  · simp only [mem,obj,List.map_append,others_are,← placed,List.map_map]; rfl
  · simp [length_]
  · simp only [mem,obj,List.map_append,others_are]
    rw [List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,List.getElem?_map,reads y hy]; rfl
  · simp only [mem,placed]
    unfold MachoLoadLater.rest kept
    congr 1
    refine List.filter_congr fun x hx => ?_
    have lt := (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hx)).1
    refine congrArg (!·) (decide_eq_decide.mpr ?_)
    rw [List.mem_append]
    exact or_iff_right fun h => by have := (List.mem_range'_1.mp h).1; omega

/-- **`ordered::extract` does one round too**, on any command line. `all` are the files in the order of the command, and `v` has them in the order in which Bald reads them. -/
theorem round_line {start : Resolved} {all : List Candidate} {names : List String} {line : ordered.Line} {roots : Slice Std.Usize} {l : L}
    (i : MachoLoadListed.Input tell (setting start (MachoLoadMixed.objects all) (MachoLoadMixed.members all)).w (MachoLoadRun.names (MachoLoadMixed.members all)).length
      (MachoLoadMixed.members all ++ MachoLoadMixed.objects all).length line)
    (order : line.order.val.map (·.val) = MachoLoadMixed.order all 0 (MachoLoadMixed.members all).length)
    (eager : line.eager.val = List.replicate (MachoLoadMixed.members all).length false ++ List.replicate (MachoLoadMixed.objects all).length true)
    (small : ∀ i ∈ roots.val, i.val < (MachoLoadRun.names (MachoLoadMixed.members all)).length)
    (roots_is : ∀ i, i ∈ roots.val.map (·.val) ↔ i ∈ names.filterMap (setting start (MachoLoadMixed.objects all) (MachoLoadMixed.members all)).number) :
    ∃ (v : alloc.vec.Vec Std.Usize) (x : MachoLoadRounds.Loaded), ordered.extract tell line roots l = ok v ∧ Reads true start names all x ∧
      x.read = v.val.map (fun m => file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) m.val) ∧ x.placed.Perm x.read ∧
      x.left = rest (MachoLoadMixed.members all) fun m => decide (m ∈ v.val.map (·.val)) := by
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
  obtain ⟨v,t,rest_,run,go,loaded,perm⟩ := MachoLoadListed.ordered_is (left := (setting start e z).w.pool z.length) (l := l) i small
    (fun f hf => fine _ (by rw [← order]; exact List.mem_map_of_mem hf)) (by rw [order]; exact once) (fun m lt => by
      rw [pool_work,on m lt]
      by_cases a : m < z.length
      · simp only [a,ite_true,Nat.not_le.mpr a,decide_false,Bool.false_eq_true,ite_false]; rfl
      · simp [a,Nat.not_lt.mp a])
  have same : (line.order.val.map (·.val)).flatMap ((setting start e z).w.entry (MachoLoadListed.Line.eager line)) =
      (MachoLoadMixed.order all 0 z.length).flatMap ((setting start e z).w.entry fun f => decide (z.length ≤ f)) := by
    rw [order]
    refine List.flatMap_congr fun f hf => ?_
    unfold MachoLoading.World.entry
    rw [on f (fine f hf)]
  rw [same] at go
  have wanted : (fun n => decide (n ∈ roots.val.map (·.val))) = fun n => decide (n ∈ names.filterMap (setting start e z).number) || false := by
    funext n; rw [Bool.or_false]; exact decide_eq_decide.mpr (roots_is n)
  rw [wanted] at go
  refine ⟨v,_,run,⟨t,rest_,?_,rfl⟩,?_,perm.map _,?_⟩
  · unfold tasks
    simp only [ite_true]
    rw [refers_first _ _ _ rfl]
    exact go
  · rw [← loaded,List.map_map]; rfl
  · change MachoLoadLater.rest z (MachoLoadLater.Gone t) = _
    unfold MachoLoadLater.rest kept
    congr 1
    refine List.filter_congr fun x _ => congrArg (!·) (decide_eq_decide.mpr ?_)
    rw [loaded]; exact perm.mem_iff

#print axioms round_is
#print axioms round_line
end MachoLoadLink
