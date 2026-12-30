import MachoNameWorld
import MachoLoadLink
import MachoLinkIdle

/-! What the driver has to pass to `extract` and `ordered::extract`, by names. With the numbers of `number_all` that is what the proofs about loading archive members
ask for (`MachoLoadLink`). -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open MachoLink (Candidate Resolved Rules)
open MachoLoads MachoLoadRun MachoNameTable MachoNameNumbers
namespace MachoNameDriver

variable {T : Type} [DecidableEq T] {f : String → T}

/-- What a file refers to so that archives are searched for it, as Bald reads its names. -/
def asks (f : String → T) (c : Candidate) : List T := (c.summary.demands.toList.filter (·.pulls)).map fun d => f d.name

def defs (f : String → T) (c : Candidate) : List T := c.summary.offers.toList.map fun o => f o.name

/-- The numbers of names, without those that no archive member defines. -/
def numbers (l : List T) (ns : List T) : List Nat := ns.filterMap fun n => l.idxOf? n

variable {H : T → Nat} {members : List (Slice T)} {e z : List Candidate} {r : Resolved} {n : Nat} {some_ : 0 < n} {x : bald_macho_archive_numbers.table.Numbered T}

theorem few {l ns : List T} {i : Nat} (h : i ∈ numbers l ns) : i < l.length := by
  obtain ⟨_,_,h⟩ := List.mem_filterMap.mp h
  obtain ⟨lt,_⟩ := List.idxOf?_eq_some_iff.mp h
  exact lt

section
variable (inj : Function.Injective f) (same : MachoNameWorld.Reads f members z) (fits : Fits n some_ H (definitions members) x)
include inj same fits

theorem asks_are (c : Candidate) : numbers x.names.val (asks f c) = c.summary.demands.toList.filterMap fun d => if d.pulls then (setting r e z).number d.name else none := by
  unfold numbers asks
  rw [List.filterMap_map,List.filterMap_filter]
  refine List.filterMap_congr fun d _ => ?_
  cases d.pulls <;> simp [(MachoNameWorld.names_are (r := r) (e := e) inj same fits).2]

theorem defs_are (c : Candidate) : numbers x.names.val (defs f c) = c.summary.offers.toList.filterMap fun o => (setting r e z).number o.name := by
  unfold numbers defs
  rw [List.filterMap_map]
  refine List.filterMap_congr fun o _ => ?_
  simp [(MachoNameWorld.names_are (r := r) (e := e) inj same fits).2]

theorem roots_are (names : List String) : numbers x.names.val (names.map f) = names.filterMap (setting r e z).number := by
  unfold numbers
  rw [List.filterMap_map]
  refine List.filterMap_congr fun o _ => ?_
  simp [(MachoNameWorld.names_are (r := r) (e := e) inj same fits).2]

theorem long (r : Resolved) (e : List Candidate) : x.names.val.length = (MachoLoadRun.names z).length := by
  rw [(MachoNameWorld.names_are (r := r) (e := e) inj same fits).1,List.length_map]

omit [DecidableEq T] inj same fits in
theorem others_map (g : Candidate → List Nat) : (others e z).flatMap (fun m => g (file e z m)) = e.flatMap g := by
  have := congrArg (List.flatMap g) (others_are (e := e) (z := z))
  rwa [List.flatMap_map] at this

/-- What the files that are no archive members refer to and define. -/
theorem others_refer : (e.flatMap fun c => numbers x.names.val (asks f c)) = (others e z).flatMap (setting r e z).w.refers := by
  rw [← others_map]
  exact List.flatMap_congr fun m _ => asks_are (r := r) (e := e) inj same fits _

theorem others_define : (e.flatMap fun c => numbers x.names.val (defs f c)) = (others e z).flatMap (setting r e z).w.defines := by
  rw [← others_map]
  exact List.flatMap_congr fun m _ => defs_are (r := r) (e := e) inj same fits _

end

/-- **Whether a library hides a name from an archive member.** `hides d t` is what the driver finds for the first member `d` that defines `t`. -/
def Hides (f : String → T) (r : Resolved) (z : List Candidate) (hides : Nat → T → Bool) : Prop :=
  ∀ d s, hides d (f s) = provided r s ((z[d]?).elim 0 (·.position))

/-- The definers after those are left out that a library hides. -/
def shown (hides : Nat → T → Bool) (x : bald_macho_archive_numbers.table.Numbered T) : List Nat :=
  (x.definers.val.zip x.names.val).map fun (d,t) => if hides d.val t then Std.Usize.max else d.val

theorem definers_shown (inj : Function.Injective f) (same : MachoNameWorld.Reads f members z) (fits : Fits n some_ H (definitions members) x) (fine : z.length < Std.Usize.max)
    {hides : Nat → T → Bool} (hidden : Hides f r z hides) {definers : List Std.Usize} (are : definers.map (·.val) = shown hides x) :
    definers.length = (MachoLoadRun.names z).length ∧ ∀ i d, definers[i]? = some d → (setting r e z).w.definer i = if d.val = Std.Usize.max then none else some d.val := by
  obtain ⟨size,each⟩ := MachoNameWorld.definers_are (r := r) (e := e) inj same fits
  obtain ⟨names_,_⟩ := MachoNameWorld.names_are (r := r) (e := e) inj same fits
  have all := long inj same fits r e
  have count : definers.length = (MachoLoadRun.names z).length := by
    have := congrArg List.length are
    simp only [List.length_map,shown,List.length_zip] at this
    omega
  refine ⟨count,fun i d hd => ?_⟩
  have lt : i < (MachoLoadRun.names z).length := by rw [← count]; exact (List.getElem?_eq_some_iff.mp hd).1
  obtain ⟨s,hs⟩ : ∃ s, (MachoLoadRun.names z)[i]? = some s := ⟨_,List.getElem?_eq_getElem lt⟩
  obtain ⟨d0,hd0⟩ : ∃ d0, x.definers.val[i]? = some d0 := ⟨_,List.getElem?_eq_getElem (by rw [size]; exact lt)⟩
  have ht : x.names.val[i]? = some (f s) := by rw [names_,List.getElem?_map,hs]; rfl
  have pair : (x.definers.val.zip x.names.val)[i]? = some (d0,f s) := List.getElem?_zip_eq_some.mpr ⟨hd0,ht⟩
  have value : d.val = if hides d0.val (f s) then Std.Usize.max else d0.val := by
    have := congrArg (·[i]?) are
    simp only [List.getElem?_map,hd,Option.map_some,shown,pair,Option.some.injEq] at this
    exact this
  rw [each i d0 s hd0 hs,value,hidden]
  cases p : provided r s ((z[d0.val]?).elim 0 (·.position)) with
  | true => simp
  | false =>
    have : d0.val < z.length := definer_able (start := r) (e := e) (i := i) (by rw [each i d0 s hd0 hs,p]; rfl)
    simp; omega

/-! ## No object follows an archive -/

variable {D F L I : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I} {call : core.ops.function.Fn F Std.Usize D}
  {tell : core.ops.function.FnMut L (Std.Usize × Option Std.Usize) Unit}

/-- **What the driver passes to `extract`.** `e` are the objects and `z` the archive members, `roots` the names that the command asks for. -/
structure Passes (many : core.iter.traits.collect.IntoIterator D Std.Usize I) (call : core.ops.function.Fn F Std.Usize D) (f : String → T) (x : bald_macho_archive_numbers.table.Numbered T)
    (e z : List Candidate) (hides : Nat → T → Bool) (roots : List String) (input : Inputs) (g : F) (eager wanted : List Std.Usize) : Prop where
  undefined : input.undefined.val.map (fun v => v.val.map (·.val)) = z.map fun c => numbers x.names.val (asks f c)
  definers : input.definers.val.map (·.val) = shown hides x
  forced : input.forced.val = []
  defined : ∀ m : Std.Usize, m.val < z.length → ∃ t it ids, call.call g m = ok t ∧ many.into_iter t = ok it ∧ Reads many.iteratorInst.next it ids ∧
    some (ids.map (·.val)) = (z[m.val]?).map fun c => numbers x.names.val (defs f c)
  eager : eager.map (·.val) = e.flatMap fun c => numbers x.names.val (defs f c)
  roots : wanted.map (·.val) = numbers x.names.val (roots.map f) ++ e.flatMap fun c => numbers x.names.val (asks f c)

theorem row_is (inj : Function.Injective f) (same : MachoNameWorld.Reads f members z) (fits : Fits n some_ H (definitions members) x) {m : Nat} {c : Candidate} (h : z[m]? = some c) :
    numbers x.names.val (asks f c) = (setting r e z).w.refers m ∧ numbers x.names.val (defs f c) = (setting r e z).w.defines m := by
  constructor
  · rw [asks_are (r := r) (e := e) inj same fits]
    change _ = (file e z m).summary.demands.toList.filterMap _
    rw [file_member h]; rfl
  · rw [defs_are (r := r) (e := e) inj same fits]
    change _ = (file e z m).summary.offers.toList.filterMap _
    rw [file_member h]; rfl

/-- **The members that Bald loads are those of the Lean linker, by what the driver passes.** -/
theorem driver_is (inj : Function.Injective f) (same : MachoNameWorld.Reads f members z) (fits : Fits n some_ H (definitions members) x) (fine : z.length < Std.Usize.max)
    {start r : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} (idle : start.Idle pools roots rules) (line : rules.byPlace = false)
    (split : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = e ++ z) (he : ∀ c ∈ e, c.always = true) (hz : ∀ c ∈ z, c.always = false)
    (sorted : (offers z).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[]) (linked : Resolved.run start pools roots rules = .ok r)
    {hides : Nat → T → Bool} (hidden : Hides f start z hides)
    {E R I1 I2 : Type} {first : core.iter.traits.collect.IntoIterator E Std.Usize I1} {asked : core.iter.traits.collect.IntoIterator R Std.Usize I2}
    {input : Inputs} {eager : E} {wanted : R} {g : F} {l : L} (tells : ∀ l a, ∃ l', tell.call_mut l a = ok ((),l'))
    {it1 : I1} {eager_ : List Std.Usize} (into1 : first.into_iter eager = ok it1) (read1 : Reads first.iteratorInst.next it1 eager_)
    {it2 : I2} {roots_ : List Std.Usize} (into2 : asked.into_iter wanted = ok it2) (read2 : Reads asked.iteratorInst.next it2 roots_)
    (passes : Passes many call f x e z hides roots input g eager_ roots_) :
    ∃ v, extract many first asked call tell input eager wanted g l = ok v ∧
      r.files.toList.map some = (e ++ v.val.map fun x => file e z x.member.val).map fun c => c.file.toOption := by
  have size := long inj same fits start e
  have small : ∀ {ids : List Std.Usize} {ns : List Nat}, ids.map (·.val) = ns → (∀ i ∈ ns, i < x.names.val.length) → ∀ i ∈ ids, i.val < (MachoLoadRun.names z).length :=
    fun eq lt i hi => by rw [← size]; exact lt _ (eq ▸ List.mem_map_of_mem hi)
  obtain ⟨count,definers⟩ := definers_shown (r := start) (e := e) inj same fits fine hidden passes.definers
  have given : Given many call tell (setting start e z).w (MachoLoadRun.names z).length z.length input.undefined g := by
    refine ⟨by simpa using congrArg List.length passes.undefined,fun m v hv => ?_,fun m lt => ?_,tells⟩
    · have at_ := congrArg (·[m]?) passes.undefined
      simp only [List.getElem?_map,hv,Option.map_some] at at_
      obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp at_.symm
      refine ⟨by rw [← eq]; exact (row_is (r := start) (e := e) inj same fits hc).1,small eq.symm fun i hi => few hi⟩
    · obtain ⟨t,it,ids,h1,h2,h3,eq⟩ := passes.defined m lt
      obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp eq.symm
      exact ⟨t,it,ids,h1,h2,h3,by rw [← eq]; exact (row_is (r := start) (e := e) inj same fits hc).2,small eq.symm fun i hi => few hi⟩
  refine MachoLoadLink.link_is (rules := { rules with overrides := false }) rfl line split he hz sorted new none_ (idle.plain linked) given passes.forced count definers into1 read1 (small passes.eager fun i hi => ?_) (fun i => ?_)
    into2 read2 (small passes.roots fun i hi => ?_) (fun i => ?_)
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hi; exact few h
  · rw [passes.eager,others_define (r := start) inj same fits]
  · rcases List.mem_append.mp hi with h | h
    · exact few h
    · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h; exact few h
  · rw [passes.roots,others_refer (r := start) inj same fits,roots_are (r := start) (e := e) inj same fits,List.mem_append]

/-! ## Any command line -/

/-- **What the driver passes to `ordered::extract`.** `all` are the files in the order of the command. Archive members come first in the lists. -/
structure PassesLine (f : String → T) (x : bald_macho_archive_numbers.table.Numbered T) (all : List Candidate) (hides : Nat → T → Bool) (roots : List String) (line : ordered.Line)
    (wanted : Slice Std.Usize) : Prop where
  defined : line.defined.val.map (fun v => v.val.map (·.val)) = (MachoLoadMixed.members all ++ MachoLoadMixed.objects all).map fun c => numbers x.names.val (defs f c)
  undefined : line.undefined.val.map (fun v => v.val.map (·.val)) = (MachoLoadMixed.members all ++ MachoLoadMixed.objects all).map fun c => numbers x.names.val (asks f c)
  definers : line.definers.val.map (·.val) = shown hides x
  order : line.order.val.map (·.val) = MachoLoadMixed.order all 0 (MachoLoadMixed.members all).length
  eager : line.eager.val = List.replicate (MachoLoadMixed.members all).length false ++ List.replicate (MachoLoadMixed.objects all).length true
  roots : wanted.val.map (·.val) = numbers x.names.val (roots.map f)

theorem driver_line {all : List Candidate} (inj : Function.Injective f) (same : MachoNameWorld.Reads f members (MachoLoadMixed.members all)) (fits : Fits n some_ H (definitions members) x)
    (fine : (MachoLoadMixed.members all).length < Std.Usize.max)
    {start r : Resolved} {pools : List (List Candidate)} {roots : List String} {rules : Rules} (idle : start.Idle pools roots rules) (line_ : rules.byPlace = true)
    (is : pools.flatten.zipIdx.map (fun (c,place) => { c with place }) = all)
    (sorted : (offers (MachoLoadMixed.members all)).Pairwise fun a b => a.2.2 ≤ b.2.2) (new : start.table = {}) (none_ : start.files = #[])
    (linked : Resolved.run start pools roots rules = .ok r) {hides : Nat → T → Bool} (hidden : Hides f start (MachoLoadMixed.members all) hides)
    {line : ordered.Line} {wanted : Slice Std.Usize} {l : L} (tells : ∀ l a, ∃ l', tell.call_mut l a = ok ((),l')) (passes : PassesLine f x all hides roots line wanted) :
    ∃ (v : alloc.vec.Vec Std.Usize) (l' : List Nat), ordered.extract tell line wanted l = ok v ∧ l'.Perm (v.val.map (·.val)) ∧
      (l'.Pairwise fun a b => (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) a).place ≤ (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) b).place) ∧
      r.files.toList.map some = l'.map fun m => (file (MachoLoadMixed.objects all) (MachoLoadMixed.members all) m).file.toOption := by
  let e := MachoLoadMixed.objects all
  let z := MachoLoadMixed.members all
  have size := long inj same fits start e
  have small : ∀ {ids : List Std.Usize} {ns : List Nat}, ids.map (·.val) = ns → (∀ i ∈ ns, i < x.names.val.length) → ∀ i ∈ ids, i.val < (MachoLoadRun.names z).length :=
    fun eq lt i hi => by rw [← size]; exact lt _ (eq ▸ List.mem_map_of_mem hi)
  obtain ⟨count,definers⟩ := definers_shown (r := start) (e := e) inj same fits fine hidden passes.definers
  have file_ : ∀ {m : Nat} {c : Candidate}, (z ++ e)[m]? = some c → file e z m = c := fun h => by unfold file; rw [h]; rfl
  refine MachoLoadLink.mixed_is (rules := { rules with overrides := false }) rfl line_ is sorted new none_ (idle.plain linked) ⟨by simpa using congrArg List.length passes.defined,by simpa using congrArg List.length passes.undefined,
    by rw [passes.eager]; simp,count,fun m v hv => ?_,fun m v hv => ?_,definers,fun i m h => ?_,tells⟩ passes.order passes.eager (small passes.roots fun i hi => few hi) (fun i => ?_)
  · have at_ := congrArg (·[m]?) passes.defined
    simp only [List.getElem?_map,hv,Option.map_some] at at_
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp at_.symm
    refine ⟨?_,small eq.symm fun i hi => few hi⟩
    rw [← eq,defs_are (r := start) (e := e) inj same fits]
    change _ = (file e z m).summary.offers.toList.filterMap _
    rw [file_ hc]; rfl
  · have at_ := congrArg (·[m]?) passes.undefined
    simp only [List.getElem?_map,hv,Option.map_some] at at_
    obtain ⟨c,hc,eq⟩ := Option.map_eq_some_iff.mp at_.symm
    refine ⟨?_,small eq.symm fun i hi => few hi⟩
    rw [← eq,asks_are (r := start) (e := e) inj same fits]
    change _ = (file e z m).summary.demands.toList.filterMap _
    rw [file_ hc]; rfl
  · have := definer_able h; rw [List.length_append]; exact Nat.lt_add_right _ this
  · rw [passes.roots,roots_are (r := start) (e := e) inj same fits]

#print axioms driver_is
#print axioms driver_line
end MachoNameDriver
