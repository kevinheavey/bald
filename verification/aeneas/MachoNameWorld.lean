import MachoNameNumbers
import MachoLoadRun

/-! The names, definers and definitions that Bald numbers are those of the world in which archive members are loaded (`MachoLoadRun.setting`). -/
open Aeneas Aeneas.Std Result
open MachoLink (Candidate Resolved)
open MachoLoadRun MachoNameTable MachoNameNumbers
namespace MachoNameWorld

variable {T : Type} [DecidableEq T] {f : String → T}

theorem firsts_map (inj : Function.Injective f) : ∀ (ns seen : List String), firsts (seen.map f) (ns.map f) = (firsts seen ns).map f
  | [], _ => rfl
  | n :: ns, seen => by
    have := firsts_map inj ns (seen ++ [n])
    simp only [List.map_append,List.map_singleton] at this
    simp only [List.map_cons,firsts,List.mem_map_of_injective inj]
    split
    · exact firsts_map inj ns seen
    · simp [this]

theorem idx_map (inj : Function.Injective f) (n : String) : ∀ l : List String, (l.map f).idxOf? (f n) = l.idxOf? n
  | [] => rfl
  | a :: l => by simp [List.idxOf?_cons,idx_map inj n l,inj.eq_iff]

/-- What each member defines, as Bald reads it from the member. -/
def Reads (f : String → T) (members : List (Slice T)) (z : List Candidate) : Prop :=
  members.map (·.val) = z.map fun c => c.summary.offers.toList.map fun o => f o.name

omit [DecidableEq T] in
theorem definitions_are {members : List (Slice T)} {z : List Candidate} (same : Reads f members z) :
    definitions members = (offers z).map fun x => (x.2.1,f x.1) := by
  unfold definitions offers
  unfold Reads at same
  generalize 0 = k
  induction members generalizing z k with
  | nil => cases z <;> simp at same ⊢
  | cons s members ih =>
    cases z with
    | nil => simp at same
    | cons c z =>
      simp only [List.map_cons,List.cons.injEq] at same
      simp only [List.zipIdx_cons,List.flatMap_cons,List.map_append,ih same.2 (k+1),same.1,List.map_map]
      rfl

variable {H : T → Nat} {members : List (Slice T)} {e z : List Candidate} {r : Resolved} {n : Nat} {some_ : 0 < n}
  {x : bald_macho_archive_numbers.table.Numbered T}

/-- **The numbers that Bald gives to names are those of the world.** -/
theorem names_are (inj : Function.Injective f) (same : Reads f members z) (h : Fits n some_ H (definitions members) x) :
    x.names.val = (names z).map f ∧ ∀ s, x.names.val.idxOf? (f s) = (setting r e z).number s := by
  have : x.names.val = (names z).map f := by
    rw [h.names,definitions_are same,List.map_map,names,← firsts_map inj]; simp [Function.comp_def]
  exact ⟨this,fun s => by rw [this,idx_map inj]; rfl⟩

/-- **So are the first definers,** before those are left out that a library hides. -/
theorem definers_are (inj : Function.Injective f) (same : Reads f members z) (h : Fits n some_ H (definitions members) x) :
    x.definers.val.length = (names z).length ∧ ∀ i d s, x.definers.val[i]? = some d → (names z)[i]? = some s →
      (setting r e z).w.definer i = if provided r s ((z[d.val]?).elim 0 (·.position)) then none else some d.val := by
  have eq := h.definers
  rw [(names_are (r := r) (e := e) inj same h).1,definitions_are same,List.map_map] at eq
  refine ⟨by simpa using congrArg List.length eq,fun i d s di si => ?_⟩
  have at_ : (x.definers.val.map (·.val))[i]? = some d.val := by simp [di]
  rw [eq] at at_
  simp only [List.getElem?_map,si,Option.map_some,Function.comp_apply,Option.some.injEq] at at_
  have there : s ∈ (offers z).map (·.1) := by
    have := (mem_firsts (n := s) ((offers z).map (·.1)) []).mp (by simpa [names] using List.mem_of_getElem? si)
    simpa using this
  obtain ⟨y,found⟩ : ∃ y, (offers z).find? (·.1 == s) = some y := by
    apply Option.isSome_iff_exists.mp
    obtain ⟨y,m,e⟩ := List.mem_map.mp there
    exact List.find?_isSome.mpr ⟨y,m,by simpa using e⟩
  have found' : ((offers z).map fun x => (x.2.1,f x.1)).find? (·.2 == f s) = some (y.2.1,f y.1) := by
    rw [List.find?_map]
    have : ((fun p : Nat × T => p.2 == f s) ∘ fun x : String × Nat × Nat => (x.2.1,f x.1)) = fun x => x.1 == s := by
      funext y; by_cases c : y.1 = s <;> simp [c,inj.eq_iff]
    rw [this,found]; rfl
  rw [found'] at at_
  simp only [Option.map_some,Option.getD_some] at at_
  have place : (z[y.2.1]?).elim 0 (·.position) = y.2.2 := by
    have := List.mem_of_find?_eq_some found
    simp only [offers,List.mem_flatMap,List.mem_map] at this
    obtain ⟨⟨c,m⟩,mem,o,_,rfl⟩ := this
    rw [List.mk_mem_zipIdx_iff_getElem?] at mem
    simp [mem]
  simp only [setting,si,Option.bind_some,found,← at_,place]

/-- **And so is what each member defines.** `row` are its numbers, which `Defined::of` returns. -/
theorem defines_are (inj : Function.Injective f) (same : Reads f members z) (h : Fits n some_ H (definitions members) x) {m : Nat} {s : Slice T} (at_ : members[m]? = some s) :
    (setting r e z).w.defines m = s.val.map fun t => x.names.val.idxOf t := by
  have at' : (z.map fun c => c.summary.offers.toList.map fun o => f o.name)[m]? = some s.val := by
    rw [← (show members.map (·.val) = _ from same)]; simp [at_]
  rw [List.getElem?_map,Option.map_eq_some_iff] at at'
  obtain ⟨c,zc,cs⟩ := at'
  have inside : ∀ o ∈ c.summary.offers.toList, o.name ∈ names z := by
    intro o m'
    have := (mem_firsts (n := o.name) ((offers z).map (·.1)) []).mpr (.inr (List.mem_map.mpr ⟨(o.name,m,c.position),by
      simp only [offers,List.mem_flatMap,List.mem_map]
      exact ⟨(c,m),List.mk_mem_zipIdx_iff_getElem?.mpr zc,o,m',rfl⟩,rfl⟩))
    simpa [names] using this
  change ((file e z m).summary.offers.toList.filterMap fun o => (names z).idxOf? o.name) = _
  rw [file_member zc,← cs,List.map_map,(names_are (r := r) (e := e) inj same h).1]
  generalize c.summary.offers.toList = l at inside
  induction l with
  | nil => rfl
  | cons o l ih =>
    have there : f o.name ∈ (names z).map f := List.mem_map_of_mem (inside o (by simp))
    have : (names z).idxOf? o.name = some (((names z).map f).idxOf (f o.name)) := by
      rw [← idx_map inj]
      obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (show (((names z).map f).idxOf? (f o.name)).isSome by simpa using there)
      rw [e]; congr 1
      obtain ⟨lt,eq,_⟩ := List.idxOf?_eq_some_iff.mp e
      have nodup : ((names z).map f).Nodup := by
        rw [List.nodup_map_iff inj]; have := firsts_nodup ((offers z).map (·.1)) [] .nil; simpa [names] using this
      rw [← eq]; exact (nodup.idxOf_getElem i lt).symm
    rw [List.filterMap_cons,this]
    simp [ih fun o m => inside o (by simp [m])]

#print axioms names_are
#print axioms definers_are
#print axioms defines_are
end MachoNameWorld
