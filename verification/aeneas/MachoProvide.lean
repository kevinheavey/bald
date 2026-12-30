import MachoDylibPlan
import MachoLinkProvided
import Mathlib.Logic.Function.Basic

/-! Bald takes a name from the library that the Lean linker takes it from. -/
open Aeneas Aeneas.Std Result bald_macho_dylib_plan
open MachoLink (Offered)
namespace MachoProvide
set_option linter.unusedSimpArgs false

variable {κ P L : Type} [DecidableEq κ]

/-- What `offer` relies on. `lib w` has the library of each name in state `w`, and `weak w` the marked names. -/
structure Keeps (inst : provide.Providers P κ L) (lib : P → κ → Option L) (weak : P → κ → Bool) : Prop where
  has : ∀ w n, ∃ w', inst.has w n = ok ((lib w n).isSome,w') ∧ lib w' = lib w ∧ weak w' = weak w
  set : ∀ w n (l : L), ∃ w', inst.set w n l = ok w' ∧ lib w' = Function.update (lib w) n (some l) ∧ weak w' = weak w
  mark : ∀ w n, ∃ w', inst.mark w n = ok w' ∧ lib w' = lib w ∧ weak w' = Function.update (weak w) n true
  marked : ∀ w n, inst.is_marked w n = ok (weak w n)
  unmark : ∀ w n, ∃ w', inst.unmark w n = ok (weak w n,w') ∧ lib w' = lib w ∧ weak w' = Function.update (weak w) n false

/-- The library of a name, and whether it has it weak. -/
def choice (lib : P → κ → Option L) (weak : P → κ → Bool) (w : P) (n : κ) : Option (L × Bool) := (lib w n).map (·,weak w n)

/-- One more library. -/
def next (known : Option (L × Bool)) (new : L × Bool) : L × Bool :=
  match known with
  | some old => if old.2 && !new.2 then new else old
  | none => new

variable {inst : provide.Providers P κ L} {lib : P → κ → Option L} {weak : P → κ → Bool}

/-- Only names that some library has are marked. -/
def Tidy (lib : P → κ → Option L) (weak : P → κ → Bool) (w : P) : Prop := ∀ n, lib w n = none → weak w n = false

/-- **One export.** -/
theorem offer_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) {w : P} (tidy : Tidy lib weak w) (n : κ) (l : L) (b : Bool) :
    ∃ w', provide.offer copy inst w n l b = ok w' ∧ Tidy lib weak w' ∧ choice lib weak w' = Function.update (choice lib weak w) n (some (next (choice lib weak w n) (l,b))) := by
  obtain ⟨w1,has,l1,k1⟩ := keeps.has w n
  cases h : lib w n with
  | none =>
    obtain ⟨w2,set,l2,k2⟩ := keeps.set w1 n l
    have free := tidy n h
    cases b with
    | false =>
      refine ⟨w2,by simp only [provide.offer,has,h,Option.isSome_none,bind_ok,uncurry,Bool.false_eq_true,ite_false,set],fun m hm => ?_,?_⟩
      · rw [k2,k1]; rw [l2,l1] at hm
        by_cases c : m = n
        · subst c; exact free
        · exact tidy m (by simpa [c] using hm)
      · funext m
        by_cases c : m = n
        · subst c; simp [choice,l2,l1,k2,k1,h,free,next]
        · simp [choice,l2,l1,k2,k1,c]
    | true =>
      obtain ⟨w3,mark,l3,k3⟩ := keeps.mark w2 n
      refine ⟨w3,by simp only [provide.offer,has,h,Option.isSome_none,bind_ok,uncurry,Bool.false_eq_true,ite_false,ite_true,set,mark],fun m hm => ?_,?_⟩
      · rw [l3,l2,l1] at hm
        by_cases c : m = n
        · subst c; simp at hm
        · rw [k3,k2,k1]; simpa [c] using tidy m (by simpa [c] using hm)
      · funext m
        by_cases c : m = n
        · subst c; simp [choice,l3,l2,l1,k3,h,next]
        · simp [choice,l3,l2,l1,k3,k2,k1,c]
  | some old =>
    cases b with
    | true =>
      refine ⟨w1,by simp only [provide.offer,has,h,Option.isSome_some,bind_ok,uncurry,ite_true],fun m hm => by rw [k1]; exact tidy m (l1 ▸ hm),?_⟩
      funext m
      by_cases c : m = n
      · subst c; simp [choice,l1,k1,h,next]
      · simp [choice,l1,k1,c]
    | false =>
      obtain ⟨w2,unmark,l2,k2⟩ := keeps.unmark w1 n
      rw [k1] at unmark
      cases was : weak w n with
      | false =>
        rw [was] at unmark
        refine ⟨w2,by simp only [provide.offer,has,h,Option.isSome_some,bind_ok,uncurry,ite_true,Bool.false_eq_true,ite_false,unmark],fun m hm => ?_,?_⟩
        · rw [k2,k1]
          by_cases c : m = n
          · subst c; simp
          · simpa [c] using tidy m (by rw [l2,l1] at hm; exact hm)
        · funext m
          by_cases c : m = n
          · subst c; simp [choice,l2,l1,k2,h,was,next]
          · simp [choice,l2,l1,k2,k1,c]
      | true =>
        rw [was] at unmark
        obtain ⟨w3,set,l3,k3⟩ := keeps.set w2 n l
        refine ⟨w3,by simp only [provide.offer,has,h,Option.isSome_some,bind_ok,uncurry,ite_true,Bool.false_eq_true,ite_false,unmark,set],fun m hm => ?_,?_⟩
        · rw [k3,k2,k1]
          by_cases c : m = n
          · subst c; simp
          · rw [l3,l2,l1] at hm; simpa [c] using tidy m (by simpa [c] using hm)
        · funext m
          by_cases c : m = n
          · subst c; simp [choice,l3,k3,k2,h,was,next]
          · simp [choice,l3,l2,l1,k3,k2,k1,c]

/-- All exports, library after library. -/
def rest (known : Option (L × Bool)) (es : List (L × Bool)) : Option (L × Bool) := es.foldl (fun k e => some (next k e)) known

theorem offers_are (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) : ∀ (es : List (κ × L × Bool)) {w : P}, Tidy lib weak w →
    ∃ w', es.foldlM (fun w e => provide.offer copy inst w e.1 e.2.1 e.2.2) w = ok w' ∧ Tidy lib weak w' ∧
      ∀ n, choice lib weak w' n = rest (choice lib weak w n) ((es.filter (·.1 == n)).map fun e => (e.2.1,e.2.2))
  | [], w, tidy => ⟨w,rfl,tidy,fun _ => rfl⟩
  | e :: es, w, tidy => by
    obtain ⟨w1,one,tidy1,now⟩ := offer_is copy keeps tidy e.1 e.2.1 e.2.2
    obtain ⟨w2,all,tidy2,are⟩ := offers_are copy keeps es tidy1
    refine ⟨w2,by rw [List.foldlM_cons,one,bind_tc_ok]; exact all,tidy2,fun n => ?_⟩
    rw [are,now]
    by_cases c : e.1 = n
    · subst c; simp [rest]
    · simp [c,Function.update_of_ne (Ne.symm c)]

/-- What Bald has for this provider, and whether it has the name weak. `code` gives Bald's number of a library or a loader. -/
def plain (code : MachoLink.Origin → L) (e : Offered) : L × Bool := (code e.provider.origin,e.provider.weak)

omit [DecidableEq κ] in
theorem rest_same (code : MachoLink.Origin → L) : ∀ (es : List Offered) (k : Option Offered), (MachoLink.provided k es).map (plain code) = rest (k.map (plain code)) (es.map (plain code))
  | [], _ => rfl
  | e :: es, k => by
    refine (rest_same code es _).trans ?_
    cases k with
    | none => rfl
    | some old =>
      change rest (some (plain code (MachoLink.Inputs.provide (some old) e))) _ = rest (some (next (some (plain code old)) (plain code e))) _
      congr 2
      simp only [MachoLink.Inputs.provide,next]
      split <;> rename_i h
      · rw [ite_eq_left (by exact h)]
      · rw [ite_eq_right (by exact h)]

/-- **Bald takes each name from the library that the Lean linker takes it from**, if it goes through the same exports in the same order (`same`). `id` is Bald's number of a name. -/
theorem library_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) {x : MachoLink.Inputs} {id : String → κ} (inj : Function.Injective id) {code : MachoLink.Origin → L}
    {es : List (κ × L × Bool)} (same : es = x.exports.map fun e => (id e.1,plain code e.2)) {w : P} (empty : ∀ n, lib w n = none) (clear : ∀ n, weak w n = false) :
    ∃ w', es.foldlM (fun w e => provide.offer copy inst w e.1 e.2.1 e.2.2) w = ok w' ∧
      ∀ n, choice lib weak w' (id n) = ((x.offered [])[n]?).map (plain code) := by
  obtain ⟨w',run,_,are⟩ := offers_are copy keeps es (w := w) fun n _ => clear n
  refine ⟨w',run,fun n => ?_⟩
  rw [are,MachoLink.offered_is,rest_same]
  have none_ : choice lib weak w (id n) = none := by simp [choice,empty]
  rw [none_,show (Std.HashMap.ofList ([] : List (String × Offered)))[n]? = none by simp,same,List.filter_map,List.map_map,List.map_map]
  have called : ((fun a : κ × L × Bool => a.1 == id n) ∘ fun e : String × Offered => (id e.1,plain code e.2)) = fun e => e.1 == n := by
    funext e; by_cases c : e.1 = n <;> simp [c,inj.eq_iff]
  rw [called]; rfl

/-- **The program that loads the image** (`-bundle_loader`) comes before all libraries, but a name that is weak in it comes from a library that has it otherwise. -/
theorem loader_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) (n : κ) (l : L) (b : Bool) (w : P) :
    ∃ w', provide.offer_loader copy inst w n l b = ok w' ∧ (∀ m, m ≠ n → lib w' m = lib w m) ∧ weak w' = weak w ∧
      lib w' n = if b = true ∧ (lib w n).isSome = true ∧ weak w n = false then lib w n else some l := by
  obtain ⟨w1,has,l1,k1⟩ := keeps.has w n
  have go : ∀ v, lib v = lib w → weak v = weak w → ∃ w', inst.set v n l = ok w' ∧ (∀ m, m ≠ n → lib w' m = lib w m) ∧ weak w' = weak w ∧ lib w' n = some l := fun v lv kv => by
    obtain ⟨w',set,l2,k2⟩ := keeps.set v n l
    exact ⟨w',set,fun m h => by rw [l2,Function.update_of_ne h,lv],k2.trans kv,by rw [l2,Function.update_self]⟩
  have mark : inst.is_marked w1 n = ok (weak w n) := by rw [keeps.marked,k1]
  unfold provide.offer_loader
  cases b with
  | false =>
    obtain ⟨w',set,r1,r2,r3⟩ := go w rfl rfl
    exact ⟨w',by simpa using set,r1,r2,by simpa using r3⟩
  | true =>
    cases h : (lib w n).isSome with
    | false =>
      obtain ⟨w',set,r1,r2,r3⟩ := go w1 l1 k1
      refine ⟨w',?_,r1,r2,by simpa using r3⟩
      rw [h] at has
      simp only [has,bind_ok,bind_tc_ok,uncurry,ite_true,Bool.false_eq_true,ite_false]; exact set
    | true =>
      rw [h] at has
      cases m : weak w n with
      | true =>
        obtain ⟨w',set,r1,r2,r3⟩ := go w1 l1 k1
        refine ⟨w',?_,r1,r2,by simpa using r3⟩
        rw [m] at mark
        simp only [has,mark,bind_ok,bind_tc_ok,uncurry,ite_true,Bool.false_eq_true,ite_false]; exact set
      | false =>
        rw [m] at mark
        exact ⟨w1,by simp only [has,mark,bind_ok,bind_tc_ok,uncurry,ite_true,Bool.false_eq_true,ite_false],fun _ _ => by rw [l1],k1,by rw [l1]; simp⟩

/-- **All exports of that program.** It has each name once. -/
theorem loaders_are (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) (l : L) : ∀ (es : List (κ × Bool)) (w : P), (es.map (·.1)).Nodup →
    ∃ w', es.foldlM (fun w e => provide.offer_loader copy inst w e.1 l e.2) w = ok w' ∧ weak w' = weak w ∧
      ∀ n, lib w' n = match es.lookup n with
        | some b => if b = true ∧ (lib w n).isSome = true ∧ weak w n = false then lib w n else some l
        | none => lib w n
  | [], w, _ => ⟨w,rfl,rfl,fun _ => rfl⟩
  | e :: es, w, once => by
    obtain ⟨new,once⟩ := List.nodup_cons.mp once
    obtain ⟨w1,one,others,k1,now⟩ := loader_is copy keeps e.1 l e.2 w
    obtain ⟨w2,all,k2,are⟩ := loaders_are copy keeps l es w1 once
    refine ⟨w2,by rw [List.foldlM_cons,one,bind_tc_ok]; exact all,k2.trans k1,fun n => ?_⟩
    rw [are]
    by_cases c : n = e.1
    · subst c
      have : es.lookup e.1 = none := List.lookup_eq_none_iff.mpr fun p hp => by
        have : p.1 ≠ e.1 := fun q => new (List.mem_map.mpr ⟨p,hp,q⟩)
        simpa using this.symm
      rw [this,now]; simp [List.lookup]
    · have : (n == e.1) = false := by simpa using c
      simp only [List.lookup,this,k1]
      rw [others n c]

/-- **With that program,** each name still comes from where the Lean linker takes it. -/
theorem loaded_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) {x : MachoLink.Inputs} {id : String → κ} (inj : Function.Injective id) {code : MachoLink.Origin → L}
    {w : P} (before : ∀ n, choice lib weak w (id n) = ((x.offered [])[n]?).map (plain code)) {loader : List (String × Offered)} (main : ∀ e ∈ loader, e.2.provider.origin = .main)
    (once : (loader.map (·.1)).Nodup) :
    ∃ w', (loader.map fun e => (id e.1,e.2.provider.weak)).foldlM (fun w e => provide.offer_loader copy inst w e.1 (code .main) e.2) w = ok w' ∧
      ∀ n, lib w' (id n) = ((x.offered loader)[n]?).map fun e => code e.provider.origin := by
  obtain ⟨w',run,_,are⟩ := loaders_are copy keeps (code .main) (loader.map fun e => (id e.1,e.2.provider.weak)) w (by
    rw [List.map_map]
    have : ((·.1) ∘ fun e : String × Offered => (id e.1,e.2.provider.weak)) = id ∘ (·.1) := rfl
    rw [this,← List.map_map]; exact once.map inj)
  refine ⟨w',by rw [← run,List.foldlM_map],fun n => ?_⟩
  have look : ∀ l : List (String × Offered), (l.map fun e => (id e.1,e.2.provider.weak)).lookup (id n) = (l.lookup n).map (·.provider.weak) := by
    intro l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [List.map_cons,List.lookup]
      by_cases c : n = e.1
      · subst c; simp
      · have a : (id n == id e.1) = false := by simpa [inj.eq_iff] using c
        have b : (n == e.1) = false := by simpa using c
        rw [a,b]; exact ih
  have known : (Std.HashMap.ofList loader)[n]? = loader.lookup n := by
    have apart : loader.Pairwise fun a b => (a.1 == b.1) = false := (List.pairwise_map.mp once).imp fun h => by simpa using h
    cases h : loader.lookup n with
    | none =>
      rw [Std.HashMap.getElem?_ofList_of_contains_eq_false]
      have := List.lookup_eq_none_iff.mp h
      rw [Bool.eq_false_iff]; intro c
      obtain ⟨p,hp,e⟩ := List.mem_map.mp (List.contains_iff_mem.mp c)
      have := this p hp; rw [e] at this; simp at this
    | some e =>
      obtain ⟨l1,l2,eq,_⟩ := List.lookup_eq_some_iff.mp h
      exact Std.HashMap.getElem?_ofList_of_mem (k := n) (by simp) apart (by rw [eq]; simp)
  have bald := before n
  rw [MachoLink.offered_is,show (Std.HashMap.ofList ([] : List (String × Offered)))[n]? = none by simp] at bald
  rw [are,look,MachoLink.offered_is,known]
  generalize (x.exports.filter (·.1 == n)).map (·.2) = es at bald ⊢
  have lib_ : lib w (id n) = (MachoLink.provided none es).map fun e => code e.provider.origin := by
    have := congrArg (Option.map (·.1)) bald
    simpa [choice,Option.map_map,Function.comp_def,plain] using this
  have weak_ : ∀ e, MachoLink.provided none es = some e → weak w (id n) = e.provider.weak := fun e h => by
    rw [h] at bald
    obtain ⟨_,_,k⟩ := Option.map_eq_some_iff.mp bald
    exact congrArg (·.2) k
  cases h : loader.lookup n with
  | none => exact lib_
  | some e0 =>
    obtain ⟨l1,l2,eq,_⟩ := List.lookup_eq_some_iff.mp h
    have m0 : e0.provider.origin = .main := main (n,e0) (by rw [eq]; simp)
    simp only [Option.map_some]
    rw [MachoLink.provided_known]
    cases b : e0.provider.weak with
    | false => simp [m0]
    | true =>
      have first := MachoLink.provided_first es
      cases f : es.find? fun e => !e.provider.weak with
      | some e =>
        rw [f] at first
        have strong : e.provider.weak = false := by simpa using List.find?_some f
        rw [lib_,weak_ e first,first]; simp [strong]
      | none =>
        rw [f] at first
        cases t : es.head? with
        | none => rw [lib_,first,t]; simp [m0]
        | some e =>
          rw [t] at first
          have weakly : e.provider.weak = true := by simpa using List.find?_eq_none.mp f e (List.mem_of_head? t)
          rw [weak_ e first]; simp [weakly,m0]

#print axioms offer_is
#print axioms offers_are
#print axioms library_is
#print axioms loader_is
#print axioms loaded_is
end MachoProvide
