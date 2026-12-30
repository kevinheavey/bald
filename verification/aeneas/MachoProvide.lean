import MachoDylibPlan
import MachoLinkProvided
import Mathlib.Logic.Function.Basic

/-! Bald takes a name from the library that the Lean linker takes it from. -/
open Aeneas Aeneas.Std Result bald_macho_dylib_plan
open MachoLink (Offered)
namespace MachoProvide

variable {κ P : Type} [DecidableEq κ]

/-- What `offer` relies on. `lib w` has the library of each name in state `w`, and `weak w` the marked names. -/
structure Keeps (inst : provide.Providers P κ) (lib : P → κ → Option Nat) (weak : P → κ → Bool) : Prop where
  has : ∀ w n, ∃ w', inst.has w n = ok ((lib w n).isSome,w') ∧ lib w' = lib w ∧ weak w' = weak w
  set : ∀ w n (l : Std.Usize), ∃ w', inst.set w n l = ok w' ∧ lib w' = Function.update (lib w) n (some l.val) ∧ weak w' = weak w
  mark : ∀ w n, ∃ w', inst.mark w n = ok w' ∧ lib w' = lib w ∧ weak w' = Function.update (weak w) n true
  unmark : ∀ w n, ∃ w', inst.unmark w n = ok (weak w n,w') ∧ lib w' = lib w ∧ weak w' = Function.update (weak w) n false

/-- The library of a name, and whether it has it weak. -/
def choice (lib : P → κ → Option Nat) (weak : P → κ → Bool) (w : P) (n : κ) : Option (Nat × Bool) := (lib w n).map (·,weak w n)

/-- One more library. -/
def next (known : Option (Nat × Bool)) (new : Nat × Bool) : Nat × Bool :=
  match known with
  | some old => if old.2 && !new.2 then new else old
  | none => new

variable {inst : provide.Providers P κ} {lib : P → κ → Option Nat} {weak : P → κ → Bool}

/-- Only names that some library has are marked. -/
def Tidy (lib : P → κ → Option Nat) (weak : P → κ → Bool) (w : P) : Prop := ∀ n, lib w n = none → weak w n = false

/-- **One export.** -/
theorem offer_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) {w : P} (tidy : Tidy lib weak w) (n : κ) (l : Std.Usize) (b : Bool) :
    ∃ w', provide.offer copy inst w n l b = ok w' ∧ Tidy lib weak w' ∧ choice lib weak w' = Function.update (choice lib weak w) n (some (next (choice lib weak w n) (l.val,b))) := by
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
def rest (known : Option (Nat × Bool)) (es : List (Nat × Bool)) : Option (Nat × Bool) := es.foldl (fun k e => some (next k e)) known

theorem offers_are (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) : ∀ (es : List (κ × Std.Usize × Bool)) {w : P}, Tidy lib weak w →
    ∃ w', es.foldlM (fun w e => provide.offer copy inst w e.1 e.2.1 e.2.2) w = ok w' ∧ Tidy lib weak w' ∧
      ∀ n, choice lib weak w' n = rest (choice lib weak w n) ((es.filter (·.1 == n)).map fun e => (e.2.1.val,e.2.2))
  | [], w, tidy => ⟨w,rfl,tidy,fun _ => rfl⟩
  | e :: es, w, tidy => by
    obtain ⟨w1,one,tidy1,now⟩ := offer_is copy keeps tidy e.1 e.2.1 e.2.2
    obtain ⟨w2,all,tidy2,are⟩ := offers_are copy keeps es tidy1
    refine ⟨w2,by rw [List.foldlM_cons,one,bind_tc_ok]; exact all,tidy2,fun n => ?_⟩
    rw [are,now]
    by_cases c : e.1 = n
    · subst c; simp [rest]
    · simp [c,Function.update_of_ne (Ne.symm c)]

/-- A library of the command, and whether it has the name weak. -/
def plain (e : Offered) : Option (Nat × Bool) := match e.provider.origin with | .library i => some (i,e.provider.weak) | _ => none

theorem rest_same : ∀ (es : List Offered) (es' : List (Nat × Bool)) (k : Option Offered) (k' : Option (Nat × Bool)), es.map plain = es'.map some → k.map plain = k'.map some →
    (MachoLink.provided k es).map plain = (rest k' es').map some
  | [], [], k, k', _, h => h
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | e :: es, e' :: es', k, k', h, h' => by
    simp only [List.map_cons,List.cons.injEq] at h
    have strong : ∀ {a : Offered} {b : Nat × Bool}, plain a = some b → a.provider.weak = b.2 := by
      intro a b h; unfold plain at h; split at h <;> cases h; rfl
    refine rest_same es es' _ _ h.2 ?_
    cases k with
    | none =>
      cases k' with
      | none => simpa [MachoLink.Inputs.provide,next] using h.1
      | some _ => simp at h'
    | some old =>
      cases k' with
      | none => simp at h'
      | some old' =>
        have o : plain old = some old' := by simpa using h'
        simp only [Option.map_some,Option.some.injEq,MachoLink.Inputs.provide,next,strong o,strong h.1]
        split
        · exact h.1
        · exact o

/-- **Bald takes each name from the library that the Lean linker takes it from**, if it goes through the same exports in the same order (`same`). `id` is Bald's number of a
name. The program that loads the image comes before, and is another step. -/
theorem library_is (copy : core.marker.Copy κ) (keeps : Keeps inst lib weak) {x : MachoLink.Inputs} {id : String → κ} (inj : Function.Injective id) {es : List (κ × Std.Usize × Bool)}
    (same : es.map (fun e => (e.1,some (e.2.1.val,e.2.2))) = x.exports.map fun e => (id e.1,plain e.2)) {w : P} (empty : ∀ n, lib w n = none) (clear : ∀ n, weak w n = false) :
    ∃ w', es.foldlM (fun w e => provide.offer copy inst w e.1 e.2.1 e.2.2) w = ok w' ∧
      ∀ n, ((x.offered [])[n]?).map plain = (choice lib weak w' (id n)).map some := by
  obtain ⟨w',run,_,are⟩ := offers_are copy keeps es (w := w) fun n _ => clear n
  refine ⟨w',run,fun n => ?_⟩
  rw [are,MachoLink.offered_is]
  refine rest_same _ _ _ _ ?_ (by simp [choice,empty])
  rw [List.map_map,List.map_map]
  have := congrArg (fun l => (l.filter (·.1 == id n)).map (·.2)) same
  simp only [List.filter_map,List.map_map] at this
  have called : ((fun a : κ × Option (Nat × Bool) => a.1 == id n) ∘ fun e : String × Offered => (id e.1,plain e.2)) = fun e => e.1 == n := by
    funext e; by_cases c : e.1 = n <;> simp [c,inj.eq_iff]
  rw [called] at this
  exact this.symm

#print axioms offer_is
#print axioms offers_are
#print axioms library_is
end MachoProvide
