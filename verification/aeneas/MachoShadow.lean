import MachoDriverSelection
import IteratorStream
import LoopRounds
import MachoLinkProvided
import MachoLoadRun
import Mathlib.Logic.Function.Basic

/-! Bald loads no archive member for a name just when the Lean linker takes the name from a library before the archive. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open MachoLink (Offered)
namespace MachoShadow
set_option linter.unusedSimpArgs false

/-- `t` is the least number in `s`. -/
def Least (t : Option Nat) (s : Nat → Prop) : Prop := (∀ m, t = some m → s m) ∧ ∀ i, s i → ∃ m, t = some m ∧ m ≤ i

/-- The lower one. -/
def lower (t : Option Nat) (i : Nat) : Nat := t.elim i (min i)

variable {κ F I W : Type} [DecidableEq κ]

/-- What `enter` relies on. `first w` has the input of each name in state `w`. -/
def Keeps (inst : shadow.Firsts F κ) (first : F → κ → Option Nat) : Prop :=
  ∀ w n (i : Std.Usize), ∃ w', inst.enter w n i = ok w' ∧ first w' = Function.update (first w) n (some (lower (first w n) i.val))

variable {inst : shadow.Firsts F κ} {first : F → κ → Option Nat} {iter : core.iter.traits.iterator.Iterator I κ} {fn : core.ops.function.Fn W κ Bool}

omit [DecidableEq κ] in
theorem enter_run (copy : core.marker.Copy κ) {w w' : F} {it it' : I} {f : W} {i : Std.Usize}
    (h : shadow.enter_loop.body inst iter fn f i it w = ok (.cont (it',w'))) : shadow.enter copy inst iter fn w it f i = shadow.enter copy inst iter fn w' it' f i := by
  simp only [shadow.enter,shadow.enter_loop]
  rw [loop.eq_def]
  simp only [h,bind_ok]

/-- **An input's exports.** -/
theorem enter_is (copy : core.marker.Copy κ) (keeps : Keeps inst first) {f : W} {weak : κ → Bool} (test : ∀ n, fn.call f n = ok (weak n)) (i : Std.Usize) {ns : List κ} {it : I}
    (read : Reads iter.next it ns) (w : F) :
    ∃ w', shadow.enter copy inst iter fn w it f i = ok w' ∧ ∀ n, first w' n = if n ∈ ns ∧ weak n = false then some (lower (first w n) i.val) else first w n := by
  induction read generalizing w with
  | @nil it j stop =>
    refine ⟨w,?_,fun n => by simp⟩
    simp only [shadow.enter,shadow.enter_loop]
    rw [loop.eq_def]
    simp only [shadow.enter_loop.body,stop,bind_ok,bind_tc_ok,uncurry]
  | @cons it j x xs step _ ih =>
    cases b : weak x with
    | true =>
      obtain ⟨w',run,are⟩ := ih w
      refine ⟨w',(enter_run copy (by simp only [shadow.enter_loop.body,step,test,b,bind_ok,bind_tc_ok,uncurry,ite_true])).trans run,fun n => ?_⟩
      rw [are]
      by_cases c : n = x
      · subst c; simp [b]
      · simp [c]
    | false =>
      obtain ⟨w1,one,now⟩ := keeps w x i
      obtain ⟨w',run,are⟩ := ih w1
      refine ⟨w',(enter_run copy (by simp only [shadow.enter_loop.body,step,test,b,one,bind_ok,bind_tc_ok,uncurry,Bool.false_eq_true,ite_false])).trans run,fun n => ?_⟩
      rw [are,now]
      by_cases c : n = x
      · subst c
        simp only [Function.update_self,b,and_true,List.mem_cons,true_or,ite_true]
        split
        · cases first w n <;> simp [lower]
        · rfl
      · simp [c]

/-- An input: its number, the names that are weak in it, whether there are any, its own exports, and the libraries with the rest of them. Inputs can share those. -/
structure Input (κ : Type) where
  number : Std.Usize
  weak : κ → Bool
  mixed : Bool
  own : List κ
  shared : List Nat

/-- What `first_exporters` does with the shared libraries: those whose names it enters, and the first input for which each was entered. -/
def sift (x : Input κ) (e : Nat → Std.Usize) : List Nat → Result (List Nat × (Nat → Std.Usize))
  | [] => ok ([],e)
  | l :: ls => do
    let (new,v) ← shadow.again (e l) x.mixed x.number
    let (ks,e) ← sift x (Function.update e l v) ls
    ok (if new then l :: ks else ks,e)

omit [DecidableEq κ] in
theorem sift_is (x : Input κ) : ∀ (ls : List Nat) (e : Nat → Std.Usize), ∃ ks e', sift x e ls = ok (ks,e') ∧ (∀ l ∈ ks, l ∈ ls) ∧
    (∀ l ∈ ls, l ∈ ks ∨ x.mixed = false ∧ (e l).val ≤ x.number.val) ∧ ∀ l, e' l = e l ∨ l ∈ ks ∧ x.mixed = false ∧ e' l = x.number
  | [], e => ⟨[],e,rfl,fun _ h => h,fun _ h => (by cases h),fun _ => .inl rfl⟩
  | a :: ls, e => by
    obtain ⟨new,v,run,eq⟩ : ∃ new v, shadow.again (e a) x.mixed x.number = ok (new,v) ∧
        (new = true ∧ (v = e a ∨ x.mixed = false ∧ v = x.number) ∨ new = false ∧ v = e a ∧ x.mixed = false ∧ (e a).val ≤ x.number.val) := by
      unfold shadow.again
      cases m : x.mixed with
      | true => exact ⟨_,_,rfl,.inl ⟨rfl,.inl rfl⟩⟩
      | false =>
        by_cases lt : x.number < e a
        · refine ⟨true,x.number,by simp [lt],.inl ⟨rfl,.inr ⟨rfl,rfl⟩⟩⟩
        · refine ⟨false,e a,by simp [lt],.inr ⟨rfl,rfl,rfl,by scalar_tac⟩⟩
    obtain ⟨ks,e',rest,sub,all,are⟩ := sift_is x ls (Function.update e a v)
    refine ⟨if new then a :: ks else ks,e',by simp only [sift,run,rest,bind_ok,bind_tc_ok,uncurry],fun l h => ?_,fun l h => ?_,fun l => ?_⟩
    · split at h
      · rcases List.mem_cons.mp h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (sub l h)
      · exact List.mem_cons_of_mem _ (sub l h)
    · by_cases c : l = a
      · subst c
        rcases eq with ⟨rfl,_⟩ | ⟨_,_,m,le⟩
        · exact .inl (by simp)
        · exact .inr ⟨m,le⟩
      · have mem : l ∈ ls := (List.mem_cons.mp h).resolve_left c
        rcases all l mem with h | h
        · left; split
          · exact List.mem_cons_of_mem _ h
          · exact h
        · rw [Function.update_of_ne c] at h; exact .inr h
    · have grow : l ∈ ks → l ∈ (if new = true then a :: ks else ks) := fun h => by
        split
        · exact List.mem_cons_of_mem _ h
        · exact h
      rcases are l with h | ⟨h,m,n⟩
      · by_cases c : l = a
        · subst c
          rw [h,Function.update_self]
          rcases eq with ⟨rfl,rfl | ⟨m,rfl⟩⟩ | ⟨_,rfl,_⟩
          · exact .inl rfl
          · exact .inr ⟨by simp,m,rfl⟩
          · exact .inl rfl
        · rw [h,Function.update_of_ne c]; exact .inl rfl
      · exact .inr ⟨grow h,m,n⟩

/-- `first_exporters`. `names` has the exports of the shared libraries. `iter_` goes through a list, and `test` asks whether a name is weak. -/
def run (copy : core.marker.Copy κ) (inst : shadow.Firsts F κ) (iter : core.iter.traits.iterator.Iterator I κ) (fn : core.ops.function.Fn W κ Bool) (iter_ : List κ → I)
    (test : (κ → Bool) → W) (names : Nat → List κ) : List (Input κ) → F × (Nat → Std.Usize) → Result F
  | [], (w,_) => ok w
  | x :: xs, (w,e) => do
    let (ks,e) ← sift x e x.shared
    let w ← shadow.enter copy inst iter fn w (iter_ (x.own ++ ks.flatMap names)) (test x.weak) x.number
    run copy inst iter fn iter_ test names xs (w,e)

/-- The inputs that export a name other than weakly. -/
def Exports (names : Nat → List κ) (xs : List (Input κ)) (n : κ) (i : Nat) : Prop :=
  ∃ x ∈ xs, x.number.val = i ∧ x.weak n = false ∧ n ∈ x.own ++ x.shared.flatMap names

theorem run_from (copy : core.marker.Copy κ) (keeps : Keeps inst first) {iter_ : List κ → I} (reads : ∀ l, Reads iter.next (iter_ l) l) {test : (κ → Bool) → W}
    (tests : ∀ p n, fn.call (test p) n = ok (p n)) {names : Nat → List κ} : ∀ (xs done : List (Input κ)) (w : F) (e : Nat → Std.Usize), (∀ x ∈ xs, x.mixed = false → ∀ n, x.weak n = false) →
    (∀ n, Least (first w n) (Exports names done n)) → (∀ l, (e l).val < Std.Usize.max → ∀ n ∈ names l, ∃ m, first w n = some m ∧ m ≤ (e l).val) →
    (∀ x ∈ xs, x.number.val < Std.Usize.max) →
    ∃ w', run copy inst iter fn iter_ test names xs (w,e) = ok w' ∧ ∀ n, Least (first w' n) (Exports names (done ++ xs) n)
  | [], done, w, e, _, least, _, _ => ⟨w,rfl,by simpa using least⟩
  | x :: xs, done, w, e, honest, least, entered, small => by
    obtain ⟨ks,e',sifted,sub,all,are⟩ := sift_is x x.shared e
    obtain ⟨w1,one,now⟩ := enter_is copy keeps (tests x.weak) x.number (reads (x.own ++ ks.flatMap names)) w
    have plain := honest x (by simp)
    have low := small x (by simp)
    have down : ∀ n m, first w n = some m → ∃ m', first w1 n = some m' ∧ m' ≤ m := fun n m h => by
      rw [now,h]; split
      · exact ⟨_,rfl,by simp [lower]⟩
      · exact ⟨m,rfl,le_refl _⟩
    suffices h : (∀ n, Least (first w1 n) (Exports names (done ++ [x]) n)) ∧ ∀ l, (e' l).val < Std.Usize.max → ∀ n ∈ names l, ∃ m, first w1 n = some m ∧ m ≤ (e' l).val by
      obtain ⟨w',rest,fine⟩ := run_from copy keeps reads tests xs (done ++ [x]) w1 e' (fun y h => honest y (List.mem_cons_of_mem _ h)) h.1 h.2
        fun y h => small y (List.mem_cons_of_mem _ h)
      exact ⟨w',by simp only [run,sifted,one,bind_ok,bind_tc_ok,uncurry]; exact rest,by simpa using fine⟩
    refine ⟨fun n => ?_,fun l lt n mem => ?_⟩
    · obtain ⟨from_,below⟩ := least n
      have old : ∀ i, Exports names done n i → Exports names (done ++ [x]) n i := fun i ⟨y,h,r⟩ => ⟨y,List.mem_append_left _ h,r⟩
      constructor
      · intro m h
        rw [now] at h
        split at h
        · rename_i c
          have mine : Exports names (done ++ [x]) n x.number.val := by
            refine ⟨x,by simp,rfl,c.2,?_⟩
            rcases List.mem_append.mp c.1 with h | h
            · exact List.mem_append_left _ h
            · obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
              exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,sub l hl,h⟩)
          cases f : first w n with
          | none => rw [f] at h; cases h; exact mine
          | some k =>
            rw [f] at h; cases h
            change Exports names (done ++ [x]) n (min x.number.val k)
            rcases Nat.le_total x.number.val k with le | le
            · rw [Nat.min_eq_left le]; exact mine
            · rw [Nat.min_eq_right le]; exact old k (from_ k f)
        · exact old m (from_ m h)
      · rintro i ⟨y,hy,rfl,strong,mem⟩
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨m,f,le⟩ := below _ ⟨y,hy,rfl,strong,mem⟩
          obtain ⟨m',f',le'⟩ := down n m f
          exact ⟨m',f',le_trans le' le⟩
        · obtain rfl := List.mem_singleton.mp hy
          by_cases c : n ∈ y.own ++ ks.flatMap names
          · refine ⟨_,by rw [now,ite_eq_left ⟨c,strong⟩],?_⟩
            cases first w n <;> simp [lower]
          · rcases List.mem_append.mp mem with h | h
            · exact absurd (List.mem_append_left _ h) c
            · obtain ⟨l,hl,h⟩ := List.mem_flatMap.mp h
              rcases all l hl with k | ⟨_,le⟩
              · exact absurd (List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,k,h⟩)) c
              · obtain ⟨m,f,le'⟩ := entered l (by omega) n h
                obtain ⟨m',f',le''⟩ := down n m f
                exact ⟨m',f',by omega⟩
    · rcases are l with h | ⟨k,m,h⟩
      · rw [h] at lt ⊢
        obtain ⟨m,f,le⟩ := entered l lt n mem
        obtain ⟨m',f',le'⟩ := down n m f
        exact ⟨m',f',le_trans le' le⟩
      · refine ⟨_,by rw [now,ite_eq_left ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨l,k,mem⟩),plain m n⟩],?_⟩
        rw [h]
        cases first w n <;> simp [lower]

/-- **The first library that exports each name** other than weakly, although Bald goes only once through what inputs share. -/
theorem firsts_are (copy : core.marker.Copy κ) (keeps : Keeps inst first) {iter_ : List κ → I} (reads : ∀ l, Reads iter.next (iter_ l) l) {test : (κ → Bool) → W}
    (tests : ∀ p n, fn.call (test p) n = ok (p n)) {names : Nat → List κ} (xs : List (Input κ)) {w : F} (empty : ∀ n, first w n = none)
    (honest : ∀ x ∈ xs, x.mixed = false → ∀ n, x.weak n = false) (small : ∀ x ∈ xs, x.number.val < Std.Usize.max) :
    ∃ w', run copy inst iter fn iter_ test names xs (w,fun _ => core.num.Usize.MAX) = ok w' ∧ ∀ n, Least (first w' n) (Exports names xs n) := by
  obtain ⟨w',h,least⟩ := run_from copy keeps reads tests xs [] w (fun _ => core.num.Usize.MAX) honest (fun n => ⟨fun m h => (by simp [empty] at h),fun i h => (by obtain ⟨_,h,_⟩ := h; cases h)⟩)
    (fun _ lt => absurd lt (by simp)) small
  exact ⟨w',h,least⟩

/-- Whether a library that comes before a place has a name other than weakly, by all libraries. -/
theorem provided_by {x : MachoLink.Inputs} (sorted : x.exports.Pairwise fun a b => a.2.position ≤ b.2.position) {r : MachoLink.Resolved} (is : r.offered = x.offered []) (s : String) (place : Nat) :
    MachoLoadRun.provided r s place = true ↔ ∃ e ∈ x.exports, e.1 = s ∧ e.2.provider.weak = false ∧ e.2.position < place := by
  have known : (x.offered [])[s]? = _ := (MachoLink.offered_is x [] s).trans (by
    rw [show (Std.HashMap.ofList ([] : List (String × Offered)))[s]? = none by simp])
  unfold MachoLoadRun.provided
  rw [is,known,MachoLink.provided_first]
  have order : (((x.exports.filter (·.1 == s)).map (·.2))).Pairwise fun a b => a.position ≤ b.position :=
    List.pairwise_map.mpr (sorted.filter _)
  have mem : ∀ e, e ∈ ((x.exports.filter (·.1 == s)).map (·.2)) ↔ ∃ y ∈ x.exports, y.1 = s ∧ y.2 = e := by
    intro e; simp [and_assoc]
  generalize (x.exports.filter (·.1 == s)).map (·.2) = es at order mem
  have goal : (((es.find? fun e => !e.provider.weak).or es.head?).any fun x => !x.provider.weak && decide (x.position < place)) = true ↔
      ∃ e ∈ es, e.provider.weak = false ∧ e.position < place := by
    clear mem
    induction es with
    | nil => simp
    | cons a es ih =>
      obtain ⟨le,order⟩ := List.pairwise_cons.mp order
      cases w : a.provider.weak with
      | false =>
        simp only [List.find?_cons,w,Bool.not_false,Option.some_or,Option.any_some,Bool.true_and,decide_eq_true_eq]
        refine ⟨fun h => ⟨a,by simp,w,h⟩,fun ⟨e,he,_,lt⟩ => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact lt
        · exact lt_of_le_of_lt (le e he) lt
      | true =>
        have := ih order
        simp only [List.find?_cons,w,Bool.not_true,List.mem_cons,exists_eq_or_imp,Bool.true_eq_false,false_and,false_or]
        rw [← this]
        cases f : es.find? fun e => !e.provider.weak with
        | some e => simp
        | none =>
          have none_ := List.find?_eq_none.mp f
          cases es with
          | nil => simp [w]
          | cons b es => have := none_ b (by simp); simp [w] at this ⊢; simp [this]
  refine goal.trans ?_
  constructor
  · rintro ⟨e,he,w,lt⟩; obtain ⟨y,hy,rfl,rfl⟩ := (mem e).mp he; exact ⟨y,hy,rfl,w,lt⟩
  · rintro ⟨y,hy,rfl,w,lt⟩; exact ⟨y.2,(mem _).mpr ⟨y,hy,rfl,rfl⟩,w,lt⟩

omit [DecidableEq κ] in
/-- **Bald loads no member for a name just when a library before the archive has it**, as the Lean linker says it. `f` is the name as Bald has it, `before` the number of
libraries that Bald counts before the member's archive, and `place` the archive's position for the Lean linker. The libraries before the archive export the same (`has` and
`back`). Both count what the private parts of a library define as that library's own. Public libraries that others only pass on hide nothing,
because Apple's order has them after all archives (`exports_sorted`). The program that loads the image comes before all, and is another step. -/
theorem hides_is {names : Nat → List κ} {xs : List (Input κ)} {t : Option Std.Usize} {f : String → κ} {s : String} (least : Least (t.map (·.val)) (Exports names xs (f s)))
    {x : MachoLink.Inputs} (sorted : x.exports.Pairwise fun a b => a.2.position ≤ b.2.position) {r : MachoLink.Resolved} (is : r.offered = x.offered [])
    {before : Std.Usize} {place : Nat} (has : ∀ e ∈ x.exports, e.1 = s → e.2.provider.weak = false → e.2.position < place → ∃ i, Exports names xs (f s) i ∧ i < before.val)
    (back : ∀ i, Exports names xs (f s) i → i < before.val → ∃ e ∈ x.exports, e.1 = s ∧ e.2.provider.weak = false ∧ e.2.position < place) :
    shadow.hides t (some before) = ok (MachoLoadRun.provided r s place) := by
  have goal : (∃ i, Exports names xs (f s) i ∧ i < before.val) ↔ MachoLoadRun.provided r s place = true := by
    rw [provided_by sorted is]
    exact ⟨fun ⟨i,h,lt⟩ => back i h lt,fun ⟨e,he,n,w,lt⟩ => has e he n w lt⟩
  cases t with
  | none =>
    have : MachoLoadRun.provided r s place = false := by
      rw [Bool.eq_false_iff,ne_eq,← goal]
      rintro ⟨i,h,_⟩
      obtain ⟨_,no,_⟩ := least.2 i h
      cases no
    rw [this]; rfl
  | some m =>
    simp only [shadow.hides]
    congr 1
    rw [Bool.eq_iff_iff,decide_eq_true_eq,← goal]
    constructor
    · intro lt; exact ⟨m.val,least.1 _ rfl,by scalar_tac⟩
    · rintro ⟨i,h,lt⟩
      obtain ⟨m',e,le⟩ := least.2 i h
      cases e
      scalar_tac

#print axioms firsts_are
#print axioms hides_is
end MachoShadow
