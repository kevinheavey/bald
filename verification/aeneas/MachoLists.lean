import MachoNameDriver
import MachoNumberLists

/-! The driver makes the lists that `extract` and `ordered::extract` need (`Passes`, `PassesLine`) from the names of the files. -/
open Aeneas Aeneas.Std Result bald_macho_driver_selection
open IteratorStream (Reads)
open MachoLink (Candidate)
open MachoNameDriver MachoNumberLists
namespace MachoLists
set_option linter.unusedSimpArgs false

variable {N I F : Type} {iter : core.iter.traits.iterator.Iterator I N} {fn : core.ops.function.Fn F N (Option Std.Usize)}

/-- **The numbers of names,** if `number` finds each name in the table (`fits_find`). -/
theorem numbers_are [DecidableEq N] {number : F} {l : List N} (tells : ∀ n, ∃ o, fn.call number n = ok o ∧ o.map (·.val) = l.idxOf? n) {ns : List N} {it : I} (read : Reads iter.next it ns)
    (small : ns.length ≤ Std.Usize.max) : ∃ w, lists.numbers iter fn it number = ok w ∧ w.val.map (·.val) = numbers l ns := by
  choose g run is using tells
  obtain ⟨w,eq,vals⟩ := numbers_from run read (.new Std.Usize) (by simpa using small)
  refine ⟨w,eq,?_⟩
  rw [vals]; unfold numbers
  rw [show (alloc.vec.Vec.new Std.Usize).val = [] by simp,List.nil_append,List.map_filterMap]
  exact List.filterMap_congr fun n _ => is n

/-! ## No object follows an archive -/

variable {T : Type} [DecidableEq T] {f : String → T} {D L I1 G : Type} {many : core.iter.traits.collect.IntoIterator D Std.Usize I1} {call : core.ops.function.Fn G Std.Usize D}
  {names : core.iter.traits.iterator.Iterator I T} {look : core.ops.function.Fn F T (Option Std.Usize)}

/-- A list of numbers that the driver makes from the names `ns`. -/
def Made (names : core.iter.traits.iterator.Iterator I T) (look : core.ops.function.Fn F T (Option Std.Usize)) (number : F) (ns : List T) (v : alloc.vec.Vec Std.Usize) : Prop :=
  ∃ it, Reads names.next it ns ∧ ns.length ≤ Std.Usize.max ∧ lists.numbers names look it number = ok v

theorem Made.is {l : List T} {number : F} (tells : ∀ n, ∃ o, look.call number n = ok o ∧ o.map (·.val) = l.idxOf? n) {ns : List T} {v : alloc.vec.Vec Std.Usize}
    (h : Made names look number ns v) : v.val.map (·.val) = numbers l ns := by
  obtain ⟨it,read,small,run⟩ := h
  obtain ⟨w,run',vals⟩ := numbers_are tells read small
  rw [run] at run'
  obtain rfl := Result.ok_injective run'
  exact vals

theorem made_all {l : List T} {number : F} (tells : ∀ n, ∃ o, look.call number n = ok o ∧ o.map (·.val) = l.idxOf? n) {g : Candidate → List T} {vs : List (alloc.vec.Vec Std.Usize)}
    {cs : List Candidate} (h : List.Forall₂ (fun v c => Made names look number (g c) v) vs cs) : vs.map (fun v => v.val.map (·.val)) = cs.map fun c => numbers l (g c) := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,ih,h.is tells]

theorem flat_all {l : List T} {g : Candidate → List T} : ∀ {vs : List (alloc.vec.Vec Std.Usize)} {cs : List Candidate}, vs.map (fun v => v.val.map (·.val)) = cs.map (fun c => numbers l (g c)) →
    (vs.flatMap (·.val)).map (·.val) = cs.flatMap fun c => numbers l (g c) := by
  intro vs cs h
  rw [List.flatMap_def,List.map_flatten,List.map_map,List.flatMap_def,← h]; rfl

/-- **How the driver makes the lists for `extract`.** `objects` has a pair of lists for each object, and `hidden` says whether a library hides a name from the first member that defines it. -/
structure Makes (names : core.iter.traits.iterator.Iterator I T) (look : core.ops.function.Fn F T (Option Std.Usize)) (number : F) (f : String → T) (x : bald_macho_archive_numbers.table.Numbered T)
    (e z : List Candidate) (hides : Nat → T → Bool) (roots : List String) (input : Inputs) (objects : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)) (wanted : alloc.vec.Vec Std.Usize) : Prop where
  members : List.Forall₂ (fun v c => Made names look number (asks f c) v) input.undefined.val z
  each : List.Forall₂ (fun p c => Made names look number (defs f c) p.1 ∧ Made names look number (asks f c) p.2) objects e
  definers : List.Forall₂ (fun d (p : Std.Usize × T) => lists.shown p.1 (hides p.1.val p.2) = ok d) input.definers.val (x.definers.val.zip x.names.val)
  forced : input.forced.val = []
  roots : ∃ v J, ∃ iter : core.iter.traits.iterator.Iterator J (Slice Std.Usize), ∃ it, Made names look number (roots.map f) v ∧ Reads iter.next it (objects.map fun p => alloc.vec.Vec.deref p.2) ∧
    v.val.length + (objects.flatMap (·.2.val)).length ≤ Std.Usize.max ∧ lists.join iter v it = ok wanted

omit [DecidableEq T] in
theorem shown_all {hides : Nat → T → Bool} {ds : List Std.Usize} {ps : List (Std.Usize × T)}
    (h : List.Forall₂ (fun d (p : Std.Usize × T) => lists.shown p.1 (hides p.1.val p.2) = ok d) ds ps) :
    ds.map (·.val) = ps.map fun (d,t) => if hides d.val t then Std.Usize.max else d.val := by
  induction h with
  | nil => rfl
  | @cons d p _ _ h _ ih =>
    simp only [List.map_cons,ih]
    congr 1
    obtain ⟨r,run,is⟩ := shown_is p.1 (hides p.1.val p.2)
    rw [h] at run
    obtain rfl := Result.ok_injective run
    exact is

/-- **Then they are what `driver_is` asks for.** What each member defines comes from the numbering (`ids`), and `extract` reads the definitions of the objects one list after the other. -/
theorem passes_hold {number : F} {x : bald_macho_archive_numbers.table.Numbered T} (tells : ∀ n, ∃ o, look.call number n = ok o ∧ o.map (·.val) = x.names.val.idxOf? n)
    {e z : List Candidate} {hides : Nat → T → Bool} {roots : List String} {input : Inputs} {objects : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)} {wanted : alloc.vec.Vec Std.Usize}
    (makes : Makes names look number f x e z hides roots input objects wanted) {g : G}
    (ids : ∀ m : Std.Usize, m.val < z.length → ∃ t it ids, call.call g m = ok t ∧ many.into_iter t = ok it ∧ Reads many.iteratorInst.next it ids ∧
      some (ids.map (·.val)) = (z[m.val]?).map fun c => numbers x.names.val (defs f c)) :
    Passes many call f x e z hides roots input g (objects.flatMap (·.1.val)) wanted.val := by
  have split : ∀ {os : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)} {cs : List Candidate},
      List.Forall₂ (fun p c => Made names look number (defs f c) p.1 ∧ Made names look number (asks f c) p.2) os cs →
      List.Forall₂ (fun v c => Made names look number (defs f c) v) (os.map (·.1)) cs ∧ List.Forall₂ (fun v c => Made names look number (asks f c) v) (os.map (·.2)) cs := by
    intro os cs h
    induction h with
    | nil => exact ⟨.nil,.nil⟩
    | cons h _ ih => exact ⟨.cons h.1 ih.1,.cons h.2 ih.2⟩
  obtain ⟨first,second⟩ := split makes.each
  have eager := flat_all (made_all tells first)
  have asked := flat_all (made_all tells second)
  rw [List.flatMap_map] at eager asked
  refine ⟨made_all tells makes.members,shown_all makes.definers,makes.forced,ids,eager,?_⟩
  obtain ⟨v,J,iter,it,made,read,small,run⟩ := makes.roots
  have rows : (objects.map fun p => alloc.vec.Vec.deref p.2).flatMap (·.val) = objects.flatMap (·.2.val) := by
    rw [List.flatMap_map]; exact List.flatMap_congr fun p _ => by simp [alloc.vec.Vec.deref]
  obtain ⟨w,run',vals⟩ := join_is read v (by rw [rows]; exact small)
  rw [run] at run'
  obtain rfl := Result.ok_injective run'
  rw [vals,rows,List.map_append,made.is tells,asked]

/-! ## Any command line -/

/-- The files in the order of the command, by their places among the objects followed by the archive members. There are `eager` objects. -/
def places (eager : Nat) : List Candidate → Nat → Nat → List Nat
  | [], _, _ => []
  | c :: cs, m, k => if c.always then k :: places eager cs m (k+1) else (eager+m) :: places eager cs (m+1) k

theorem places_moved (eager count : Nat) : ∀ (cs : List Candidate) (m k : Nat), k + (MachoLoadMixed.objects cs).length ≤ eager →
    (places eager cs m k).map (fun i => if i < eager then i+count else i-eager) = MachoLoadMixed.order cs m (count+k)
  | [], _, _, _ => rfl
  | c :: cs, m, k, h => by
    unfold places MachoLoadMixed.order
    cases a : c.always with
    | true =>
      have h : k + 1 + (MachoLoadMixed.objects cs).length ≤ eager := by simp [MachoLoadMixed.objects,a] at h ⊢; omega
      simp only [ite_true,List.map_cons,places_moved eager count cs m (k+1) h,ite_eq_left (show k < eager by omega)]
      congr 1; omega
    | false =>
      have h : k + (MachoLoadMixed.objects cs).length ≤ eager := by simp [MachoLoadMixed.objects,a] at h ⊢; exact h
      simp only [Bool.false_eq_true,ite_false,List.map_cons,places_moved eager count cs (m+1) k h,ite_eq_right (show ¬ eager+m < eager by omega)]
      congr 1; omega

/-- Sorting by the place on the command line gives this order, whatever the sort does with equal places, of which there are none. -/
theorem sorted_is {α : Type} [LinearOrder α] {rank : Nat → α} {l l' : List Nat} (perm : l.Perm l') (up : l.Pairwise fun a b => rank a < rank b) (up' : l'.Pairwise fun a b => rank a < rank b) : l = l' :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => absurd h (lt_asymm h')) up up' perm

/-- **How the driver makes the lists for `ordered::extract`.** `own` has the numbers that the table has for each member's definitions, and `reading` the files in the order of the command, by their places among
the objects followed by the members. -/
structure MakesLine (names : core.iter.traits.iterator.Iterator I T) (look : core.ops.function.Fn F T (Option Std.Usize)) (number : F) (f : String → T) (x : bald_macho_archive_numbers.table.Numbered T)
    (all : List Candidate) (hides : Nat → T → Bool) (roots : List String) (own wants : List (alloc.vec.Vec Std.Usize)) (objects : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize))
    (reading : Slice Std.Usize) (line : ordered.Line) (wanted : Slice Std.Usize) : Prop where
  mine : own.map (fun v => v.val.map (·.val)) = (MachoLoadMixed.members all).map fun c => numbers x.names.val (defs f c)
  asked : List.Forall₂ (fun v c => Made names look number (asks f c) v) wants (MachoLoadMixed.members all)
  each : List.Forall₂ (fun p c => Made names look number (defs f c) p.1 ∧ Made names look number (asks f c) p.2) objects (MachoLoadMixed.objects all)
  definers : List.Forall₂ (fun d (p : Std.Usize × T) => lists.shown p.1 (hides p.1.val p.2) = ok d) line.definers.val (x.definers.val.zip x.names.val)
  defined : line.defined.val = own ++ objects.map (·.1)
  undefined : line.undefined.val = wants ++ objects.map (·.2)
  eager : line.eager.val = List.replicate (MachoLoadMixed.members all).length false ++ List.replicate (MachoLoadMixed.objects all).length true
  read : reading.val.map (·.val) = places (MachoLoadMixed.objects all).length all 0 0
  order : ∃ e c v, e.val = (MachoLoadMixed.objects all).length ∧ c.val = (MachoLoadMixed.members all).length ∧ e.val + c.val ≤ Std.Usize.max ∧ lists.members_first reading e c = ok v ∧ line.order.val = v.val
  roots : ∃ v, Made names look number (roots.map f) v ∧ wanted.val = v.val

/-- **Then they are what `driver_line` asks for.** -/
theorem line_holds {number : F} {x : bald_macho_archive_numbers.table.Numbered T} (tells : ∀ n, ∃ o, look.call number n = ok o ∧ o.map (·.val) = x.names.val.idxOf? n)
    {all : List Candidate} {hides : Nat → T → Bool} {roots : List String} {own wants : List (alloc.vec.Vec Std.Usize)} {objects : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)}
    {reading : Slice Std.Usize} {line : ordered.Line} {wanted : Slice Std.Usize} (makes : MakesLine names look number f x all hides roots own wants objects reading line wanted) :
    PassesLine f x all hides roots line wanted := by
  have split : ∀ {os : List (alloc.vec.Vec Std.Usize × alloc.vec.Vec Std.Usize)} {cs : List Candidate},
      List.Forall₂ (fun p c => Made names look number (defs f c) p.1 ∧ Made names look number (asks f c) p.2) os cs →
      List.Forall₂ (fun v c => Made names look number (defs f c) v) (os.map (·.1)) cs ∧ List.Forall₂ (fun v c => Made names look number (asks f c) v) (os.map (·.2)) cs := by
    intro os cs h
    induction h with
    | nil => exact ⟨.nil,.nil⟩
    | cons h _ ih => exact ⟨.cons h.1 ih.1,.cons h.2 ih.2⟩
  obtain ⟨first,second⟩ := split makes.each
  refine ⟨?_,?_,shown_all makes.definers,?_,makes.eager,?_⟩
  · rw [makes.defined,List.map_append,List.map_append,makes.mine,made_all tells first]
  · rw [makes.undefined,List.map_append,List.map_append,made_all tells makes.asked,made_all tells second]
  · obtain ⟨e,c,v,he,hc,small,run,is⟩ := makes.order
    obtain ⟨w,run',vals⟩ := members_first_is e c reading fun i _ lt => by omega
    rw [run] at run'
    obtain rfl := Result.ok_injective run'
    have moved := places_moved (MachoLoadMixed.objects all).length (MachoLoadMixed.members all).length all 0 0 (by omega)
    rw [is,vals,he,hc,← Nat.add_zero (MachoLoadMixed.members all).length,← moved,← makes.read,List.map_map]
    rfl
  · obtain ⟨v,made,is⟩ := makes.roots
    rw [is,made.is tells]

#print axioms line_holds
#print axioms numbers_are
#print axioms passes_hold
end MachoLists
