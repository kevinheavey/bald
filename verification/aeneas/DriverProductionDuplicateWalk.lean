import Batteries.Tactic.OpenPrivate
import WalkKinds

/-! Strict GNU duplicate diagnostics. The catalog translates the generic
walk including the call to Report.report. Clashes::report is outside it.
State its effect on the projection of the error vector to error kinds
(true for Duplicate). Preserve the actual callback coordinates through
visit, since Heard alone does not constrain those coordinates. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace LinkReference.Equivalence.DriverProductionDuplicate
open bald_resolve_walk
open bald_resolve_walk.bald_input_types (ObjectFile)
open bald_resolve_walk.bald_resolve_types (Global Definition)
open private walk_bound walk_same walk_indexed Among visit_exact symbols_loop
  advance stop spots_step spots_none from ShardWalk

set_option maxRecDepth 8192
variable {σ : Type} [bald_resolve_walk.Foreign σ] {T R : Type}

/-- region.rs, just_section. The checked subtraction and short metadata
both yield false when there is no per-global flag. -/
def justSection (inputs : Inputs (σ := σ)) (f j : Nat) : Bool :=
  inputs.files.val[f]?.any fun v =>
    v.first_global.val ≤ j && v.gsym_meta.val[j - v.first_global.val]?.any
      fun m => m.flags.val &&& 32 != 0

def absolute (inputs : Inputs (σ := σ)) (f j : Nat) : Option Nat := do
  let v ← inputs.files.val[f]?
  let x ← v.symbols.val[j]?
  guard (x.st_shndx.val = 0xfff1)
  return x.st_value.val

/-- The GNU branch of the suppression test, where both LLD-only tests
short circuit. The caller uses this equation for completed calls only. -/
def suppressed (inputs : Inputs (σ := σ)) (prev : Definition) (f j : Nat) : Bool :=
  justSection inputs f j ||
    match prev with
    | .Section old =>
      let a := (show Std.U32 from old.file).val
      let b := (show Std.U32 from old.sym).val
      justSection inputs a b || (absolute inputs f j).any fun x => absolute inputs a b == some x
    | _ => false

/-- Only the selected shard must be free of absolute symbols. Local
STT_FILE entries need not be. Metadata may be missing. -/
structure Regular (inputs : Inputs (σ := σ)) (on : Contents) : Prop where
  gnu : inputs.policy.lld_duplicates = false
  flags : ∀ v ∈ inputs.files.val, ∀ m ∈ v.gsym_meta.val, m.flags.val &&& 32 = 0
  ordinary : ∀ p ∈ places on inputs.files.val.length, ∀ v, inputs.files.val[p.1]? = some v →
    ∀ x, v.symbols.val[(on.at_ p.1 p.2).symbol.val]? = some x → x.st_shndx.val ≠ 0xfff1

variable {inst : Table (σ := σ) T} {hears : Report (σ := σ) R} {on : Contents}
  {shows : T → Nat → Option (Global (σ := σ))} {Inv : T → Option Nat → List Place → Prop}
  {inputs : Inputs (σ := σ)} {Does : Place → Global (σ := σ) → Global (σ := σ) → Prop}
  {errors : R → List Bool}

theorem Regular.clear (h : Regular inputs on) (f j : Nat) : justSection inputs f j = false := by
  unfold justSection
  cases hf : inputs.files.val[f]? with
  | none => rfl
  | some v =>
    cases hm : v.gsym_meta.val[j - v.first_global.val]? with
    | none => simp [hm]
    | some m => simp [hm,h.flags v (List.mem_of_getElem? hf) m (List.mem_of_getElem? hm)]

theorem Regular.unsuppressed (h : Regular inputs on) (prev : Definition)
    {p : Place} (here : p ∈ places on inputs.files.val.length) {v : ObjectFile (σ := σ)}
    (file : inputs.files.val[p.1]? = some v) :
    suppressed inputs prev p.1 (on.at_ p.1 p.2).symbol.val = false := by
  have absent : absolute inputs p.1 (on.at_ p.1 p.2).symbol.val = none := by
    cases hx : v.symbols.val[(on.at_ p.1 p.2).symbol.val]? with
    | none => simp [absolute,file,hx]
    | some x => simp [absolute,file,hx,h.ordinary p here v file x hx]
  cases prev <;> simp [suppressed,h.clear,absent]

/-- Missing extraction contract for the concrete reporter. -/
def Reports (inputs : Inputs (σ := σ)) (hears : Report (σ := σ) R) (errors : R → List Bool) : Prop :=
  inputs.policy.lld_duplicates = false → ∀ r g f j collision r',
    hears.report r g f j collision = ok r' →
    errors r' = if suppressed inputs g.def f.val j.val then errors r else errors r ++ [true]

/-- What the visits keep true of one name, as in ShardWalk. -/
private def Kept (inst : Table (σ := σ) T) (inputs : Inputs (σ := σ)) (on : Contents) (shows : T → Nat → Option (Global (σ := σ)))
    (Inv : T → Option Nat → List Place → Prop) (Does : Place → Global (σ := σ) → Global (σ := σ) → Prop)
    (shown : Nat → Option (Global (σ := σ))) (done : List Place) (ids : List Nat) (n : Nat) : Prop :=
  Settles inputs on shown done ids n ∧ Trail inst inputs on shows Inv Does n done (shown n)

private def Recorded (hears : Report (σ := σ) R) (errors : R → List Bool)
    (r₀ : R) (ids : List Nat) (r : R) : Prop :=
  Heard hears r₀ ids r ∧ (ids = [] ∨ true ∈ errors r)

/-- On the no-collision branch replay just this visit with an impossible
callback. This rules out spurious snoc witnesses even for a reporter
that can leave its state unchanged. -/
private def neverReport : Report (σ := σ) Unit := ⟨fun _ _ _ _ _ => fail .undef⟩

private theorem recordedVisit (laws : LawfulFor Does inst on shows Inv)
    (steady : Steady Does inputs on) (regular : Regular inputs on) (reports : Reports inputs hears errors)
    (few : inputs.files.val.length ≤ 2^32)
    {f a : Std.Usize} {file : ObjectFile (σ := σ)} (readf : inputs.files.val[f.val]? = some file)
    {excludes : Bool} (leaves : excludes = on.leaves f.val) {t : T} {done : List Place}
    (inv : Inv t (some f.val) done) (new : (f.val,a.val) ∉ done)
    (among : Among inputs on (done ++ [(f.val,a.val)])) {ids : List Nat}
    (good : ∀ n, Kept inst inputs on shows Inv Does (shows t) done ids n)
    {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R} (heard : Recorded hears errors r0 ids r)
    {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : visit inst hears inputs (f,file) a (maskOf inputs f.val,excludes) t s notes r = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ [(f.val,a.val)]) ∧
      (∀ n, Kept inst inputs on shows Inv Does (shows out.1) (done ++ [(f.val,a.val)]) ids' n) ∧
      Recorded hears errors r0 ids' out.2.2.2 := by
  have plain : Plain inputs on := fun l => by rw [regular.gnu] at l; cases l
  obtain ⟨ids',inv',good',heard'⟩ := visit_exact laws steady plain few readf leaves inv new among good heard.1 ran
  obtain ⟨⟨o,t1⟩,num,ran⟩ := walk_bound ran
  obtain ⟨⟨g,back⟩,glob,ran⟩ := walk_bound ran
  obtain ⟨⟨hit,g1,s1,notes1⟩,step,ran⟩ := walk_bound ran
  cases hit with
  | some collision =>
    obtain ⟨r',told,ran⟩ := walk_bound ran
    obtain rfl := walk_same ran
    refine ⟨ids',inv',good',heard',.inr ?_⟩
    have coord := (laws.number _ _ _ _ _ _ inv new num).1
    have clear := regular.unsuppressed g1.def (p := (f.val,a.val)) (among _ (by simp)) readf
    rw [reports regular.gnu _ _ _ _ _ _ told,coord]
    simp [clear]
  | none =>
    obtain rfl := walk_same ran
    rcases heard.2 with empty | dirty
    · subst ids
      have replay : visit inst neverReport inputs (f,file) a (maskOf inputs f.val,excludes)
          t s notes () = ok (back g1,s1,notes1,()) := by
        simp only [visit,uncurry,num,bind_ok,glob,step]
      obtain ⟨js,_,settles,trace⟩ := visit_exact laws steady plain few readf leaves inv new among good .nil replay
      have silent : js = [] := by
        cases trace with
        | nil => rfl
        | snoc _ _ told => simp [neverReport] at told
      subst js
      exact ⟨[],inv',settles,heard⟩
    · exact ⟨ids',inv',good',heard',.inr dirty⟩

-- Strengthen the two range inductions of ShardWalk with Recorded.
private theorem fileLoop (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (regular : Regular inputs on) (reports : Reports inputs hears errors) (few : inputs.files.val.length ≤ 2^32)
    {f : Std.Usize} {file : ObjectFile (σ := σ)} (readf : inputs.files.val[f.val]? = some file)
    {excludes : Bool} (leaves : excludes = on.leaves f.val) (n : Nat) {lo hi : Std.Usize}
    (left : hi.val - lo.val = n) {t : T} {done : List Place} (inv : Inv t (some f.val) done)
    (new : ∀ p ∈ done, p.1 < f.val ∨ p.1 = f.val ∧ p.2 < lo.val)
    (among : Among inputs on (done ++ spots f.val lo.val hi.val)) {ids : List Nat}
    (good : ∀ n, Kept inst inputs on shows Inv Does (shows t) done ids n) {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R}
    (heard : Recorded hears errors r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : symbols_loop inst hears inputs f file ⟨lo,hi⟩ t s notes r (maskOf inputs f.val) excludes = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ spots f.val lo.val hi.val) ∧
      (∀ n, Kept inst inputs on shows Inv Does (shows out.1) (done ++ spots f.val lo.val hi.val) ids' n) ∧ Recorded hears errors r0 ids' out.2.2.2 := by
  induction n generalizing lo t done ids s notes r with
  | zero =>
    have none_ : ¬ lo.val < hi.val := by omega
    rw [symbols_loop,walk_file_loop,loop.eq_def] at ran
    simp only [walk_file_loop.body,stop lo hi none_,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    have body := walk_same body
    subst body
    have ran := walk_same ran
    subst ran
    rw [spots_none none_,List.append_nil]
    exact ⟨ids,inv,good,heard⟩
  | succ n ih =>
    have some_ : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi some_
    rw [symbols_loop,walk_file_loop,loop.eq_def] at ran
    simp only [walk_file_loop.body,next,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    obtain ⟨⟨t1,s1,notes1,c1⟩,one,body⟩ := walk_bound body
    have body := walk_same body
    subst body
    obtain ⟨ids1,inv1,good1,heard1⟩ := recordedVisit laws steady regular reports few readf leaves inv
      (fun m => by rcases new _ m with h | ⟨_,h⟩ <;> simp at h) (fun p m => among p (by
        rw [spots_step some_]
        rcases List.mem_append.mp m with m | m
        · exact List.mem_append_left _ m
        · rw [List.mem_singleton.mp m]; exact List.mem_append_right _ List.mem_cons_self)) good heard one
    obtain ⟨ids2,rest⟩ := ih (lo := j) (by omega) inv1 (by
      intro p m
      rcases List.mem_append.mp m with m | m
      · rcases new p m with h | ⟨e,h⟩
        · exact .inl h
        · exact .inr ⟨e,by omega⟩
      · rw [List.mem_singleton.mp m]; exact .inr ⟨rfl,by simp [val]⟩)
      (by rw [spots_step some_,← val] at among; simpa using among) good1 heard1 ran
    refine ⟨ids2,?_⟩
    rw [spots_step some_,← val]
    simpa using rest

private theorem oneFile (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (regular : Regular inputs on) (reports : Reports inputs hears errors) (few : inputs.files.val.length ≤ 2^32)
    {f : Std.Usize} {t : T} {cur : Option Nat} {done : List Place} (inv : Inv t cur done) (new : ∀ p ∈ done, p.1 < f.val)
    (among : Among inputs on (done ++ spots f.val (on.span f.val).1 (on.span f.val).2)) {ids : List Nat}
    (good : ∀ n, Kept inst inputs on shows Inv Does (shows t) done ids n) {s : Slice Std.U32} {notes : ShardNotes} {r0 r : R}
    (heard : Recorded hears errors r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_file inst hears inputs f t s notes r = ok out) :
    ∃ ids', Inv out.1 (some f.val) (done ++ spots f.val (on.span f.val).1 (on.span f.val).2) ∧
      (∀ n, Kept inst inputs on shows Inv Does (shows out.1) (done ++ spots f.val (on.span f.val).1 (on.span f.val).2) ids' n) ∧
      Recorded hears errors r0 ids' out.2.2.2 := by
  obtain ⟨⟨⟨lo,hi⟩,t1⟩,went,ran⟩ := walk_bound ran
  obtain ⟨span,shown,inv⟩ := laws.enter _ _ _ _ _ _ inv went
  rw [← span] at among ⊢
  rw [← shown] at good
  change (if lo = hi then _ else _) = _ at ran
  split at ran
  · next e =>
    have ran := walk_same ran
    subst ran
    rw [e,spots_none (Nat.lt_irrefl _),List.append_nil]
    exact ⟨ids,inv,good,heard⟩
  · obtain ⟨file,readf,ran⟩ := walk_bound ran
    obtain ⟨m,readm,ran⟩ := walk_bound ran
    obtain ⟨mask,deref,ran⟩ := walk_bound ran
    obtain ⟨b,leaves,ran⟩ := walk_bound ran
    have readm := walk_indexed readm
    have masks : mask = maskOf inputs f.val := by
      rw [maskOf,readm]
      cases m with
      | none => exact (walk_same deref).symm
      | some v =>
        obtain ⟨_,x,deref⟩ := walk_bound deref
        rw [← walk_same deref,← walk_same x]
    subst masks
    exact fileLoop laws steady regular reports few (walk_indexed readf) (laws.excludes _ _ _ _ inv leaves) _ rfl inv (fun p m => .inl (new p m)) among good heard ran

private theorem shardLoop (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (regular : Regular inputs on) (reports : Reports inputs hears errors) (few : inputs.files.val.length ≤ 2^32)
    (n : Nat) {lo hi : Std.Usize} (left : hi.val - lo.val = n) (order : lo.val ≤ hi.val) (last : hi.val = inputs.files.val.length) {t : T} {cur : Option Nat} (inv : Inv t cur (places on lo.val))
    {ids : List Nat} (good : ∀ n, Kept inst inputs on shows Inv Does (shows t) (places on lo.val) ids n) {s : Slice Std.U32} {notes : ShardNotes}
    {r0 r : R} (heard : Recorded hears errors r0 ids r) {out : T × Slice Std.U32 × ShardNotes × R}
    (ran : walk_shard_loop inst hears inputs ⟨lo,hi⟩ inputs.policy t s notes r = ok out) :
    ∃ ids', (∀ n, Kept inst inputs on shows Inv Does (shows out.1) (places on hi.val) ids' n) ∧ Recorded hears errors r0 ids' out.2.2.2 ∧
      ∃ cur', Inv out.1 cur' (places on hi.val) := by
  induction n generalizing lo t cur ids s notes r with
  | zero =>
    have none_ : ¬ lo.val < hi.val := by omega
    rw [walk_shard_loop,loop.eq_def] at ran
    simp only [walk_shard_loop.body,stop lo hi none_,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    have body := walk_same body
    subst body
    have ran := walk_same ran
    subst ran
    rw [show hi.val = lo.val by omega]
    exact ⟨ids,good,heard,cur,inv⟩
  | succ n ih =>
    have some_ : lo.val < hi.val := by omega
    obtain ⟨j,val,next⟩ := advance lo hi some_
    rw [walk_shard_loop,loop.eq_def] at ran
    simp only [walk_shard_loop.body,next,bind_ok] at ran
    obtain ⟨r1,body,ran⟩ := walk_bound ran
    obtain ⟨⟨t1,s1,notes1,c1⟩,one,body⟩ := walk_bound body
    have body := walk_same body
    subst body
    have grown : places on j.val = places on lo.val ++ spots lo.val (on.span lo.val).1 (on.span lo.val).2 := by
      rw [val,places,List.range_succ,List.flatMap_append]; simp [places]
    obtain ⟨ids1,inv1,good1,heard1⟩ := oneFile laws steady regular reports few inv (by
      intro p m
      obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact List.mem_range.mp mg) (by
        rw [← grown]
        intro p m
        obtain ⟨g,mg,m⟩ := List.mem_flatMap.mp m
        exact List.mem_flatMap.mpr ⟨g,List.mem_range.mpr (by have := List.mem_range.mp mg; omega),m⟩) good heard one
    rw [← grown] at inv1 good1
    exact ih (lo := j) (by omega) (by omega) inv1 good1 heard1 ran

private theorem recordedWalk (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on) (regular : Regular inputs on) (reports : Reports inputs hears errors) (few : inputs.files.val.length ≤ 2^32)
    {t : T} (inv : Inv t none []) (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out) :
    ∃ ids, (∀ n, Kept inst inputs on shows Inv Does (shows out.1) (places on inputs.files.val.length) ids n) ∧ Recorded hears errors r ids out.2.2.2 ∧
      ∃ cur, Inv out.1 cur (places on inputs.files.val.length) :=
  shardLoop laws steady regular reports few _ rfl (Nat.zero_le _) (by simp) inv (fun n => ⟨.inl ⟨by simp [places],empty n,by simp⟩,by rw [empty]; exact .nil⟩) ⟨.nil,.inl rfl⟩ ran

/-- Collision detection needs neither the load order of weak symbols nor
alignment hypotheses on COMMON. Track only whether a strong row was seen. -/
private theorem atMostOne {files : Slice (ObjectFile (σ := σ))} {os : List (Visit σ)}
    {c : Choice} {hit many : Bool} (steps : Steps files many os c hit) (quiet : hit = false) :
    (os.filter (·.strong)).length ≤ 1 ∧ ((os.filter (·.strong)).length = 1 → c.rank = 3) := by
  induction steps with
  | nil => simp
  | @snoc os o c next hit clash prior step ih =>
    obtain ⟨before,last⟩ := Bool.or_eq_false_iff.mp quiet
    obtain ⟨few,rank⟩ := ih before
    rw [List.filter_append]
    cases step with
    | keep why =>
      have no : o.strong = false := by
        rcases why with e | e <;> simp [Visit.strong,Visit.live,e]
      simpa [no] using And.intro few rank
    | tentative common =>
      have no : o.strong = false := by simp [Visit.strong,common]
      simp only [List.filter_cons,no,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
      exact ⟨few,fun one => by simp [allot,rank one]⟩
    | @definition source earlier present ordinary live _ _ _ =>
      by_cases weak : o.sym.st_info.val / 16 = 2
      · have no : o.strong = false := by simp [Visit.strong,weak]
        simp only [List.filter_cons,no,Bool.false_eq_true,ite_false,List.filter_nil,List.append_nil]
        exact ⟨few,fun one => by simp [define,rank one,weak]⟩
      · have yes : o.strong = true := by simp [Visit.strong,Visit.live,present,ordinary,live,weak]
        have zero : (os.filter (·.strong)).length = 0 := by
          by_contra h
          simp [define,rank (by omega),weak] at last
        simp [yes,zero]
        have kinds := steps_kind prior
        cases kinds with
        | nothing => simp [start,define,weak]
        | common => simp [define,weak]
        | placed _ _ ranks =>
          rcases ranks with rfl | rfl
          · simp [define,weak]
          · simp [define,weak] at last

/-- Two surviving non-weak definitions of one interned name force a
duplicate in the returned reporter, for an arbitrary successful walk. -/
theorem duplicate (laws : LawfulFor Does inst on shows Inv) (steady : Steady Does inputs on)
    (regular : Regular inputs on) (reports : Reports inputs hears errors)
    (few : inputs.files.val.length ≤ 2^32) {t : T} (inv : Inv t none [])
    (empty : ∀ n, shows t n = none) {s : Slice Std.U32} {notes : ShardNotes} {r : R}
    {out : T × Slice Std.U32 × ShardNotes × R} (ran : walk_shard inst hears inputs t s notes r = ok out)
    (strict : inputs.policy.allow_multiple_def = false) {n : Nat}
    (two : 2 ≤ ((symbolsOf inputs on (places on inputs.files.val.length) n).filter (·.strong)).length) :
    true ∈ errors out.2.2.2 := by
  obtain ⟨ids,good,⟨_,recorded⟩,_⟩ := recordedWalk laws steady regular reports few inv empty ran
  rcases recorded with rfl | dirty
  · rcases (good n).1 with ⟨none_,_⟩ | ⟨_,_,clash,_,_,steps,reported,_⟩
    · have gone : ((places on inputs.files.val.length).filter fun p => nameAt on p == n) = [] :=
        List.filter_eq_nil_iff.mpr fun p m => by simp [none_ p m]
      simp [symbolsOf,gone] at two
    · have quiet : clash = false := by simpa [strict] using reported
      have := (atMostOne steps quiet).1
      omega
  · exact dirty

#print axioms Regular.unsuppressed
#print axioms duplicate
end LinkReference.Equivalence.DriverProductionDuplicate
