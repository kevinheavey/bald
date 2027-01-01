import CollectedUses
import UndefinedVerdict
import UndefinedCandidates
/-! A link that uses an undefined name ends with an error, in GNU mode. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_undefined_diagnose
open messages (Messages Context Undefined)
open bald_undefined_references (Locations)
open bald_undefined_collect (look)
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

private theorem same {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem bound {α β : Type} {m : Result α} {f : α → Result β} {y} (h : m >>= f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases m using Result.cases with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

local macro "peel " h:ident " with " x:ident e:ident : tactic =>
  `(tactic| (replace $h:ident := bound $h:ident; obtain ⟨$x:ident,$e:ident,$h:ident⟩ := $h:ident; try dsimp only at $h:ident))

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← same h]; simp
  · simp at h

abbrev Pending := (Std.Usize × Std.Usize × Std.U64) × Std.Usize × bald_input_types.GlobalId × Std.U8

/-- The place of a pending reference and its number. The errors come in this order. -/
private abbrev key (p : Pending) : Nat × Nat × Nat × Nat := (p.1.1.val,p.1.2.1.val,p.1.2.2.val,p.2.1.val)

private def before (a b : Pending) : Bool :=
  decide ((key a).1 < (key b).1 ∨ (key a).1 = (key b).1 ∧ ((key a).2.1 < (key b).2.1 ∨ (key a).2.1 = (key b).2.1 ∧
    ((key a).2.2.1 < (key b).2.2.1 ∨ (key a).2.2.1 = (key b).2.2.1 ∧ (key a).2.2.2 < (key b).2.2.2)))

private theorem sorts : core.slice.Slice.KeyOrder
    messages.conclude.closure_1.Insts.CoreOpsFunctionFnMutTupleShared6TupleTupleUsizeUsizeU64UsizeGlobalIdU8PairTupleUsizeUsizeU64Usize
    (Pair.Insts.CoreCmpOrd (TupleVUT.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize core.cmp.OrdU64) core.cmp.OrdUsize) () before := by
  refine ⟨⟨fun r => (r.1,r.2.1),fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · obtain ⟨⟨a1,a2,a3⟩,a4,a5,a6⟩ := a
    obtain ⟨⟨b1,b2,b3⟩,b4,b5,b6⟩ := b
    have small (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (if x.val < y.val then .lt else if x.val = y.val then .eq else .gt) := by
      simp [core.cmp.impls.PartialOrdUsize.partial_cmp,compare,compareOfLessAndEq]
    have wide (x y : Std.U64) : core.cmp.impls.PartialOrdU64.partial_cmp x y = some (if x.val < y.val then .lt else if x.val = y.val then .eq else .gt) := by
      simp [core.cmp.impls.PartialOrdU64.partial_cmp,compare,compareOfLessAndEq]
    simp only [core.cmp.PartialOrd.lt_body,core.tuple.PartialOrdPair.partial_cmp,core.tuple.PartialOrdTriple.partial_cmp,before,liftFun2,bind_ok,small,wide]
    rcases Nat.lt_trichotomy a1.val b1.val with h | h | h
    · simp [h]
    · rcases Nat.lt_trichotomy a2.val b2.val with h2 | h2 | h2
      · simp [h,h2]
      · rcases Nat.lt_trichotomy a3.val b3.val with h3 | h3 | h3
        · simp [h,h2,h3]
        · rcases Nat.lt_trichotomy a4.val b4.val with h4 | h4 | h4
          · simp [h,h2,h3,h4]
          · simp [h,h2,h3,h4]
          · simp [h,h2,h3,show ¬a4.val < b4.val by omega,show ¬a4.val = b4.val by omega]
        · simp [h,h2,show ¬a3.val < b3.val by omega,show ¬a3.val = b3.val by omega]
      · simp [h,show ¬a2.val < b2.val by omega,show ¬a2.val = b2.val by omega]
    · simp [show ¬a1.val < b1.val by omega,show ¬a1.val = b1.val by omega]
  · intro a b h; simp only [before,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega

private theorem pend_adds (s : Slice (Std.Usize × Std.Usize × Std.U64)) (index : bald_input_types.GlobalId) (b : Std.U8) : ∀ (xs : List _) (i : Nat) (n : Std.Usize) {p q : alloc.vec.Vec Pending},
    s.val.drop i = xs → messages.pend_loop ⟨⟨s,i⟩,n⟩ p index b = ok q → ∃ ts : List Pending, q.val = p.val ++ ts ∧ ts.length = xs.length ∧ ∀ t ∈ ts, t.2.2.2 = b
  | [],i,n,p,q,rest,ran => by
    have next := LoopRounds.noItem s i rest
    unfold messages.pend_loop at ran
    rw [loop.eq_1] at ran
    simp only [messages.pend_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,uncurry,bind_ok,bind_tc_ok] at ran
    cases same ran
    exact ⟨[],by simp⟩
  | x :: xs,i,n,p,q,rest,ran => by
    obtain ⟨next,rest,_⟩ := LoopRounds.item s i x xs rest
    unfold messages.pend_loop at ran
    rw [loop.eq_1] at ran
    simp only [messages.pend_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,uncurry,bind_ok,bind_tc_ok] at ran
    peel ran with r round
    peel round with e number
    peel number with m plus
    cases same number
    peel round with p1 push
    cases same round
    obtain ⟨ts,all,len,each⟩ := pend_adds s index b xs (i+1) m rest ran
    refine ⟨(x,n,index,b) :: ts,by rw [all,pushed push]; simp,by simp [len],?_⟩
    simpa using each

/-- `pend` keeps what waits already and adds one entry for each place. -/
theorem pend_exact {p q : alloc.vec.Vec Pending} {sites : Option Locations} {index : bald_input_types.GlobalId} {b : Std.U8} (ran : messages.pend p sites index b = ok q) :
    ∃ ts : List Pending, q.val = p.val ++ ts ∧ (∀ t ∈ ts, t.2.2.2 = b) ∧ ∀ l, sites = some l → ts.length = l.sites.val.length := by
  cases sites with
  | none => cases same ran; exact ⟨[],by simp⟩
  | some l =>
    unfold messages.pend at ran
    dsimp only at ran
    peel ran with i start
    cases same start
    peel ran with e enum
    cases same enum
    obtain ⟨ts,all,len,each⟩ := pend_adds _ index b _ 0 _ rfl ran
    refine ⟨ts,all,each,?_⟩
    rintro _ ⟨⟩
    simpa [alloc.vec.Vec.deref] using len

/-- Some message is an error. -/
def Bad (m : Messages) : Prop := m.failures.val ≠ [] ∨ m.hidden.val ≠ [] ∨ ∃ p ∈ m.pending.val, p.2.2.2 = 0#u8


/-- What a step over `messages` does: it keeps an error, and it makes one if `makes`. -/
private def Keeps (m m' : Messages) (makes : Prop) : Prop := (Bad m → Bad m') ∧ (makes → Bad m')

private theorem fails {m : Messages} {v} {x} (h : alloc.vec.Vec.push m.failures x = ok v) (p : Prop) : Keeps m { m with failures := v } p := by
  have : Bad { m with failures := v } := .inl (by simp [pushed h])
  exact ⟨fun _ => this,fun _ => this⟩

private theorem waits {m : Messages} {v} {sites : Option Locations} {index b} (h : messages.pend m.pending sites index b = ok v) :
    Keeps m { m with pending := v } (b = 0#u8 ∧ ∃ l, sites = some l ∧ l.sites.val ≠ []) := by
  obtain ⟨ts,all,each,len⟩ := pend_exact h
  refine ⟨?_,?_⟩
  · rintro (a | a | ⟨p,mem,z⟩)
    · exact .inl a
    · exact .inr (.inl a)
    · exact .inr (.inr ⟨p,by rw [all]; exact List.mem_append_left _ mem,z⟩)
  · rintro ⟨rfl,l,is,some_⟩
    cases ts with
    | nil => have := len l is; simp at this; exact absurd this.symm (by simpa using some_)
    | cons t ts => exact .inr (.inr ⟨t,by rw [all]; simp,each t (by simp)⟩)

/-- In GNU mode, a name with default visibility that is an error and has a place in an object leaves an error, and no error is lost. -/
private theorem ordinary_keeps {c : Context (σ := σ)} {u : Undefined (σ := σ)} {m m' : Messages} (gnu : c.ld_lld = false) (ran : messages.ordinary c u m = ok m') :
    Keeps m m' (u.action = .Fail ∧ ∃ l, u.sites = some l ∧ l.sites.val ≠ []) := by
  unfold messages.ordinary at ran
  peel ran with listed is
  cases listed with
  | true =>
    simp only [ite_true,gnu,Bool.false_eq_true,ite_false] at ran
    peel ran with i bucket
    peel ran with v pend
    cases same ran
    refine ⟨(waits pend).1,fun ⟨act,there⟩ => (waits pend).2 ⟨?_,there⟩⟩
    rw [act] at bucket
    exact (same bucket).symm
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    cases act : u.action with
    | Fail =>
      simp only [act] at ran
      peel ran with o place
      peel ran with v push
      cases same ran
      exact fails push _
    | Warn | ReportOnly =>
      simp only [act] at ran
      peel ran with s text
      peel ran with s1 needed
      peel ran with s2 deref
      peel ran with s3 add
      peel ran with v push
      cases same ran
      exact ⟨id,fun h => absurd h.1 (by simp)⟩

/-- In GNU mode, a hidden name that a live relocation uses leaves an error, and no error is lost. -/
private theorem hidden_keeps {c : Context (σ := σ)} {u : Undefined (σ := σ)} {kind} {m m' : Messages} (gnu : c.ld_lld = false) (ran : messages.hidden c u kind m = ok m') :
    Keeps m m' (u.live = true) := by
  unfold messages.hidden at ran
  simp only [gnu,Bool.false_eq_true,ite_false] at ran
  cases live : u.live with
  | true =>
    simp only [live,ite_true] at ran
    peel ran with s named
    peel ran with sym displayed
    peel ran with v pend
    peel ran with a e3
    peel ran with a1 e4
    peel ran with a2 e5
    peel ran with s1 e6
    peel ran with s2 e7
    peel ran with v1 push
    cases same ran
    have : Bad { m with pending := v, hidden := v1 } := .inr (.inl (by simp [pushed push]))
    exact ⟨fun _ => this,fun _ => this⟩
  | false =>
    simp only [live,Bool.false_eq_true,ite_false] at ran
    peel ran with s named
    peel ran with b e8
    cases b with
    | true => cases same ran; exact ⟨id,fun h => by simp at h⟩
    | false =>
      simp only [Bool.false_eq_true,ite_false] at ran
      peel ran with sym displayed
      peel ran with v pend
      peel ran with a e3
      peel ran with a1 e4
      peel ran with a2 e5
      peel ran with s1 e6
      peel ran with s2 e7
      peel ran with v1 push
      cases same ran
      have : Bad { m with pending := v, hidden := v1 } := .inr (.inl (by simp [pushed push]))
      exact ⟨fun _ => this,fun h => by simp at h⟩

abbrev Errors := alloc.vec.Vec bald_args_diagnostics.ResolveError

private theorem failures_run (s : Slice (Option (Std.Usize × Std.Usize × Std.U64) × messages.Failure (σ := σ)))
    {c : Context (σ := σ)} {limit lc b oc} : ∀ (xs : List _) (i : Nat) (n : Std.Usize) {errors out : Errors} {group},
    s.val.drop i = xs → messages.failures_loop c ⟨⟨s,i⟩,n⟩ lc b oc s limit errors group = ok out →
    errors.val.length + xs.length ≤ out.val.length
  | [],i,n,errors,out,group,rest,ran => by
    have next := LoopRounds.noItem s i rest
    unfold messages.failures_loop at ran
    rw [loop.eq_1] at ran
    simp only [messages.failures_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,uncurry,bind_ok,bind_tc_ok] at ran
    cases same ran; simp
  | x :: xs,i,n,errors,out,group,rest,ran => by
    obtain ⟨next,rest,_⟩ := LoopRounds.item s i x xs rest
    unfold messages.failures_loop at ran
    rw [loop.eq_1] at ran
    simp only [messages.failures_loop.body,core.iter.adapters.enumerate.IteratorEnumerate.next,next,uncurry,bind_ok,bind_tc_ok] at ran
    peel ran with r round
    peel round with e number
    peel number with m plus
    cases same number
    peel round with remaining room
    peel round with tail indexed
    peel round with pair got
    peel round with v push
    cases same round
    have step := failures_run s xs (i+1) m rest ran
    rw [pushed push, List.length_append] at step
    simp only [List.length_cons, List.length_nil] at step ⊢
    omega

private theorem hidden_run {it xs} (h : (core.iter.traits.iterator.IteratorVecIntoIter String).Yields it xs) :
    ∀ {errors out : Errors}, messages.conclude_loop0 it errors = ok out → errors.val.length + xs.length ≤ out.val.length := by
  induction h with
  | nil stop =>
    intro errors out ran
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold messages.conclude_loop0 at ran
    rw [loop.eq_1] at ran
    simp only [messages.conclude_loop0.body,stop,uncurry,bind_ok,bind_tc_ok] at ran
    cases same ran; simp
  | @cons s rest x xs next _ ih =>
    intro errors out ran
    have next : alloc.vec.into_iter.IteratorIntoIter.next s = _ := next
    unfold messages.conclude_loop0 at ran
    rw [loop.eq_1] at ran
    peel ran with r round
    unfold messages.conclude_loop0.body at round
    dsimp only at round
    rw [next] at round
    simp only [uncurry,bind_ok,bind_tc_ok] at round
    peel round with o e1
    peel round with v push
    cases same round
    have := ih ran
    rw [pushed push] at this
    simp at this ⊢; omega

private theorem references_run {c : Context (σ := σ)} {limit lc b oc all} {it} {xs : List Pending} (h : (core.iter.traits.iterator.IteratorVecIntoIter Pending).Yields it xs) :
    ∀ {errors out : Errors} {w r last w' r'}, messages.references_loop c it lc b oc limit errors w r last all = ok (out,w',r') →
      errors.val.length ≤ out.val.length ∧ ((∃ p ∈ xs, p.2.2.2 = 0#u8) → out.val ≠ []) := by
  induction h with
  | nil stop =>
    intro errors out w r last w' r' ran
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold messages.references_loop at ran
    rw [loop.eq_1] at ran
    simp only [messages.references_loop.body,stop,uncurry,bind_ok,bind_tc_ok] at ran
    cases same ran; simp
  | @cons s rest x xs next _ ih =>
    intro errors out w r last w' r' ran
    have next : alloc.vec.into_iter.IteratorIntoIter.next s = _ := next
    unfold messages.references_loop at ran
    rw [loop.eq_1] at ran
    peel ran with y round
    obtain ⟨site,number,index,bucket⟩ := x
    have step : ∃ e1 w1 r1 l1, y = cont (rest,e1,w1,r1,l1) ∧ errors.val.length ≤ e1.val.length ∧ (bucket = 0#u8 → e1.val ≠ []) := by
      unfold messages.references_loop.body at round
      dsimp only at round
      rw [next] at round
      simp only [uncurry,bind_ok,bind_tc_ok] at round
      split at round
      · split at round
        · peel round with s1 a
          peel round with re b
          peel round with v push
          cases same round
          exact ⟨_,_,_,_,rfl,by simp [pushed push],fun _ => by simp [pushed push]⟩
        · peel round with i1 a
          peel round with g b
          peel round with s1 c1
          peel round with nm d
          peel round with s2 e
          peel round with tx f
          peel round with tx' f'
          have here : tx'.2.1 = rest := by
            split at f'
            · peel f' with g1 q1
              peel f' with o1 q2
              peel f' with t2 q3
              cases same f'; rfl
            · cases same f'; rfl
          obtain ⟨l2,it2,text1⟩ := tx'
          obtain rfl : it2 = rest := here
          split at round
          · peel round with re b'
            peel round with v push
            cases same round
            exact ⟨_,_,_,_,rfl,by simp [pushed push],fun _ => by simp [pushed push]⟩
          · peel round with v push
            cases same round
            exact ⟨_,_,_,_,rfl,Nat.le_refl _,fun h => absurd h (by decide)⟩
          · rename_i n0 n1
            peel round with v push
            cases same round
            exact ⟨_,_,_,_,rfl,Nat.le_refl _,fun h => absurd h n0⟩
      · peel round with i1 a
        peel round with g b
        peel round with s1 c1
        peel round with nm d
        peel round with s2 e
        peel round with tx f
        peel round with tx' f'
        have here : tx'.2.1 = rest := by
          split at f'
          · peel f' with g1 q1
            peel f' with o1 q2
            peel f' with t2 q3
            cases same f'; rfl
          · cases same f'; rfl
        obtain ⟨l2,it2,text1⟩ := tx'
        obtain rfl : it2 = rest := here
        split at round
        · peel round with re b'
          peel round with v push
          cases same round
          exact ⟨_,_,_,_,rfl,by simp [pushed push],fun _ => by simp [pushed push]⟩
        · peel round with v push
          cases same round
          exact ⟨_,_,_,_,rfl,Nat.le_refl _,fun h => absurd h (by decide)⟩
        · rename_i n0 n1
          peel round with v push
          cases same round
          exact ⟨_,_,_,_,rfl,Nat.le_refl _,fun h => absurd h n0⟩
    obtain ⟨e1,w1,r1,l1,rfl,grow,zero⟩ := step
    obtain ⟨more,rest_⟩ := ih ran
    refine ⟨Nat.le_trans grow more,?_⟩
    rintro ⟨p,mem,z⟩
    rcases List.mem_cons.mp mem with rfl | mem
    · have := List.length_pos_iff.mpr (zero z)
      exact List.length_pos_iff.mp (by omega)
    · exact rest_ ⟨p,mem,z⟩

/-- In GNU mode, `conclude` hands over an error for every message that is one, and keeps those that were there. -/
theorem conclude_keeps {c : Context (σ := σ)} {m : Messages} {errors out : Errors} (gnu : c.ld_lld = false) (ran : messages.conclude c m errors = ok out)
    (bad : errors.val ≠ [] ∨ Bad m) : out.val ≠ [] := by
  unfold messages.conclude at ran
  simp only [lift,uncurry,bind_ok,bind_tc_ok,gnu,Bool.false_eq_true,ite_false] at ran
  peel ran with s1 a
  peel ran with s3 b
  peel ran with limit d
  peel ran with e1 fails
  peel ran with s5 sorted
  peel ran with t refs
  obtain ⟨e2,v4,v5⟩ := t
  peel ran with it start
  cases same start
  peel ran with e3 hid
  peel ran with it1 start
  peel ran with u1 warns
  peel ran with it2 start
  peel ran with u2 reports
  cases same ran
  have one : errors.val.length + m.failures.val.length ≤ e1.val.length := by
    unfold messages.failures at fails
    peel fails with group made
    peel fails with i start
    cases same start
    peel fails with iter enum
    cases same enum
    have added := failures_run m.failures.deref _ 0 _ rfl fails
    simpa [alloc.vec.Vec.deref] using added
  have two : e1.val.length ≤ e2.val.length ∧ ((∃ p ∈ m.pending.val, p.2.2.2 = 0#u8) → e2.val ≠ []) := by
    have spec := core.slice.Slice.sort_unstable_by_key.spec _ _ (alloc.vec.Vec.deref_mut m.pending).1 () _ sorts
    rw [sorted] at spec
    simp only [WP.spec_ok] at spec
    unfold messages.references at refs
    dsimp only at refs
    peel refs with all all_
    peel refs with it start
    cases same start
    obtain ⟨x,y⟩ := references_run (core.iter.traits.iterator.Iterator.Yields.ofVec _) refs
    refine ⟨x,fun ⟨p,mem,z⟩ => y ⟨p,?_,z⟩⟩
    exact spec.1.mem_iff.mpr mem
  have three := hidden_run (core.iter.traits.iterator.Iterator.Yields.ofVec _) hid
  have pos {α : Type} {l : List α} (h : l ≠ []) : 0 < l.length := List.length_pos_iff.mpr h
  apply List.length_pos_iff.mp
  rcases bad with bad | bad | bad | bad
  · have := pos bad; omega
  · have := pos bad; omega
  · have := pos bad; omega
  · have := pos (two.2 bad); omega

/-- Use the same ignored names for every candidate in one diagnosis. -/
def is_ignored (names : Slice String) (text : Slice Std.U8) : Result Bool := do
  let set ← ignored_names names
  ignores set text

theorem none_ignored (text : Slice Std.U8) : is_ignored (Slice.new _) text = ok false := by
  have empty : (Slice.new String).val = [] := rfl
  simp [is_ignored,ignored_names,core.slice.Slice.is_empty,empty,ignores]

/-- This link refuses an undefined name of this visibility that something uses: the name is hidden, or no option waives it. -/
def Refuses (action : bald_args_elf.UndefAction) (unresolved : bald_args_elf.Unresolved) (ignored : Slice String) (g : bald_resolve_types.Global (σ := σ)) (visibility : Std.U8) : Prop :=
  visibility ≠ 0#u8 ∨ action = .Fail ∧ unresolved ≠ .IgnoreAll ∧ unresolved ≠ .IgnoreInObjectFiles ∧
    ∀ text, bald_resolve_types.Global.impl.name g = ok text → is_ignored ignored text = ok false

private abbrev Candidate := bald_input_types.GlobalId × Option bald_resolve_types.StrongReference × Std.U8

/-- A candidate that must end the link. -/
private structure Doomed (globals : Slice (bald_resolve_types.Global (σ := σ))) (action unresolved ignored) (referenced : std.collections.hash.map.HashMap bald_input_types.GlobalId Std.Usize)
    (locations : std.collections.hash.map.HashMap bald_input_types.GlobalId Locations) (c : Candidate) : Prop where
  strong : c.2.1.isSome = true
  global : ∃ g, globals.val[(show Std.U32 from c.1).val]? = some g ∧ g.rank = 0#u8 ∧ Refuses action unresolved ignored g c.2.2
  live : ∃ file, look referenced c.1 = some file ∧ file.val < 2^32
  placed : ∃ l, look locations c.1 = some l ∧ l.sites.val ≠ []

private theorem got {V : Type} (m : std.collections.hash.map.HashMap bald_input_types.GlobalId V) (k : bald_input_types.GlobalId) :
    std.collections.hash.map.HashMap.get (core.borrow.Borrow.Blanket bald_input_types.GlobalId) bald_input_types.GlobalId.Insts.CoreCmpEq m k = ok (look m k) :=
  std.collections.hash.map.HashMap.get.spec (core.borrow.Borrow.Blanket _) _ m k id (fun _ _ => rfl) (fun _ => rfl)

private theorem candidates_run {diagnostics globals files ignored referenced discarded locations lc oc gc shared unresolved action} {it} {cs : List Candidate}
    {set} (built : ignored_names ignored = ok set)
    (h : (core.iter.traits.iterator.IteratorVecIntoIter Candidate).Yields it cs) :
    ∀ {strong strong' : alloc.vec.Vec bald_input_types.GlobalId} {errors out : Errors} {m m' : Messages (σ := σ)},
      diagnose_undefined_loop1 (σ := σ) it diagnostics globals files strong errors referenced discarded locations lc false oc set false gc shared unresolved action
        m.warnings m.reports m.failures m.pending m.hidden = ok (strong',out,m'.warnings,m'.reports,m'.failures,m'.pending,m'.hidden) →
      ((errors.val ≠ [] ∨ Bad m) ∨ ∃ c ∈ cs, Doomed globals action unresolved ignored referenced locations c) → out.val ≠ [] ∨ Bad m' := by
  induction h with
  | nil stop =>
    intro strong strong' errors out m m' ran bad
    have stop : alloc.vec.into_iter.IteratorIntoIter.next _ = _ := stop
    unfold diagnose_undefined_loop1 at ran
    rw [loop.eq_1] at ran
    simp only [diagnose_undefined_loop1.body,stop,uncurry,bind_ok,bind_tc_ok] at ran
    cases m; cases m'
    cases same ran
    rcases bad with bad | ⟨_,mem,_⟩
    · exact bad
    · cases mem
  | @cons s rest x xs next _ ih =>
    intro strong strong' errors out m m' ran bad
    have next : alloc.vec.into_iter.IteratorIntoIter.next s = _ := next
    unfold diagnose_undefined_loop1 at ran
    rw [loop.eq_1] at ran
    peel ran with y round
    obtain ⟨index,reference,visibility⟩ := x
    have step : ∃ s1 e1, ∃ m1 : Messages (σ := σ), y = cont (rest,s1,e1,m1.warnings,m1.reports,m1.failures,m1.pending,m1.hidden) ∧ (errors.val ≠ [] ∨ Bad m → e1.val ≠ [] ∨ Bad m1) ∧
        (Doomed globals action unresolved ignored referenced locations (index,reference,visibility) → e1.val ≠ [] ∨ Bad m1) := by
      unfold diagnose_undefined_loop1.body at round
      dsimp only at round
      rw [next] at round
      simp only [uncurry,bind_ok,bind_tc_ok] at round
      peel round with i number
      cases same number
      peel round with g at_
      have global {g'} (is : globals.val[(show Std.U32 from index).val]? = some g') : g' = g :=
        same ((bald_undefined_collect.indexed (by simpa using is)).symm.trans at_)
      split at round
      · rename_i rank
        cases same round
        refine ⟨_,_,m,rfl,id,fun ⟨_,⟨g',is,zero,_⟩,_,_⟩ => ?_⟩
        rw [← global is,zero] at rank
        simp [bald_resolve_types.RANK_UNDEF] at rank
      rename_i rank
      peel round with o1 get1
      cases same ((got referenced index).symm.trans get1)
      peel round with live copy
      cases same copy
      peel round with text spelt
      peel round with o2 find
      peel round with b5 ign
      peel round with b6 gone
      peel round with v decided
      have verdict_ (d : Doomed globals action unresolved ignored referenced locations (index,reference,visibility)) :
          (∃ o, v = .Undefined o .Fail) ∧ (look referenced index).isSome = true ∧ ∃ l, look locations index = some l ∧ l.sites.val ≠ [] := by
        obtain ⟨some_,⟨g',is,_,refuses⟩,⟨file,live,few⟩,placed⟩ := d
        obtain rfl := global is
        dsimp only at some_ refuses live placed
        obtain ⟨r,rfl⟩ := Option.isSome_iff_exists.mp some_
        refine ⟨?_,by rw [live]; rfl,placed⟩
        rcases refuses with hidden | ⟨act,a,b,spell⟩
        · obtain ⟨o,is⟩ := UndefinedVerdict.hidden_refused (r := r) (policy := ⟨false,gc,shared,unresolved,action⟩) (n := ⟨visibility,_,_⟩) (uses := ⟨look referenced index,_⟩) rfl hidden few live
          exact ⟨o,same (decided.symm.trans is)⟩
        · have waived := spell _ spelt
          simp only [is_ignored,built,bind_ok,bind_tc_ok] at waived
          have := same (ign.symm.trans waived)
          subst this
          obtain ⟨o,is⟩ := UndefinedVerdict.live_refused (r := r) (policy := ⟨false,gc,shared,unresolved,action⟩) (n := ⟨visibility,_,false⟩) (uses := ⟨look referenced index,_⟩) ⟨act,⟨a,b⟩,rfl⟩ few live
          exact ⟨o,same (decided.symm.trans is)⟩
      cases v with
      | Accepted =>
        cases same round
        refine ⟨_,_,m,rfl,id,fun d => ?_⟩
        obtain ⟨⟨_,no⟩,_⟩ := verdict_ d; cases no
      | Dropped =>
        dsimp only at round
        peel round with b7 weak
        split at round
        · peel round with s1 push
          cases same round
          refine ⟨_,_,m,rfl,id,fun d => ?_⟩
          obtain ⟨⟨_,no⟩,_⟩ := verdict_ d; cases no
        · cases same round
          refine ⟨_,_,m,rfl,id,fun d => ?_⟩
          obtain ⟨⟨_,no⟩,_⟩ := verdict_ d; cases no
      | Unrooted file =>
        dsimp only at round
        peel round with re made
        peel round with e1 push
        cases same round
        exact ⟨_,_,m,rfl,fun _ => .inl (by simp [pushed push]),fun _ => .inl (by simp [pushed push])⟩
      | Undefined origin act =>
        dsimp only at round
        peel round with sites get2
        cases same ((got locations index).symm.trans get2)
        split at round
        · peel round with s3 kind
          peel round with m1 told
          cases same round
          have keeps := hidden_keeps rfl told
          refine ⟨_,_,m1,rfl,Or.imp_right keeps.1,fun d => .inr (keeps.2 ?_)⟩
          exact (verdict_ d).2.1
        · peel round with m1 told
          cases same round
          have keeps := ordinary_keeps rfl told
          refine ⟨_,_,m1,rfl,Or.imp_right keeps.1,fun d => .inr (keeps.2 ?_)⟩
          obtain ⟨⟨o,is⟩,_,placed⟩ := verdict_ d
          cases is
          exact ⟨rfl,placed⟩
    obtain ⟨s1,e1,m1,rfl,keep,make⟩ := step
    refine ih (m := m1) (m' := m') ran ?_
    rcases bad with bad | ⟨c,mem,doomed⟩
    · exact .inl (keep bad)
    · rcases List.mem_cons.mp mem with rfl | mem
      · exact .inl (make doomed)
      · exact .inr ⟨c,mem,doomed⟩

private theorem marks_run {s : Slice Candidate} : ∀ (cs : List Candidate) (i : Nat) {marks out : alloc.vec.Vec Bool}, s.val.drop i = cs → diagnose_undefined_loop0 ⟨s,i⟩ marks = ok out →
    (∀ k : Nat, marks.val[k]? = some true → out.val[k]? = some true) ∧ ∀ c ∈ cs, out.val[(show Std.U32 from c.1).val]? = some true
  | [],i,marks,out,left,ran => by
    have next := LoopRounds.noItem s i left
    unfold diagnose_undefined_loop0 at ran
    rw [loop.eq_1] at ran
    simp only [diagnose_undefined_loop0.body,next,uncurry,bind_ok,bind_tc_ok] at ran
    cases same ran
    exact ⟨fun _ h => h,by simp⟩
  | c :: cs,i,marks,out,left,ran => by
    obtain ⟨next,left,_⟩ := LoopRounds.item s i c cs left
    unfold diagnose_undefined_loop0 at ran
    rw [loop.eq_1] at ran
    peel ran with y round
    unfold diagnose_undefined_loop0.body at round
    dsimp only at round
    rw [next] at round
    simp only [uncurry,bind_ok,bind_tc_ok] at round
    peel round with n number
    cases same number
    rw [alloc.vec.Vec.index_mut_slice_index] at round
    unfold alloc.vec.Vec.index_mut_usize at round
    peel round with p put
    peel put with old at_
    cases same put
    cases same round
    have there : (show Std.U32 from c.1).val < marks.val.length := by
      by_contra out_
      have : marks.val[(show Std.U32 from c.1).val]? = none := List.getElem?_eq_none (by omega)
      unfold alloc.vec.Vec.index_usize at at_
      split at at_
      · simp at at_
      · rename_i e
        have e : marks.val[(show Std.U32 from c.1).val]? = some old := by rw [← same at_]; simpa using e
        rw [this] at e; cases e
    obtain ⟨keep,all⟩ := marks_run cs (i+1) left ran
    have set_ (k : Nat) : (marks.set (UScalar.cast .Usize (show Std.U32 from c.1)) true).val[k]? = if (show Std.U32 from c.1).val = k then some true else marks.val[k]? := by
      simp [alloc.vec.Vec.set,List.getElem?_set,there]
    refine ⟨fun k h => keep k ?_,fun d mem => ?_⟩
    · rw [show (marks.set (UScalar.cast .Usize c.1) true).val[k]? = _ from set_ k]; split <;> trivial
    · rcases List.mem_cons.mp mem with rfl | mem
      · refine keep _ ?_
        rw [show (marks.set (UScalar.cast .Usize d.1) true).val[_]? = _ from set_ _]; simp
      · exact all d mem

/-- What `collect` gets. `marks` says which globals are candidates. -/
def seen (globals : Slice (bald_resolve_types.Global (σ := σ))) (file_globals : Slice (Slice bald_input_types.GlobalId)) (inputs : UndefinedDiagnosticInputs (σ := σ)) (marks : Slice Bool) (need_dead : Bool) :
    bald_undefined_collect.Inputs (σ := σ) :=
  { files := inputs.files, file_globals, globals, discarded := inputs.discarded, candidate := marks, script := inputs.script, ld_lld := inputs.ld_lld, need_dead, debug := inputs.debug }

/-- A relocation that the output keeps names this global. -/
structure Used (globals : Slice (bald_resolve_types.Global (σ := σ))) (file_globals : Slice (Slice bald_input_types.GlobalId)) (inputs : UndefinedDiagnosticInputs (σ := σ)) (g : bald_input_types.GlobalId) where
  file : Nat
  object : bald_input_types.ObjectFile (σ := σ)
  is_file : inputs.files.val[file]? = some object
  /-- The records of the file can be read. -/
  readable : ∀ sec table, bald_input_types.ObjectFile.relas_for object sec = ok (.Ok table) → ∃ rs, bald_undefined_collect.Reads object sec rs
  sec : Std.Usize
  inside : sec.val < object.sections.val.length
  placed : ∀ marks need_dead noload, bald_undefined_collect.droppable (seen globals file_globals inputs marks need_dead) = ok noload →
    bald_undefined_collect.Placed (seen globals file_globals inputs marks need_dead) noload (bald_undefined_collect.numbered file) object sec
  relocations : List bald_elf_abi.Rela
  reads : bald_undefined_collect.Reads object sec relocations
  relocation : bald_elf_abi.Rela
  mem : relocation ∈ relocations
  names : bald_undefined_collect.Names file_globals file object relocation g

/-- All uses of undefined names fit in memory. -/
def Room (globals : Slice (bald_resolve_types.Global (σ := σ))) (file_globals : Slice (Slice bald_input_types.GlobalId)) (inputs : UndefinedDiagnosticInputs (σ := σ)) : Prop :=
  ∀ marks need_dead has noload files, bald_undefined_collect.Read (seen globals file_globals inputs marks need_dead) has noload files →
    (bald_undefined_collect.joined 0 files.val).length ≤ Std.Usize.max

private theorem listed_refused {par diagnostics candidates globals file_globals} {inputs : UndefinedDiagnosticInputs (σ := σ)} {strong strong'} {errors out : Errors} (gnu : inputs.ld_lld = false)
    (ran : diagnose_undefined par diagnostics candidates globals file_globals inputs strong errors = ok (strong',out)) (room : Room globals file_globals inputs)
    (few : inputs.files.val.length ≤ 2^32) {c : Candidate} (mem : c ∈ candidates.val) (some_ : c.2.1.isSome = true)
    {g} (is : globals.val[(show Std.U32 from c.1).val]? = some g) (rank : g.rank = 0#u8) (refuses : Refuses inputs.undef_action inputs.unresolved inputs.ignore_unresolved g c.2.2)
    (used : Used globals file_globals inputs c.1) : out.val ≠ [] := by
  unfold diagnose_undefined at ran
  peel ran with none_ empty
  have : none_ = false := by
    cases none_ with
    | false => rfl
    | true =>
      have : candidates.val = [] := by simpa [alloc.vec.Vec.is_empty] using empty
      rw [this] at mem; cases mem
  subst this
  simp only [Bool.false_eq_true,ite_false] at ran
  peel ran with marks0 made
  peel ran with it start
  cases same start
  peel ran with marks marked
  peel ran with i1 start
  cases same start
  peel ran with p any
  obtain ⟨need_dead,_⟩ := p
  peel ran with t collected
  obtain ⟨referenced,discarded,locations⟩ := t
  peel ran with lc lines
  peel ran with oc made
  peel ran with set built
  peel ran with m0 start
  peel ran with it1 into
  cases same into
  peel ran with t looped
  obtain ⟨strong1,errors1,w,r,f,p,h⟩ := t
  let m : Messages (σ := σ) := ⟨w,r,f,p,h⟩
  peel ran with errors2 concluded
  obtain ⟨_,rfl⟩ : strong1 = strong' ∧ errors2 = out := by simpa using same ran
  have mark := (marks_run _ 0 rfl marked).2 c (by simpa [alloc.vec.Vec.deref] using mem)
  obtain ⟨n,obj,is_file,readable,sec,inside,placed,rs,reads,r,r_mem,names⟩ := used
  obtain ⟨file,l,first,small,all,places⟩ := bald_undefined_collect.use_collected (inputs := seen globals file_globals inputs marks.deref need_dead) gnu collected
    (fun files ⟨has,noload,read⟩ => room _ _ has noload files read) is_file readable inside (placed _ _) reads r_mem names (by simpa [seen,alloc.vec.Vec.deref] using mark)
  have small : file.val < inputs.files.val.length := small
  rw [gnu] at looped
  have := candidates_run (m := m0) (m' := m) built (core.iter.traits.iterator.Iterator.Yields.ofVec _) looped (.inr ⟨c,mem,some_,⟨g,is,rank,refuses⟩,⟨file,first,by omega⟩,⟨l,all,places⟩⟩)
  exact conclude_keeps gnu concluded this

/-- **A link that uses an undefined name fails.** In GNU mode, a name that nothing defines and that an object needs ends the link with an error if a relocation that the output keeps
names it, unless an option waives such names. No option waives a hidden name. -/
theorem undefined_refused {par diagnostics} {resolution : bald_resolve_types.Resolution (σ := σ)} {inputs : UndefinedDiagnosticInputs (σ := σ)} {result after back}
    (gnu : inputs.ld_lld = false) (final : inputs.relocatable = false) (ran : diagnose_live_undefined par diagnostics resolution inputs = ok (result,after,back))
    (room : Room resolution.globals.deref resolution.file_globals.deref inputs) (few : resolution.globals.val.length < 2^32) (few_files : inputs.files.val.length ≤ 2^32)
    {id : bald_input_types.GlobalId} {g} (is : resolution.globals.val[(show Std.U32 from id).val]? = some g)
    (listed : id ∈ resolution.undefined.val ∨ resolution.undefined_tail.val ≤ (show Std.U32 from id).val)
    (rank : g.rank = 0#u8) (undefined : g.def = .WeakUndef) (needed : g.strong ≠ 0#u32)
    (refuses : Refuses inputs.undef_action inputs.unresolved inputs.ignore_unresolved g g.visibility)
    (used : Used resolution.globals.deref resolution.file_globals.deref inputs id) : ∃ e, result = .Err e := by
  unfold diagnose_live_undefined at ran
  peel ran with s e1
  peel ran with refused e2
  peel ran with b e3
  peel ran with b1 e4
  peel ran with candidates chosen
  peel ran with r e5
  peel ran with errors e6
  peel ran with t diagnosed
  obtain ⟨strong,out⟩ := t
  peel ran with b2 empty
  have picked := bald_undefined_collect.candidates.candidates_exact (by simpa [alloc.vec.Vec.deref] using few) final chosen
  have place : (show Std.U32 from id).val ∈ resolution.undefined.deref.val.map (fun c => (show Std.U32 from c).val) ++
      List.range' resolution.undefined_tail.val (resolution.globals.deref.val.length - resolution.undefined_tail.val) := by
    refine List.mem_append.mpr ?_
    rcases listed with mem | past
    · exact .inl (List.mem_map.mpr ⟨id,by simpa [alloc.vec.Vec.deref] using mem,rfl⟩)
    · have small : (show Std.U32 from id).val < resolution.globals.deref.val.length := by simpa [alloc.vec.Vec.deref] using (List.getElem?_eq_some_iff.mp is).1
      exact .inr (List.mem_range'_1.mpr ⟨past,by rw [Nat.add_sub_of_le (Nat.le_of_lt (Nat.lt_of_le_of_lt past small))]; exact small⟩)
  obtain ⟨c,mem,number,some_,shown⟩ := bald_undefined_collect.candidates.strong_found picked (i := (show Std.U32 from id).val) (g := g) place (by simpa [alloc.vec.Vec.deref] using is) rank undefined needed (fun _ => gnu)
  have same_ : c.1 = id := UScalar.eq_of_val_eq number
  have bad := listed_refused gnu diagnosed room few_files mem some_ (g := g) (by rw [same_]; simpa [alloc.vec.Vec.deref] using is) rank (by rw [shown]; exact refuses) (by rw [same_]; exact used)
  cases b2 with
  | true => exact absurd (by simpa [alloc.vec.Vec.is_empty] using empty) bad
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    peel ran with s6 e7
    peel ran with e e8
    have := same ran
    simp only [Prod.mk.injEq] at this
    exact ⟨e,this.1.symm⟩

#print axioms pend_exact
#print axioms conclude_keeps
#print axioms undefined_refused
end bald_undefined_diagnose
