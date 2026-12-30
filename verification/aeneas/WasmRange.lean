import WasmMemoryValues
import Straight

/-! Where the data of a section is, for `__start_`, `__stop_`, `__rodata_start` and `__rodata_end`. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_memory_values
open Aeneas.Std.core.iter.traits.iterator (Iterator)
namespace WasmRange
variable {I J S : Type}

abbrev Key := Std.Usize × Std.Usize
abbrev Row := Str × Bool × Key
abbrev Range := Std.U64 × Std.U64
abbrev Table := hashbrown_1.map.HashMap Str (Option Range) foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

/-! ## The table -/

/-- What a table has for a name: the entry that was put there last. -/
def look (m : Table) (q : Str) : Option (Option Range) := (List.find? (fun e : Str × Option Range => decide (q = e.1)) m).map (·.2)

private theorem get_ok (m : Table) (q : Str) : hashbrown_1.map.HashMap.get (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
    (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator Str.Insts.CoreHashHash
    (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)) m q = ok (look m q) := by
  unfold hashbrown_1.map.HashMap.get look
  induction (m : List (Str × Option Range)) with
  | nil => rfl
  | cons e m ih =>
    rw [List.foldr_cons,ih]
    simp only [equivalent.Equivalent.Blanket.equivalent,Shared0T.Insts.CoreBorrowBorrow.borrow,bind_ok,core.str.traits.PartialEqStr.eq,List.find?_cons]
    by_cases h : q = e.1 <;> simp [h]

private theorem insert_ok (m : Table) (k : Str) (v : Option Range) : ∃ old, hashbrown_1.map.HashMap.insert (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
    (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m k v = ok (old,(k,v)::m) := by
  unfold hashbrown_1.map.HashMap.insert
  suffices h : ∀ m : List (Str × Option Range), ∃ old, m.foldr (fun (e : Str × Option Range) rest => do
      let same ← (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq).partialEqInst.eq k e.1
      if same then ok (some e.2) else rest) (ok none) = ok old by
    obtain ⟨old,h⟩ := h m
    exact ⟨old,by rw [h]; simp only [bind_ok]⟩
  intro m
  induction m with
  | nil => exact ⟨none,rfl⟩
  | cons e m ih =>
    obtain ⟨old,ih⟩ := ih
    rw [List.foldr_cons,ih]
    by_cases h : k = e.1
    · exact ⟨some e.2,by simp [core.cmp.impls.PartialEqShared.eq,core.str.traits.PartialEqStr.eq,h]⟩
    · exact ⟨old,by simp [core.cmp.impls.PartialEqShared.eq,core.str.traits.PartialEqStr.eq,h]⟩

private theorem look_cons (m : Table) (k q : Str) (v : Option Range) :
    look (((k,v)::m : List (Str × Option Range)) : Table) q = if q = k then some v else look m q := by
  unfold look
  rw [List.find?_cons]
  by_cases h : q = k <;> simp [h]

/-! ## The section of a segment -/

/-- The section that bounds count a segment for: one without a name for all read-only data, and none for thread-locals and other names
that C could not spell. -/
def sectionOf (label : Str) (tls : Bool) : Option Str :=
  if (toStr ".rodata").val <+: label.val then some (toStr "")
  else if (toStr ".").val <+: label.val ∨ label.val = [] ∨ tls = true then none else some label

theorem starts_ok (label p : Str) :
    core.str.Str.starts_with core.str.pattern.PatternStr label p = ok (decide (p.val <+: label.val)) := by
  unfold core.str.Str.starts_with
  congr 1
  rw [Bool.eq_iff_iff,decide_eq_true_eq,← List.isPrefixOf_iff_prefix]
  simp only [core.str.pattern.width,Option.isSome_map,List.find?_cons,List.find?_nil]
  split <;> simp_all

private theorem dot (label : Str) : core.str.Str.starts_with core.str.pattern.PatternChar label '.' =
    core.str.Str.starts_with core.str.pattern.PatternStr label (toStr ".") := by
  unfold core.str.Str.starts_with
  rfl

theorem section_ok (label : Str) (tls : Bool) : range.«section» label tls = ok (sectionOf label tls) := by
  unfold range.«section» sectionOf
  rw [starts_ok,dot,starts_ok]
  simp only [bind_ok,core.str.Str.is_empty,decide_eq_true_eq,List.isEmpty_iff]
  split
  · rfl
  · split
    · next h => rw [ite_eq_left (.inl h)]
    · next h =>
      split
      · next e => rw [ite_eq_left (.inr (.inl e))]
      · next e => cases tls <;> simp [h,e]

/-! ## Ranges -/

/-- The smallest range around some others. -/
def Around (r : Option Range) (spans : List (Nat × Nat)) : Prop := match r with
  | none => spans = []
  | some (a,b) => (∀ s ∈ spans, a.val ≤ s.1 ∧ s.2 ≤ b.val) ∧ (∃ s ∈ spans, s.1 = a.val) ∧ ∃ s ∈ spans, s.2 = b.val

private theorem around_ok {old : Option Range} {spans : List (Nat × Nat)} (h : Around old spans) {p q : Range} (run : range.around old p = ok q) :
    Around (some q) (spans ++ [(p.1.val,p.2.val)]) := by
  obtain ⟨a,b⟩ := p
  unfold range.around at run
  cases old with
  | none =>
    cases equal run
    cases (h : spans = [])
    exact ⟨by simp,by simp,by simp⟩
  | some r =>
    obtain ⟨c,d⟩ := r
    obtain ⟨all,⟨s,ms,es⟩,t,mt,et⟩ := h
    simp only at run
    obtain ⟨i,first,run⟩ := unbind run
    have first : i.val = min c.val a.val ∧ (i = c ∨ i = a) := by
      split at first
      · next lt => cases equal first; exact ⟨by have : c.val < a.val := lt; omega,.inl rfl⟩
      · next lt => cases equal first; exact ⟨by have : ¬c.val < a.val := lt; omega,.inr rfl⟩
    have last : ∃ e : Std.U64, q = (i,e) ∧ e.val = max d.val b.val ∧ (e = d ∨ e = b) := by
      split at run
      · next lt => cases equal run; exact ⟨d,rfl,by have : d.val > b.val := lt; omega,.inl rfl⟩
      · next lt => cases equal run; exact ⟨b,rfl,by have : ¬d.val > b.val := lt; omega,.inr rfl⟩
    obtain ⟨e,rfl,last,which⟩ := last
    refine ⟨fun x mx => ?_,?_,?_⟩
    · rcases List.mem_append.mp mx with mx | mx
      · have := all x mx; omega
      · cases List.mem_singleton.mp mx; simp only; omega
    · rcases first.2 with rfl | rfl
      · exact ⟨s,List.mem_append_left _ ms,es⟩
      · exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),rfl⟩
    · rcases which with rfl | rfl
      · exact ⟨t,List.mem_append_left _ mt,et⟩
      · exact ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),rfl⟩

/-- The segments that count for a section, by where they are. -/
def spansOf (at_ : Key → Nat × Nat) (q : Str) (rows : List Row) : List (Nat × Nat) :=
  (rows.filter fun r => sectionOf r.1 r.2.1 = some q).map fun r => at_ r.2.2

private theorem spansOf_append (at_ : Key → Nat × Nat) (q : Str) (rows : List Row) (r : Row) :
    spansOf at_ q (rows ++ [r]) = spansOf at_ q rows ++ if sectionOf r.1 r.2.1 = some q then [at_ r.2.2] else [] := by
  unfold spansOf
  rw [List.filter_append,List.map_append]
  congr 1
  by_cases h : sectionOf r.1 r.2.1 = some q <;> simp [h]

/-- **`ranges`.** Each name has the smallest range around the segments of its section, or none if there are none. -/
theorem ranges_exact {it : Iterator I Str} {i : I} {names : List Str} (named : it.Yields i names) {jt : Iterator J Row} {j : J} {rows : List Row}
    (yields : jt.Yields j rows) {inst : core.ops.function.Fn S Key Range} {span : S} {at_ : Key → Nat × Nat}
    (spans : ∀ k r, inst.call span k = ok r → at_ k = (r.1.val,r.2.val)) {v : Table} (ran : range.ranges it jt inst i j span = ok v) :
    ∀ q ∈ names, ∃ r, look v q = some r ∧ Around r (spansOf at_ q rows) := by
  unfold range.ranges at ran
  obtain ⟨m,new,ran⟩ := unbind ran
  cases equal new
  obtain ⟨m,first,ran⟩ := unbind ran
  -- Every name gets an entry without a range.
  have begun : ∀ q ∈ names, look m q = some none := by
    have go : ∀ {i names}, it.Yields i names → ∀ {m0 m : Table}, range.ranges_loop0 it i m0 = ok m → ∀ q, q ∈ names ∨ look m0 q = some none → look m q = some none := by
      intro i names named
      induction named with
      | nil step =>
        intro m0 m run q h
        rw [range.ranges_loop0,loop.eq_def] at run
        simp only [range.ranges_loop0.body,step,bind_ok,uncurry] at run
        cases equal run
        simpa using h
      | cons step rest ih =>
        intro m0 m run q h
        rename_i x xs
        rw [range.ranges_loop0,loop.eq_def] at run
        obtain ⟨old,ins⟩ := insert_ok m0 x none
        simp only [range.ranges_loop0.body,step,bind_ok,uncurry,ins] at run
        refine ih run q ?_
        rw [look_cons]
        by_cases e : q = x
        · exact .inr (by rw [ite_eq_left e])
        · rw [ite_eq_right e]
          exact h.imp_left fun h => (List.mem_cons.mp h).resolve_left e
    exact fun q mem => go named first q (.inl mem)
  have go : ∀ {j rows}, jt.Yields j rows → ∀ {before : List Row} {m0 v : Table}, range.ranges_loop1 jt inst j span m0 = ok v → ∀ q,
      (∃ r, look m0 q = some r ∧ Around r (spansOf at_ q before)) → ∃ r, look v q = some r ∧ Around r (spansOf at_ q (before ++ rows)) := by
    intro j rows yields
    induction yields with
    | nil step =>
      intro before m0 v run q h
      rw [range.ranges_loop1,loop.eq_def] at run
      simp only [range.ranges_loop1.body,step,bind_ok,uncurry] at run
      cases equal run
      rwa [List.append_nil]
    | cons step rest ih =>
      rename_i s t x xs
      obtain ⟨label,tls,key⟩ := x
      intro before m0 v run q h
      rw [range.ranges_loop1,loop.eq_def] at run
      obtain ⟨c,body,run⟩ := unbind run
      simp only [range.ranges_loop1.body,step,bind_ok,uncurry,section_ok,get_ok] at body
      obtain ⟨r,found,right⟩ := h
      rw [show before ++ (label,tls,key)::xs = (before ++ [(label,tls,key)]) ++ xs by simp]
      cases is : sectionOf label tls with
      | none =>
        rw [is] at body
        cases equal body
        exact ih run q ⟨r,found,by rw [spansOf_append]; simpa [is] using right⟩
      | some part =>
        rw [is] at body
        simp only [bind_ok] at body
        cases old_ : look m0 part with
        | none =>
          rw [old_] at body
          cases equal body
          refine ih run q ⟨r,found,?_⟩
          have : part ≠ q := by rintro rfl; rw [old_] at found; cases found
          rw [spansOf_append]
          simpa [is,this] using right
        | some old =>
          rw [old_] at body
          simp only [bind_ok] at body
          obtain ⟨p,called,body⟩ := unbind body
          obtain ⟨p1,joined,body⟩ := unbind body
          obtain ⟨_,ins⟩ := insert_ok m0 part (some p1)
          rw [ins] at body
          simp only [bind_ok] at body
          cases equal body
          refine ih run q ?_
          rw [look_cons,spansOf_append]
          by_cases e : q = part
          · subst e
            cases found.symm.trans old_
            refine ⟨some p1,by simp,?_⟩
            simp only [is,ite_true,spans _ _ called]
            exact around_ok right joined
          · refine ⟨r,by rw [ite_eq_right e]; exact found,?_⟩
            simpa [is,Ne.symm e] using right
  intro q mem
  have := go yields (before := []) ran q ⟨none,begun q mem,rfl⟩
  simpa using this

/-- **`bound`.** One end of the range. -/
theorem bound_exact {r : Option Range} {first : Bool} {empty n : Std.U64} (run : range.bound r first empty = ok n) :
    n = match r with | none => empty | some (a,b) => if first then a else b := by
  unfold range.bound at run
  cases r with
  | none => exact (equal run).symm
  | some p => cases first <;> exact (equal run).symm

#print axioms section_ok
#print axioms ranges_exact
#print axioms bound_exact
end WasmRange
