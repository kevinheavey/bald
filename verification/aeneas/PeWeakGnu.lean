import PeWeakClaim
import IteratorIndex

/-! Weak names in links called `ld`. GNU ld keeps the first weak definition of a name, whatever it says of the search for others. Bald goes through the aliases of
all files in order for that. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_weak
open core.iter.traits.iterator
open PartialLoop (bound)
open PeLink (WeakRule)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What the table of import records has for a name: whether the DLL itself was given to the link. -/
noncomputable def coded (code : Code) (n : Bytes) : Option Bool := (code.entries.find? fun e => decide (n = e.1.deref)).map (·.2)

/-- **An alias that GNU ld's rules leave out:** an import record of code defines its name. One of a DLL that was given to the link does so only if some file needs the plain
name. -/
def Imported (objects : Objects (σ := σ)) (code : Code) (a : Alias) : Prop :=
  ∃ direct, coded code a.name = some direct ∧ (direct = true → ∃ hs, strongly_referenced objects code = ok hs ∧ a.name ∈ hs.keys)

/-- What the state of the selection has for GNU ld. -/
structure Gnu (objects : Objects (σ := σ)) (s : Selection) (code : Code) : Prop where
  gnu : s.gnu_ld = true
  last : s.last = false
  msvc : s.msvc = false
  anti : s.anti.entries = []
  imports : s.imports = none ∨ s.imports = some code
  strong : ∀ hs, s.strong = some hs → strongly_referenced objects code = ok hs

/-- Two states with the same settings. -/
structure Alike (s s' : Selection) : Prop where
  gnu : s'.gnu_ld = s.gnu_ld
  last : s'.last = s.last
  msvc : s'.msvc = s.msvc
  anti : s'.anti = s.anti
  imports : s'.imports = s.imports
  strong : s'.strong = s.strong

theorem Gnu.alike {objects : Objects (σ := σ)} {s s' : Selection} {code : Code} (h : Gnu objects s code) (same : Alike s s') : Gnu objects s' code :=
  ⟨same.gnu.trans h.gnu,same.last.trans h.last,same.msvc.trans h.msvc,by rw [same.anti]; exact h.anti,by rw [same.imports]; exact h.imports,by rw [same.strong]; exact h.strong⟩

/-- `is_imported` by GNU ld's rules. -/
theorem imported_gnu {objects : Objects (σ := σ)} {s : Selection} {a : Alias} {imports} {code : Code} {b} (made : code_imports imports = ok code) (gnu : Gnu objects s code)
    (h : Selection.is_imported s objects a imports = ok b) : b = true ↔ Imported objects code a := by
  unfold Selection.is_imported at h
  obtain ⟨c,has,h⟩ := bound h
  cases code_ok ⟨made,gnu.imports⟩ has
  obtain ⟨o,get,h⟩ := bound h
  rw [std.collections.hash.map.HashMap.get.spec _ _ code a.name (fun v => v.deref) (fun _ _ => rfl) (fun _ => compares _ _)] at get
  have get : coded code a.name = o := ok_injective get
  have no : ¬s.msvc = true := by rw [gnu.msvc]; exact Bool.false_ne_true
  unfold Imported
  rw [get]
  cases o with
  | none =>
    have h : (if s.msvc = true then _ else ok false) = ok b := h
    rw [ite_eq_right no] at h
    cases ok_injective h
    simp
  | some direct =>
    have h : (if s.gnu_ld = true then _ else ok true) = ok b := h
    rw [ite_eq_left gnu.gnu] at h
    cases direct with
    | false => cases ok_injective h; simp
    | true =>
      rw [ite_eq_left rfl] at h
      obtain ⟨hs,strong,h⟩ := bound h
      have strong : strongly_referenced objects code = ok hs := by
        unfold core.cell.once.OnceCell.get_or_init at strong
        cases e : s.strong with
        | none => rw [e] at strong; exact strong
        | some v => rw [e] at strong; cases ok_injective strong; exact gnu.strong _ e
      obtain ⟨c,has,h⟩ := bound h
      have has := contains_ok has
      have key : (∃ hs', strongly_referenced objects code = ok hs' ∧ a.name ∈ hs'.keys) ↔ c = true := by
        rw [has]
        exact ⟨fun ⟨hs',x,y⟩ => by cases ok_injective (strong.symm.trans x); exact y,fun y => ⟨hs,strong,y⟩⟩
      have : b = c := by
        cases c with
        | true => exact (ok_injective h).symm
        | false => rw [ite_eq_right Bool.false_ne_true,ite_eq_right no] at h; exact (ok_injective h).symm
      rw [this,← key]
      simp

/-- No object is one that Bald makes for data of a DLL. -/
def Apart (objects : Objects (σ := σ)) : Prop := ∀ o ∈ objects.val, ∀ b, (do
  let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref o.name
  bald_coff_types.SyntheticObject.is .AutoImport s) = ok b → b = false

/-- Then there is nothing to load first. -/
theorem loads_none {order : Bool} {objects : Objects (σ := σ)} {s s' : Selection} {prefer : Bool} (apart : Apart objects) (h : Selection.load_auto_imports order s objects prefer = ok s') :
    s' = {s with auto_imports_loaded := true} := by
  -- The search for such an object finds none.
  have none_ : ∀ {i : Std.Usize} {o it}, i.val ≤ objects.val.length → core.iter.adapters.filter.Filter.next (IteratorEnumerate (IteratorSliceIter (bald_coff.CoffObject (σ := σ))))
      (Selection.load_auto_imports.closure.Insts.CoreOpsFunctionFnMutTupleShared3PairUsizeShared1CoffObjectBool order)
      ⟨Relr.Dynamic.Extracted.enumerate objects i,()⟩ = ok (o,it) → o = none := by
    intro i o it _ run
    unfold core.iter.adapters.filter.Filter.next at run
    refine PartialLoop.returns (fun x => ∃ i : Std.Usize, x.inner = Relr.Dynamic.Extracted.enumerate objects i) (fun r => r.1 = none) ?_ ⟨i,rfl⟩ run
    rintro ⟨inner,pred⟩ y ⟨i,rfl⟩ step
    dsimp only at step
    obtain ⟨⟨x,j⟩,nxt,step⟩ := bound step
    cases rest : objects.val.drop i.val with
    | nil =>
      cases ok_injective (nxt.symm.trans (Relr.Dynamic.Extracted.stop objects i rest))
      cases ok_injective step
      rfl
    | cons c cs =>
      obtain ⟨k,_,_,next_,_⟩ := Relr.Dynamic.Extracted.stepEnum objects i c cs rest
      cases ok_injective (nxt.symm.trans next_)
      obtain ⟨⟨take,p⟩,test,step⟩ := bound step
      have : take = false := by
        obtain ⟨s,name_,test⟩ := bound (show (do
          let s ← alloc.string.String.Insts.CoreOpsDerefDerefStr.deref c.name
          let b ← bald_coff_types.SyntheticObject.is .AutoImport s
          ok (b,())) = ok (take,p) from test)
        obtain ⟨b,is,test⟩ := bound test
        cases ok_injective test
        exact apart c (List.mem_of_mem_drop (rest ▸ List.mem_cons_self)) take (by rw [name_,bind_ok]; exact is)
      subst this
      cases ok_injective step
      exact ⟨k,rfl⟩
  unfold Selection.load_auto_imports at h
  obtain ⟨i,one,h⟩ := bound h
  obtain ⟨e,two,h⟩ := bound h
  obtain ⟨it,three,h⟩ := bound h
  obtain ⟨r,ran,h⟩ := bound h
  cases ok_injective one
  cases ok_injective two
  cases ok_injective three
  have : r = (s.names,s.local,s.ordered,s.zero,s.anti,s.nonzero,s.last,s.msvc,s.gnu_ld,true,s.imports,s.strong) := by
    unfold Selection.load_auto_imports_loop0 at ran
    rw [loop.eq_1] at ran
    obtain ⟨c,now,ran⟩ := bound ran
    dsimp only at now
    unfold Selection.load_auto_imports_loop0.body at now
    obtain ⟨⟨o,it⟩,nxt,now⟩ := bound now
    cases none_ (i := 0#usize) (by simp) nxt
    cases ok_injective now
    exact (ok_injective ran).symm
  subst this
  exact (ok_injective h).symm

/-- The object of the alias is not from link-time optimization. -/
def Native (objects : Objects (σ := σ)) (a : Alias) : Prop := ∀ co, Slice.index_usize objects a.object = ok co → co.lto_generated = false

/-- **`replace` never gives a place by GNU ld's rules.** The alias isn't one that Bald makes for data of a DLL (`other`). -/
theorem replace_gnu {order : Bool} {objects : Objects (σ := σ)} {s s' : Selection} {a : Alias} {code : Code} {o} (gnu : Gnu objects s code)
    (other : based a.fallback ≠ ok (some a.name)) (h : Selection.replace order s objects a false = ok (o,s')) : o = none ∧ s' = s := by
  unfold Selection.replace at h
  obtain ⟨b,_,h⟩ := bound h
  cases b with
  | false => cases ok_injective h; exact ⟨rfl,rfl⟩
  | true =>
    rw [ite_eq_left rfl] at h
    obtain ⟨b1,empty,h⟩ := bound h
    have empty : b1 = true := by have := ok_injective empty; simpa [gnu.anti] using this.symm
    subst empty
    obtain ⟨⟨hm,weakest⟩,took,h⟩ := bound h
    cases ok_injective took
    have h : (if s.gnu_ld = true then _ else _) = ok (o,s') := h
    rw [ite_eq_left gnu.gnu] at h
    obtain ⟨o1,strip,h⟩ := bound h
    obtain ⟨b2,same_,h⟩ := bound h
    have : b2 = false := by
      cases o1 with
      | none => simpa [core.option.PartialEqOption.eq] using (ok_injective same_).symm
      | some x =>
        have same_ : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x a.name = ok b2 := same_
        rw [show core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 x a.name = _ from compares x a.name] at same_
        have ne : x ≠ a.name := fun e => other (by rw [← e]; exact strip)
        simpa [ne] using (ok_injective same_).symm
    subst this
    rw [ite_eq_right Bool.false_ne_true] at h
    obtain ⟨⟨o2,s1⟩,zeroed,h⟩ := bound h
    unfold Selection.replaced_zero at zeroed
    rw [ite_eq_right (by dsimp only; rw [gnu.last]; exact Bool.false_ne_true),ite_eq_right Bool.false_ne_true] at zeroed
    cases ok_injective zeroed
    obtain ⟨cf,branch,h⟩ := bound h
    cases ok_injective branch
    obtain ⟨o3,from_,h⟩ := bound h
    cases ok_injective from_
    cases ok_injective h
    exact ⟨rfl,rfl⟩

/-- **`insert` for GNU ld:** a name that has a definition keeps it. -/
theorem insert_gnu {order : Bool} {objects : Objects (σ := σ)} {s s' : Selection} {a : Alias} {code : Code} (gnu : Gnu objects s code) (native : Native objects a)
    (other : based a.fallback ≠ ok (some a.name)) (h : Selection.insert order s objects a false = ok s') :
    Alike s s' ∧ ∀ k, find s'.names k = if k = a.name then some ((find s.names a.name).getD a.fallback) else find s.names k := by
  unfold Selection.insert at h
  obtain ⟨p1,pre,h⟩ := bound h
  have pre : p1 = false := by
    rw [ite_eq_right Bool.false_ne_true,ite_eq_left gnu.gnu] at pre
    obtain ⟨co,at_,pre⟩ := bound pre
    exact (ok_injective pre).symm.trans (native co at_)
  subst pre
  obtain ⟨co,one,h⟩ := bound h
  obtain ⟨i,two,h⟩ := bound h
  obtain ⟨t,three,h⟩ := bound h
  obtain ⟨zero,_,h⟩ := bound h
  obtain ⟨⟨b,hm⟩,first,h⟩ := bound h
  obtain ⟨b_,names_,_⟩ := first_ok first
  obtain ⟨⟨s1,place⟩,placed,h⟩ := bound h
  have same : Alike s s1 ∧ s1.names = hm := by
    cases b with
    | true =>
      rw [ite_eq_left rfl] at placed
      obtain ⟨_,_,placed⟩ := bound placed
      obtain ⟨_,_,placed⟩ := bound placed
      cases ok_injective placed
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true] at placed
      obtain ⟨nz,nz_,placed⟩ := bound placed
      have nz_ : nz = false := by simpa using (ok_injective nz_).symm
      subst nz_
      obtain ⟨⟨place1,s2⟩,replaced,placed⟩ := bound placed
      cases ok_injective placed
      obtain ⟨_,rfl⟩ := replace_gnu (gnu.alike (s' := {s with names := hm}) ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩) other replaced
      exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  obtain ⟨alike,rfl⟩ := same
  cases place with
  | none => cases ok_injective h; exact ⟨alike,names_⟩
  | some p =>
    obtain ⟨⟨n,_,l,m,g,i,s_,a_⟩,_⟩ := placed_ok (zero := zero) (prefer := false) h
    exact ⟨⟨g.trans alike.gnu,l.trans alike.last,m.trans alike.msvc,(a_ (alike.gnu.trans gnu.gnu)).trans alike.anti,i.trans alike.imports,s_.trans alike.strong⟩,by rw [n]; exact names_⟩

/-- `insert_imported` for GNU ld. -/
theorem insert_imported_gnu {order : Bool} {objects : Objects (σ := σ)} {s s' : Selection} {a : Alias} {imports} {code : Code} (made : code_imports imports = ok code)
    (gnu : Gnu objects s code) (apart : Apart objects) (native : Native objects a) (other : based a.fallback ≠ ok (some a.name))
    (h : Selection.insert_imported order s objects a false (some imports) = ok s') :
    Alike s s' ∧ (Imported objects code a ∧ s'.names = s.names ∨
      ¬Imported objects code a ∧ ∀ k, find s'.names k = if k = a.name then some ((find s.names a.name).getD a.fallback) else find s.names k) := by
  unfold Selection.insert_imported at h
  rw [ite_eq_right (by rw [gnu.msvc]; exact Bool.false_ne_true),ite_eq_left gnu.gnu] at h
  obtain ⟨x,all,h⟩ := bound h
  -- Loading changes no table.
  obtain ⟨t,alike,names,rfl⟩ : ∃ t : Selection, Alike s t ∧ t.names = s.names ∧
      x = (t.names,t.local,t.ordered,t.zero,t.anti,t.nonzero,t.last,t.msvc,t.gnu_ld,t.auto_imports_loaded,t.imports,t.strong) := by
    split at all
    · cases ok_injective all
      exact ⟨s,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
    · obtain ⟨t,loaded,all⟩ := bound all
      cases ok_injective all
      cases loads_none apart loaded
      exact ⟨{s with auto_imports_loaded := true},⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  have gnu' := gnu.alike alike
  obtain ⟨b,asked,h⟩ := bound h
  have is := imported_gnu made gnu' (show Selection.is_imported t objects a imports = ok b from asked)
  cases b with
  | true =>
    cases ok_injective h
    exact ⟨alike,.inl ⟨is.mp rfl,names⟩⟩
  | false =>
    obtain ⟨alike',names'⟩ := insert_gnu gnu' native other (show Selection.insert order t objects a false = ok s' from h)
    refine ⟨⟨alike'.gnu.trans alike.gnu,alike'.last.trans alike.last,alike'.msvc.trans alike.msvc,alike'.anti.trans alike.anti,alike'.imports.trans alike.imports,
      alike'.strong.trans alike.strong⟩,.inr ⟨fun w => (by have := is.mpr w; cases this),?_⟩⟩
    rw [names] at names'
    exact names'

omit [Foreign σ] [Calls σ] in
/-- `flatten` over lists in a list. -/
theorem flattened {T : Type} {gs : List (alloc.vec.Vec T)} {it : alloc.vec.into_iter.IntoIter (alloc.vec.Vec T)} (yields : (IteratorVecIntoIter (alloc.vec.Vec T)).Yields it gs) :
    (IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T) (IteratorVecIntoIter T)).Yields ⟨some it,none⟩ (gs.map (·.val)).flatten := by
  induction yields with
  | @nil s t stop =>
    refine .nil (t := ⟨none,none⟩) ?_
    simp only [core.iter.adapters.flatten.Flatten.next]
    rw [core.iter.adapters.flatten.FlatMap.finish _ _ _ s t _ stop]
    simp
  | @cons s t v vs step _ ih =>
    -- What is left of the list in front.
    have front : ∀ {j : alloc.vec.into_iter.IntoIter T} {xs}, (IteratorVecIntoIter T).Yields j xs →
        (IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec T)) (core.iter.traits.collect.IntoIteratorVec T) (IteratorVecIntoIter T)).Yields ⟨some t,some j⟩
          (xs ++ (vs.map (·.val)).flatten) := by
      intro j xs yields
      induction yields with
      | @nil j j' stop =>
        refine ih.same ?_
        simp only [core.iter.adapters.flatten.Flatten.next]
        rw [core.iter.adapters.flatten.FlatMap.skipEmpty _ _ _ _ _ _ j' stop]
      | @cons j j' x xs step _ ih' =>
        refine .cons (t := ⟨some t,some j'⟩) ?_ ih'
        simp only [core.iter.adapters.flatten.Flatten.next]
        rw [core.iter.adapters.flatten.FlatMap.yieldItem _ _ _ _ _ _ j' x step]
        simp
    simp only [List.map_cons,List.flatten_cons]
    refine (front (.ofVec v)).same ?_
    simp only [core.iter.adapters.flatten.Flatten.next]
    have start : (core.iter.traits.collect.IntoIteratorVec T).into_iter v = ok v := rfl
    rw [core.iter.adapters.flatten.FlatMap.mapNext (IteratorVecIntoIter (alloc.vec.Vec T)) { core.iter.traits.collect.IntoIteratorVec T with iteratorInst := IteratorVecIntoIter T }
      (core.iter.adapters.flatten.Flatten.identity (alloc.vec.Vec T)) s t () () v v v step rfl start]

open Classical in
/-- The aliases that count. -/
noncomputable def kept_gnu (objects : Objects (σ := σ)) (code : Code) (l : List Alias) : List Alias := l.filter fun a => !decide (Imported objects code a)

/-- What these aliases need for the theorems below. -/
structure Usual (objects : Objects (σ := σ)) (a : Alias) : Prop where
  native : Native objects a
  other : based a.fallback ≠ ok (some a.name)

open Classical in
/-- **Called `ld`, Bald gives each name the fallback of its first alias** that isn't left out. -/
theorem insert_groups_gnu {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {imports} {code : Code} {s s' : Selection}
    (made : code_imports imports = ok code) (gnu : Gnu objects s code) (empty : s.names.entries = []) (apart : Apart objects) (usual : ∀ a ∈ (groups.val.map (·.val)).flatten, Usual objects a)
    (h : Selection.insert_groups order s par objects groups false imports = ok s') (n : Bytes) :
    find s'.names n = (named n (kept_gnu objects code (groups.val.map (·.val)).flatten)).head?.map (·.fallback) := by
  unfold Selection.insert_groups at h
  rw [ite_eq_left gnu.gnu] at h
  obtain ⟨i,into,h⟩ := bound h
  cases ok_injective into
  obtain ⟨it,flat_,h⟩ := bound h
  cases ok_injective flat_
  obtain ⟨r,ran,h⟩ := bound h
  cases ok_injective h
  show find r.1 n = _
  unfold Selection.insert_groups_loop0 at ran
  generalize all : (groups.val.map (·.val)).flatten = l at *
  refine PartialLoop.returns (fun x : _ × _ => ∃ pre rest, l = pre ++ rest ∧
    (IteratorFlatten (IteratorVecIntoIter (alloc.vec.Vec Alias)) (core.iter.traits.collect.IntoIteratorVec Alias) (IteratorVecIntoIter Alias)).Yields x.1 rest ∧ ∃ t : Selection,
      x.2 = (t.names,t.local,t.ordered,t.zero,t.anti,t.nonzero,t.last,t.msvc,t.gnu_ld,t.auto_imports_loaded,t.imports,t.strong) ∧ Gnu objects t code ∧
      ∀ n, find t.names n = (named n (kept_gnu objects code pre)).head?.map (·.fallback))
    (fun r => find r.1 n = (named n (kept_gnu objects code l)).head?.map (·.fallback)) ?_ ?_ ran
  swap
  · exact ⟨[],l,rfl,all ▸ flattened (.ofVec groups),s,rfl,gnu,fun n => by simp [find,empty,kept_gnu,named]⟩
  rintro ⟨i,x⟩ y ⟨pre,rest,rfl,yields,t,rfl,gnu',names⟩ step
  dsimp only at yields
  change Selection.insert_groups_loop0.body order objects false imports i t.names t.local t.ordered t.zero t.anti t.nonzero t.last t.msvc t.gnu_ld t.auto_imports_loaded t.imports t.strong = ok y at step
  unfold Selection.insert_groups_loop0.body at step
  obtain ⟨⟨o,i'⟩,nxt,step⟩ := bound step
  cases yields with
  | nil stop =>
    cases ok_injective (nxt.symm.trans stop)
    cases ok_injective step
    simpa using names n
  | @cons _ i2 a rest go rest_ =>
    cases ok_injective (nxt.symm.trans go)
    obtain ⟨t',one,step⟩ := bound step
    cases ok_injective step
    obtain ⟨native,other⟩ := usual a (by simp)
    obtain ⟨alike,done⟩ := insert_imported_gnu (s := t) made gnu' apart native other one
    refine ⟨pre ++ [a],rest,by simp,rest_,t',rfl,gnu'.alike alike,fun n => ?_⟩
    have snoc : kept_gnu objects code (pre ++ [a]) = kept_gnu objects code pre ++ if Imported objects code a then [] else [a] := by
      unfold kept_gnu
      rw [List.filter_append]
      by_cases w : Imported objects code a <;> simp [w]
    rw [snoc]
    rcases done with ⟨w,e⟩ | ⟨w,e⟩
    · rw [ite_eq_left w,List.append_nil,e]; exact names n
    · rw [ite_eq_right w,named_snoc,e]
      by_cases is : n = a.name
      · subst is
        rw [ite_eq_left rfl,names]
        cases named a.name (kept_gnu objects code pre) <;> simp
      · have ne : ¬a.name = n := fun e => is e.symm
        rw [ite_eq_right is,names]
        simp [ne]

theorem chooses_first {n : String} {claim : Alias → Option String × Bool × Nat} : ∀ {l : List Alias} {d a : Alias}, chooses .first n claim d l = .ok a → a = d
  | [], _, _, h => by cases h; rfl
  | b::l, d, a, h => by
    unfold chooses at h
    obtain ⟨replace,ruled_,h⟩ := CoreLink.bind_ok.mp h
    cases ruled_
    exact chooses_first h

open PeLink.Meaning in
open Classical in
/-- **What the walk's table of weak names has to say** (`Lookup.weak_rows`), for a link called `ld`. As `weak_table`. -/
theorem weak_table_gnu {order : Bool} {par : bald_par.Par} {objects : Objects (σ := σ)} {groups : alloc.vec.Vec (alloc.vec.Vec Alias)} {imports} {code : Code} {s s' : Selection}
    (made : code_imports imports = ok code) (gnu : Gnu objects s code) (empty : s.names.entries = []) (apart : Apart objects) (usual : ∀ a ∈ (groups.val.map (·.val)).flatten, Usual objects a)
    (h : Selection.insert_groups order s par objects groups false imports = ok s') {r : PeLink.Resolved} (is : r.weaks = .first)
    {seen : Alias → Option String} (spelt : ∀ a, ∀ m, seen a = some m → PeParts.spelled a.fallback.val = m)
    (built : r.Built) (strict : r.lax = false) {T : Lookup} {known : String → Prop}
    (reads : ∀ N m, T.weak N = some m → ∃ n v, PeParts.spelled n.val = N ∧ find s'.names n = some v ∧ PeParts.spelled v.val = m)
    (each : ∀ n v, T.definition (PeParts.spelled n.val) = none → find s'.names n = some v → known (PeParts.spelled n.val) →
      r.Silent (PeParts.spelled n.val) ∧ List.Forall₂ (Tells objects seen) (named n (kept_gnu objects code (groups.val.map (·.val)).flatten)) (r.weaksOf (PeParts.spelled n.val)) ∧
        ∃ d m null search, (r.table.find? (PeParts.spelled n.val)).bind (·.chosen) = some d ∧ d.claim = .fallback (some m) null search) :
    ∀ N m, T.definition N = none → T.weak N = some m → known N → ∃ f k o y z w, Weakly r N m f k o y z w := by
  intro N m none_ weak known
  obtain ⟨n,v,rfl,row,rfl⟩ := reads N m weak
  obtain ⟨silent,told,d,m,null,search,counts,public_⟩ := each n v none_ row known
  obtain ⟨o,y,z,w,weakly⟩ := PeLink.Meaning.weakly_chosen built silent counts public_
  obtain ⟨c,l,a,all,run,seen_⟩ := counts_chosen built strict silent told counts public_
  rw [is] at run
  cases chooses_first run
  rw [insert_groups_gnu made gnu empty apart usual h,all] at row
  cases row
  exact ⟨_,_,o,y,z,w,spelt _ _ seen_ ▸ weakly⟩

#print axioms insert_groups_gnu
#print axioms weak_table_gnu

end PeWeakRust
