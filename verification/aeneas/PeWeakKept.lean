import PeWeakTables

/-! Which weak default a name keeps when another comes, in links that aren't called `ld`. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PartialLoop (bound)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Objects := Slice (bald_coff.CoffObject (σ := σ))
abbrev anti := bald_coff_types.IMAGE_WEAK_EXTERN_ANTI_DEPENDENCY

/-- The symbol that an alias falls back to. -/
def target (objects : Objects (σ := σ)) (a : Alias) : Result bald_coff_types.Symbol := do
  let co ← Slice.index_usize objects a.object
  let i ← bald_coff_types.SymbolId.index a.target
  bald_coff_index.symbols.Symbols.at co.symbols i

/-- The fallback is the number 0: the file can do without the name. -/
def Zero (objects : Objects (σ := σ)) (a : Alias) : Prop :=
  ∃ t, target objects a = ok t ∧ t.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE ∧ t.value = 0#u32

/-- Other files see the fallback, and one of them defines its name as something else. -/
def Strong (objects : Objects (σ := σ)) (a : Alias) : Prop :=
  ∃ t hs, target objects a = ok t ∧ t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL ∧ nonzero_definitions objects = ok hs ∧ a.fallback ∈ hs.keys

/-- **The newcomer `a` takes the place of `d`.** `last` and `msvc` say how the link chooses, and so does `prefer`. -/
def Wins (objects : Objects (σ := σ)) (last msvc prefer : Bool) (d a : Alias) : Prop :=
  a.search ≠ anti ∧ (msvc = true → a.search = bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS) ∧
    (d.search = anti ∨ last = true ∨ prefer = true ∧ ¬Zero objects a ∧ Zero objects d ∧ ¬Strong objects d)

/-- The tables of `s` are those of the aliases that names have. `zero` has those that a later one can replace. -/
structure Kept (objects : Objects (σ := σ)) (prefer : Bool) (s : Selection (σ := σ)) (chosen : Bytes → Option Alias) : Prop where
  names : ∀ n, find s.names n = (chosen n).map (·.fallback)
  anti : ∀ n, (find s.anti n).map (·.1) = (chosen n).filter (·.search = anti)
  zero : ∀ n x, find s.zero n = some x → chosen n = some x.1 ∧ (s.last = true ∨ prefer = true ∧ Zero objects x.1)
  due : ∀ n d, chosen n = some d → s.last = true ∨ prefer = true ∧ Zero objects d → find s.zero n = none → s.last = false ∧ Strong objects d
  cache : ∀ hs, s.nonzero = some hs → nonzero_definitions objects = ok hs

theorem contains_ok {hs : std.collections.hash.set.HashSet Bytes} {n : Bytes} {b} (h : std.collections.hash.set.HashSet.contains
    (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) hs n = ok b) : b = true ↔ n ∈ hs.keys := by
  rw [std.collections.hash.set.HashSet.contains.spec _ _ hs n id (fun _ _ => rfl) (fun _ => compares _ _)] at h
  cases ok_injective h
  simp

/-- What is left once the zero default is out of the table. -/
theorem weak_ok {objects : Objects (σ := σ)} {s s' : Selection (σ := σ)} {old : Alias × Std.Usize × Std.Usize} {o}
    (h : (if s.last then ok (some old.2,s) else do
      let co ← Slice.index_usize objects old.1.object
      let i ← bald_coff_types.SymbolId.index old.1.target
      let t ← bald_coff_index.symbols.Symbols.at co.symbols i
      if t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL then do
        let (hs,back) ← core.option.Option.get_or_insert_with
          Selection.replaced_zero.closure.Insts.CoreOpsFunctionFnOnceTupleHashSetShared1SliceU8FxBuildHasherGlobal s.nonzero objects
        let b ← std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) hs old.1.fallback
        if b then ok (none,{s with nonzero := back hs}) else ok (some old.2,{s with nonzero := back hs})
      else ok (some old.2,s)) = ok (o,s')) (cache : ∀ hs, s.nonzero = some hs → nonzero_definitions objects = ok hs) :
    s' = {s with nonzero := s'.nonzero} ∧ (∀ hs, s'.nonzero = some hs → nonzero_definitions objects = ok hs) ∧
      (o.isSome = true ↔ s.last = true ∨ ¬Strong objects old.1) := by
  cases last : s.last with
  | true => rw [last] at h; cases ok_injective h; exact ⟨by rw [← last],cache,by simp⟩
  | false =>
    rw [last] at h
    obtain ⟨co,one,h⟩ := bound h
    obtain ⟨i,two,h⟩ := bound h
    obtain ⟨t,three,h⟩ := bound h
    have at_ : target objects old.1 = ok t := by simp [target,one,two,three]
    split at h
    · rename_i external
      obtain ⟨⟨hs,back⟩,get,h⟩ := bound h
      have found : nonzero_definitions objects = ok hs ∧ back hs = some hs := by
        unfold core.option.Option.get_or_insert_with at get
        cases c : s.nonzero with
        | some v => rw [c] at get; cases ok_injective get; exact ⟨cache _ c,rfl⟩
        | none =>
          rw [c] at get
          obtain ⟨v,run,get⟩ := bound get
          cases ok_injective get
          exact ⟨run,rfl⟩
      obtain ⟨b,has,h⟩ := bound h
      have has := contains_ok has
      have strong : Strong objects old.1 ↔ b = true := by
        rw [has]
        constructor
        · rintro ⟨_,hs',_,_,a,m⟩; cases ok_injective (found.1.symm.trans a); exact m
        · exact fun m => ⟨t,hs,at_,external,found.1,m⟩
      cases b with
      | true =>
        cases ok_injective h
        exact ⟨by simp,fun hs' e => by simp only [found.2] at e; cases e; exact found.1,by simp [strong]⟩
      | false =>
        cases ok_injective h
        exact ⟨by simp,fun hs' e => by simp only [found.2] at e; cases e; exact found.1,by simp [strong]⟩
    · rename_i external
      cases ok_injective h
      refine ⟨by rw [← last],cache,fun _ => .inr ?_,fun _ => rfl⟩
      rintro ⟨_,_,a,e,_⟩
      cases ok_injective (at_.symm.trans a)
      exact external e

/-- **`replaced_zero`** -/
theorem replaced_ok {objects : Objects (σ := σ)} {s s' : Selection (σ := σ)} {a : Alias} {nonzero : Bool} {o}
    (h : Selection.replaced_zero s objects a nonzero = ok (o,s')) (cache : ∀ hs, s.nonzero = some hs → nonzero_definitions objects = ok hs) :
    (s' = {s with zero := s'.zero, nonzero := s'.nonzero}) ∧ (∀ hs, s'.nonzero = some hs → nonzero_definitions objects = ok hs) ∧
      (∀ k, find s'.zero k = if k = a.name ∧ (s.last = true ∨ nonzero = true) then none else find s.zero k) ∧
      (o.isSome = true ↔ (s.last = true ∨ nonzero = true) ∧ ∃ x, find s.zero a.name = some x ∧ (s.last = true ∨ ¬Strong objects x.1)) := by
  have main : ∀ {r}, r = ok (o,s') → (s.last = true ∨ nonzero = true) → (r = do
      let (x,hm) ← std.collections.hash.map.HashMap.remove (S := rustc_hash.FxBuildHasher) (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
        (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
        (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash) (Slice.Insts.CoreCmpEq core.cmp.EqU8) s.zero a.name
      match x with
      | none => ok (none,{s with zero := hm})
      | some old => if s.last then ok (some old.2,{s with zero := hm}) else do
        let co ← Slice.index_usize objects old.1.object
        let i ← bald_coff_types.SymbolId.index old.1.target
        let t ← bald_coff_index.symbols.Symbols.at co.symbols i
        if t.storage_class = bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL then do
          let (hs,back) ← core.option.Option.get_or_insert_with
            Selection.replaced_zero.closure.Insts.CoreOpsFunctionFnOnceTupleHashSetShared1SliceU8FxBuildHasherGlobal s.nonzero objects
          let b ← std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) hs old.1.fallback
          if b then ok (none,{s with zero := hm, nonzero := back hs}) else ok (some old.2,{s with zero := hm, nonzero := back hs})
        else ok (some old.2,{s with zero := hm})) →
      s' = {s with zero := s'.zero, nonzero := s'.nonzero} ∧ (∀ hs, s'.nonzero = some hs → nonzero_definitions objects = ok hs) ∧
        (∀ k, find s'.zero k = if k = a.name ∧ (s.last = true ∨ nonzero = true) then none else find s.zero k) ∧
        (o.isSome = true ↔ (s.last = true ∨ nonzero = true) ∧ ∃ x, find s.zero a.name = some x ∧ (s.last = true ∨ ¬Strong objects x.1)) := by
    intro r run may e
    rw [run] at e
    obtain ⟨⟨x,hm⟩,took,h⟩ := bound e.symm
    obtain ⟨x_,rest⟩ := remove_ok took
    cases x with
    | none =>
      cases ok_injective h
      exact ⟨rfl,cache,fun k => by rw [rest]; simp [may],by simp [← x_]⟩
    | some old =>
      obtain ⟨same_,cache',place⟩ := weak_ok (s := {s with zero := hm}) h cache
      have zero_ : s'.zero = hm := by rw [same_]
      refine ⟨by rw [same_],cache',fun k => by rw [zero_,rest]; simp [may],?_⟩
      rw [place,← x_]
      simp [may]
  have goes : (s.last = true ∨ nonzero = true) → _ := fun may => main h may (by
    unfold Selection.replaced_zero
    cases last : s.last with
    | true =>
      simp only [ite_true]
      congr 1
      funext x
      obtain ⟨_ | ⟨a,i,l⟩,hm⟩ := x <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual]
    | false =>
      have n : nonzero = true := may.resolve_left (by simp [last])
      subst n
      simp only [Bool.false_eq_true,ite_false,ite_true]
      congr 1
      funext x
      obtain ⟨_ | ⟨a,i,l⟩,hm⟩ := x <;> simp [core.option.Try.branch,core.option.FromResidual.from_residual])
  by_cases may : s.last = true ∨ nonzero = true
  · exact goes may
  · obtain ⟨a_,b_⟩ := not_or.mp may
    unfold Selection.replaced_zero at h
    rw [ite_eq_right a_,ite_eq_right b_] at h
    cases ok_injective h
    exact ⟨rfl,cache,fun k => by simp [may],by simp [may]⟩

/-- The name is not that of an ARM64EC function. -/
def Plain (a : Alias) : Prop := ∀ o, bald_pe_arm64ec_names.demangled (σ := σ) a.name = ok o → o = none

/-- **`may_replace`** -/
theorem may_ok {s : Selection (σ := σ)} {a : Alias} {b} (plain : Plain (σ := σ) a) (h : Selection.may_replace s a = ok b) :
    b = true ↔ a.search ≠ anti ∧ (s.msvc = true → a.search = bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS) := by
  unfold Selection.may_replace at h
  by_cases e : a.search = anti
  · have no : (a.search != anti) = false := by simp [e]
    rw [no] at h
    obtain ⟨o,_,h⟩ := bound h
    have : b = false := by
      cases o with
      | none => exact (ok_injective h).symm
      | some x =>
        obtain ⟨x1,x2,x3⟩ := x
        unfold core.option.Option.is_some_and at h
        dsimp only at h
        unfold Selection.may_replace.closure.Insts.CoreOpsFunctionFnOnceTupleShared1TupleAliasUsizeUsizeBool.call_once at h
        obtain ⟨c,_,h⟩ := bound h
        split at h
        · obtain ⟨d,spelt,h⟩ := bound h
          cases plain _ spelt
          simp [core.option.Option.as_deref,core.option.PartialEqOption.eq] at h
          exact h
        · exact (ok_injective h).symm
    simp [this,e]
  · have yes : (a.search != anti) = true := by simpa using e
    rw [yes] at h
    cases m : s.msvc with
    | true => rw [m] at h; have h := ok_injective h; simp [← h,e]
    | false => rw [m] at h; have h := ok_injective h; simp [← h,e]

/-- `a` is of a kind that can take a place. -/
def May (s : Selection (σ := σ)) (a : Alias) : Prop := a.search ≠ anti ∧ (s.msvc = true → a.search = bald_coff_types.IMAGE_WEAK_EXTERN_SEARCH_ALIAS)

/-- The place can be taken. -/
def Free (objects : Objects (σ := σ)) (s : Selection (σ := σ)) (n : Bytes) (nonzero : Bool) : Prop :=
  (find s.anti n).isSome = true ∨ (s.last = true ∨ nonzero = true) ∧ ∃ x, find s.zero n = some x ∧ (s.last = true ∨ ¬Strong objects x.1)

/-- **`replace`**, without the order of the names. -/
theorem replace_ok {objects : Objects (σ := σ)} {s s' : Selection (σ := σ)} {a : Alias} {nonzero : Bool} {o} (gnu : s.gnu_ld = false) (plain : Plain (σ := σ) a)
    (cache : ∀ hs, s.nonzero = some hs → nonzero_definitions objects = ok hs) (h : Selection.replace false s objects a nonzero = ok (o,s')) :
    (s'.last = s.last ∧ s'.msvc = s.msvc ∧ s'.gnu_ld = false) ∧ (∀ hs, s'.nonzero = some hs → nonzero_definitions objects = ok hs) ∧
    (¬May s a → o = none ∧ s' = s) ∧ (May s a → (o.isSome = true ↔ Free objects s a.name nonzero) ∧
      (∀ k, find s'.anti k = if k = a.name then none else find s.anti k) ∧
      (∀ k, find s'.names k = if k = a.name ∧ o.isSome = true then some a.fallback else find s.names k) ∧
      (∀ k, k ≠ a.name → find s'.zero k = find s.zero k) ∧
      find s'.zero a.name = if (find s.anti a.name).isSome = true ∨ s.last = true ∨ nonzero = true then none else find s.zero a.name) := by
  unfold Selection.replace at h
  obtain ⟨b,may,h⟩ := bound h
  have may := may_ok plain may
  cases b with
  | false =>
    have no : ¬May s a := fun m => by have := may.mpr m; simp at this
    cases ok_injective h
    exact ⟨⟨rfl,rfl,gnu⟩,cache,fun _ => ⟨rfl,rfl⟩,fun m => (no m).elim⟩
  | true =>
  have yes : May s a := may.mp rfl
  simp only [ite_true] at h
  obtain ⟨b1,empty,h⟩ := bound h
  obtain ⟨⟨hm,weakest⟩,took,h⟩ := bound h
  have took : weakest = find s.anti a.name ∧ ∀ k, find hm k = if k = a.name then none else find s.anti k := by
    cases b1 with
    | true =>
      cases ok_injective took
      have : s.anti.entries = [] := by
        have := ok_injective empty; simpa using this
      have none_ : ∀ k, find s.anti k = none := fun k => by simp [find,this]
      exact ⟨(none_ _).symm,fun k => by simp [none_]⟩
    | false =>
      obtain ⟨⟨w,hm1⟩,removed,took⟩ := bound took
      cases ok_injective took
      exact remove_ok removed
  obtain ⟨rfl,anti_⟩ := took
  have h : (if s.gnu_ld = true then _ else _) = ok (o,s') := h
  rw [ite_eq_right (by rw [gnu]; exact Bool.false_ne_true)] at h
  cases weak : find s.anti a.name with
  | some t =>
    obtain ⟨t1,index,at_⟩ := t
    rw [weak] at h
    obtain ⟨⟨_,hm1⟩,removed,h⟩ := bound h
    obtain ⟨_,zero_⟩ := remove_ok removed
    obtain ⟨⟨_,hm2⟩,inserted,h⟩ := bound h
    have names_ := insert_ok (fun a b => compares a b) inserted
    have done_ : o.isSome = true ∧ s'.names = hm2 ∧ s'.zero = hm1 ∧ s'.anti = hm ∧ s'.nonzero = s.nonzero ∧ s'.last = s.last ∧ s'.msvc = s.msvc ∧ s'.gnu_ld = s.gnu_ld := by
      obtain ⟨_,_,h⟩ := bound h
      split at h
      · obtain ⟨⟨_,_⟩,_,h⟩ := bound h
        cases ok_injective h
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      · cases ok_injective h
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨o_,n_,z_,a_,c_,l_,m_,g_⟩ := done_
    refine ⟨⟨l_,m_,g_.trans gnu⟩,by rw [c_]; exact cache,fun no => (no yes).elim,fun _ => ⟨?_,by rw [a_]; exact anti_,fun k => ?_,fun k ne => ?_,?_⟩⟩
    · simp [o_,Free,weak]
    · rw [n_,names_]; simp [o_]
    · rw [z_,zero_]; simp [ne]
    · rw [z_,zero_]; simp
  | none =>
    rw [weak] at h
    obtain ⟨⟨o1,s1⟩,zeroed,h⟩ := bound h
    obtain ⟨same_,cache1,zero_,place⟩ := replaced_ok (s := {s with anti := hm}) zeroed cache
    dsimp only at same_ zero_ place
    have free : Free objects s a.name nonzero ↔ o1.isSome = true := by rw [place]; simp [Free,weak]
    have z_ : find s1.zero a.name = if (find s.anti a.name).isSome = true ∨ s.last = true ∨ nonzero = true then none else find s.zero a.name := by
      rw [zero_]; simp [weak]
    have others : ∀ k, k ≠ a.name → find s1.zero k = find s.zero k := fun k ne => by rw [zero_]; simp [ne]
    have a_ : s1.anti = hm := by rw [same_]
    have n_ : s1.names = s.names := by rw [same_]
    have modes : s1.last = s.last ∧ s1.msvc = s.msvc ∧ s1.gnu_ld = false := by rw [same_]; exact ⟨rfl,rfl,gnu⟩
    obtain ⟨cf,branch,h⟩ := bound h
    cases o1 with
    | none =>
      cases ok_injective branch
      obtain ⟨o2,from_,h⟩ := bound h
      cases ok_injective from_
      cases ok_injective h
      exact ⟨modes,cache1,fun no => (no yes).elim,fun _ => ⟨free.symm,by rw [a_]; exact anti_,fun k => by rw [n_]; simp,others,by simpa [weak] using z_⟩⟩
    | some p =>
      obtain ⟨index,at_⟩ := p
      cases ok_injective branch
      obtain ⟨⟨_,hm2⟩,inserted,h⟩ := bound h
      have names_ := insert_ok (fun a b => compares a b) inserted
      rw [n_] at names_
      have done_ : o.isSome = true ∧ s'.names = hm2 ∧ s'.zero = s1.zero ∧ s'.anti = s1.anti ∧ s'.nonzero = s1.nonzero ∧ s'.last = s1.last ∧ s'.msvc = s1.msvc ∧ s'.gnu_ld = s1.gnu_ld := by
        obtain ⟨_,_,h⟩ := bound h
        split at h
        · obtain ⟨⟨_,_⟩,_,h⟩ := bound h
          cases ok_injective h
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        · cases ok_injective h
          exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
      obtain ⟨o_,n',z',a',c',l',m',g'⟩ := done_
      exact ⟨⟨l'.trans modes.1,m'.trans modes.2.1,g'.trans modes.2.2⟩,by rw [c']; exact cache1,fun no => (no yes).elim,
        fun _ => ⟨by rw [free]; simp [o_],by rw [a',a_]; exact anti_,fun k => by rw [n',names_]; simp [o_],fun k ne => by rw [z']; exact others k ne,by rw [z']; simpa [weak] using z_⟩⟩

open Classical in
/-- What names keep once `a` has come. -/
noncomputable def after (objects : Objects (σ := σ)) (last msvc prefer : Bool) (chosen : Bytes → Option Alias) (a : Alias) : Bytes → Option Alias := fun n =>
  if n = a.name then match chosen n with
    | none => some a
    | some d => some (if Wins objects last msvc prefer d a then a else d)
  else chosen n

omit [Calls σ] in
/-- The end of `insert`: the alias `a` was given its place. -/
theorem placed_ok {s1 s' : Selection (σ := σ)} {a : Alias} {prefer zero : Bool} {p : Std.Usize × Std.Usize} {t : bald_coff_types.Symbol}
    (h : (do
      let (v,at_) ←
        if (t.storage_class != bald_coff_types.IMAGE_SYM_CLASS_EXTERNAL) = true then
          if t.section_number > 0#i32 then
            if p.2 = core.num.Usize.MAX then do
              let v1 ← alloc.vec.Vec.push s1.local a
              ok (v1,alloc.vec.Vec.len s1.local)
            else ok (s1.local,p.2)
          else if t.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE then
            if p.2 = core.num.Usize.MAX then do
              let v1 ← alloc.vec.Vec.push s1.local a
              ok (v1,alloc.vec.Vec.len s1.local)
            else ok (s1.local,p.2)
          else ok (s1.local,p.2)
        else ok (s1.local,p.2)
      let hm1 ← if s1.last = true then do
          let (_,hm2) ← std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
            (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher s1.zero a.name (a,p.1,at_)
          ok hm2
        else if prefer = true then (if zero = true then do
          let (_,hm2) ← std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
            (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher s1.zero a.name (a,p.1,at_)
          ok hm2 else ok s1.zero) else ok s1.zero
      if a.search = anti then do
        let (_,hm2) ← std.collections.hash.map.HashMap.insert (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8))
          (Shared0T.Insts.CoreHashHash (Slice.Insts.CoreHashHash U8.Insts.CoreHashHash)) rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher s1.anti a.name (a,p.1,at_)
        ok {s1 with «local» := v, zero := hm1, anti := hm2}
      else ok {s1 with «local» := v, zero := hm1}) = ok s') :
    (s'.names = s1.names ∧ s'.nonzero = s1.nonzero ∧ s'.last = s1.last ∧ s'.msvc = s1.msvc ∧ s'.gnu_ld = s1.gnu_ld) ∧ ∃ i l,
      (∀ k, find s'.zero k = if k = a.name ∧ (s1.last = true ∨ prefer = true ∧ zero = true) then some (a,i,l) else find s1.zero k) ∧
      ∀ k, find s'.anti k = if k = a.name ∧ a.search = anti then some (a,i,l) else find s1.anti k := by
  obtain ⟨⟨v,at_⟩,_,h⟩ := bound h
  obtain ⟨hm1,zeros,h⟩ := bound h
  have zeros : ∀ k, find hm1 k = if k = a.name ∧ (s1.last = true ∨ prefer = true ∧ zero = true) then some (a,p.1,at_) else find s1.zero k := by
    split at zeros
    · rename_i last
      obtain ⟨⟨_,_⟩,inserted,zeros⟩ := bound zeros
      cases ok_injective zeros
      intro k; rw [insert_ok (fun a b => compares a b) inserted]; simp [last]
    · rename_i last
      split at zeros
      · rename_i pre
        split at zeros
        · rename_i z
          obtain ⟨⟨_,_⟩,inserted,zeros⟩ := bound zeros
          cases ok_injective zeros
          intro k; rw [insert_ok (fun a b => compares a b) inserted]; simp [pre,z]
        · rename_i z; cases ok_injective zeros; intro k; simp [last,z]
      · rename_i pre; cases ok_injective zeros; intro k; simp [last,pre]
  split at h
  · rename_i is
    obtain ⟨⟨_,_⟩,inserted,h⟩ := bound h
    cases ok_injective h
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,_,_,zeros,fun k => by dsimp only; rw [insert_ok (fun a b => compares a b) inserted]; simp [is]⟩
  · rename_i is
    cases ok_injective h
    exact ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,_,_,zeros,fun k => by simp [is]⟩

/-- **`insert`**: the tables stay those of the aliases that names have, and only the name of `a` can have another one now. -/
theorem insert_keeps {objects : Objects (σ := σ)} {s s' : Selection (σ := σ)} {a : Alias} {prefer : Bool} {chosen : Bytes → Option Alias} (gnu : s.gnu_ld = false)
    (plain : Plain (σ := σ) a) (kept : Kept objects prefer s chosen) (h : Selection.insert false s objects a prefer = ok s') :
    (s'.last = s.last ∧ s'.msvc = s.msvc ∧ s'.gnu_ld = false) ∧ Kept objects prefer s' (after objects s.last s.msvc prefer chosen a) := by
  unfold Selection.insert at h
  have known : ∀ {p}, (if prefer = true then ok true else if s.gnu_ld = true then (do
      let co ← Slice.index_usize objects a.object
      ok co.lto_generated) else ok false) = ok p → p = prefer := fun {p} h => by
    cases prefer with
    | true => exact (ok_injective h).symm
    | false => rw [ite_eq_right Bool.false_ne_true,ite_eq_right (by rw [gnu]; exact Bool.false_ne_true)] at h; exact (ok_injective h).symm
  obtain ⟨p1,pre,h⟩ := bound h
  cases known pre
  obtain ⟨co,one,h⟩ := bound h
  obtain ⟨i,two,h⟩ := bound h
  obtain ⟨t,three,h⟩ := bound h
  have at_ : target objects a = ok t := by simp [target,one,two,three]
  obtain ⟨zero,is_zero,h⟩ := bound h
  have is_zero : zero = true ↔ Zero objects a := by
    have : Zero objects a ↔ t.section_number = bald_coff_types.IMAGE_SYM_ABSOLUTE ∧ t.value = 0#u32 :=
      ⟨fun ⟨_,x,y⟩ => by cases ok_injective (at_.symm.trans x); exact y,fun y => ⟨t,at_,y⟩⟩
    rw [this]
    split at is_zero
    · rename_i abs; have := ok_injective is_zero; simp [← this,abs]
    · rename_i abs; have := ok_injective is_zero; simp [← this,abs]
  obtain ⟨⟨b,hm⟩,first,h⟩ := bound h
  obtain ⟨b_,names_⟩ := first_ok first
  obtain ⟨⟨s1,place⟩,placed,h⟩ := bound h
  -- Once a place is given, the tables get the new alias.
  have give : ∀ {p}, place = some p → (s1.last = s.last ∧ s1.msvc = s.msvc ∧ s1.gnu_ld = false) → (∀ hs, s1.nonzero = some hs → nonzero_definitions objects = ok hs) →
      (∀ k, find s1.names k = if k = a.name then some a.fallback else find s.names k) → (∀ k, find s1.zero k = if k = a.name then none else find s.zero k) →
      (∀ k, find s1.anti k = if k = a.name then none else find s.anti k) →
      after objects s.last s.msvc prefer chosen a a.name = some a → (s'.last = s.last ∧ s'.msvc = s.msvc ∧ s'.gnu_ld = false) ∧
        Kept objects prefer s' (after objects s.last s.msvc prefer chosen a) := by
    intro p is modes cache n_ z_ a_ mine
    subst is
    obtain ⟨⟨n',c',l',m',g'⟩,i1,l1,zeros,antis⟩ := placed_ok h
    have others : ∀ k, k ≠ a.name → after objects s.last s.msvc prefer chosen a k = chosen k := fun k ne => by simp [after,ne]
    refine ⟨⟨l'.trans modes.1,m'.trans modes.2.1,g'.trans modes.2.2⟩,fun k => ?_,fun k => ?_,fun k x get => ?_,fun k d is may none_ => ?_,by rw [c']; exact cache⟩
    · rw [n',n_]
      by_cases e : k = a.name
      · subst e; simp [mine]
      · rw [others k e,ite_eq_right e]; exact kept.names k
    · rw [antis,a_]
      by_cases e : k = a.name
      · subst e; rw [mine]; by_cases z : a.search = anti <;> simp [z,Option.filter]
      · rw [others k e]; simp only [e,false_and,ite_false]; exact kept.anti k
    · rw [zeros,z_] at get
      rw [l',modes.1]
      rw [modes.1] at get
      by_cases e : k = a.name
      · subst e
        by_cases w : s.last = true ∨ prefer = true ∧ zero = true
        · simp only [w,and_self,ite_true] at get
          cases get
          exact ⟨mine,w.imp_right fun w => ⟨w.1,is_zero.mp w.2⟩⟩
        · simp [w] at get
      · simp only [e,false_and,ite_false] at get
        rw [others k e]; exact kept.zero k x get
    · rw [zeros,z_,modes.1] at none_
      rw [l',modes.1] at may ⊢
      by_cases e : k = a.name
      · subst e
        rw [mine] at is
        cases is
        have w : s.last = true ∨ prefer = true ∧ zero = true := may.imp_right fun w => ⟨w.1,is_zero.mpr w.2⟩
        simp [w] at none_
      · simp only [e,false_and,ite_false] at none_
        rw [others k e] at is
        exact kept.due k d is may none_
  have named := kept.names a.name
  cases here : chosen a.name with
  | none =>
    rw [here] at named
    have b_ : b = true := by rw [b_,named]; rfl
    subst b_
    rw [ite_eq_left rfl] at placed
    obtain ⟨_,_,placed⟩ := bound placed
    obtain ⟨_,_,placed⟩ := bound placed
    cases ok_injective placed
    refine give rfl ⟨rfl,rfl,gnu⟩ kept.cache (fun k => by rw [names_,named]; rfl) (fun k => ?_) (fun k => ?_) (by simp [after,here])
    · split
      · rename_i e
        subst e
        cases z : find s.zero a.name with
        | none => rfl
        | some x => have := (kept.zero _ x z).1; rw [here] at this; cases this
      · rfl
    · split
      · rename_i e
        subst e
        have := kept.anti a.name
        rw [here] at this
        simpa using this
      · rfl
  | some d =>
    rw [here] at named
    have b_ : b = false := by rw [b_,named]; rfl
    subst b_
    rw [ite_eq_right Bool.false_ne_true] at placed
    obtain ⟨nz,nz_,placed⟩ := bound placed
    have nz_ : nz = true ↔ prefer = true ∧ ¬Zero objects a := by
      rw [← is_zero]
      split at nz_ <;> rename_i w <;> have := ok_injective nz_ <;> simp [← this,w]
    obtain ⟨⟨place1,s2⟩,replaced,placed⟩ := bound placed
    cases ok_injective placed
    have same_names : ∀ k, find hm k = find s.names k := fun k => by
      rw [names_,named]
      split
      · rename_i e; subst e; rw [named]; rfl
      · rfl
    obtain ⟨modes,cache,cannot,can⟩ := replace_ok (s := {s with names := hm}) gnu plain kept.cache replaced
    -- The place is free just when the rule says so.
    have anti_ : (find s.anti a.name).isSome = true ↔ d.search = anti := by
      have := kept.anti a.name
      rw [here] at this
      cases w : find s.anti a.name <;> rw [w] at this <;> by_cases z : d.search = anti <;> simp [z,Option.filter] at this ⊢
    have zero_ : ∀ x, find s.zero a.name = some x → x.1 = d ∧ (s.last = true ∨ prefer = true ∧ Zero objects d) := fun x get => by
      obtain ⟨is,may⟩ := kept.zero _ x get
      rw [here] at is
      cases is
      exact ⟨rfl,may⟩
    have free : Free objects {s with names := hm} a.name nz ↔ d.search = anti ∨ s.last = true ∨ prefer = true ∧ ¬Zero objects a ∧ Zero objects d ∧ ¬Strong objects d := by
      unfold Free
      dsimp only
      rw [anti_]
      refine or_congr_right ⟨?_,?_⟩
      · rintro ⟨may,x,get,strong⟩
        obtain ⟨rfl,why⟩ := zero_ x get
        by_cases l : s.last = true
        · exact .inl l
        · obtain ⟨p,na⟩ := nz_.mp (may.resolve_left l)
          exact .inr ⟨p,na,(why.resolve_left l).2,strong.resolve_left l⟩
      · intro w
        have may : s.last = true ∨ prefer = true ∧ Zero objects d := w.imp_right fun w => ⟨w.1,w.2.2.1⟩
        cases get : find s.zero a.name with
        | none =>
          obtain ⟨l,strong⟩ := kept.due _ d here may get
          exact ((w.resolve_left (by simp [l])).2.2.2 strong).elim
        | some x =>
          obtain ⟨rfl,_⟩ := zero_ x get
          exact ⟨w.imp_right fun w => nz_.mpr ⟨w.1,w.2.1⟩,x,rfl,w.imp_right fun w => w.2.2.2⟩
    have wins : Wins objects s.last s.msvc prefer d a ↔ May s a ∧ Free objects {s with names := hm} a.name nz := by
      rw [free]; simp only [Wins,May,and_assoc]
    -- If nothing changes, the tables fit as they are.
    have stay : ¬Wins objects s.last s.msvc prefer d a → after objects s.last s.msvc prefer chosen a = chosen := fun no => by
      funext k
      unfold after
      split
      · rename_i e; subst e; simp [here,no]
      · rfl
    by_cases may : May s a
    · obtain ⟨free',antis,names',zeros,zero1⟩ := can may
      dsimp only at antis names' zeros zero1
      by_cases f : Free objects {s with names := hm} a.name nz
      · have some_ := free'.mpr f
        obtain ⟨p,is⟩ := Option.isSome_iff_exists.mp some_
        refine give is modes cache (fun k => by rw [names',same_names]; simp [some_]) (fun k => ?_) antis (by simp [after,here,wins.mpr ⟨may,f⟩])
        split
        · rename_i e
          subst e
          rw [zero1,ite_eq_left (f.imp_right (·.1))]
        · rename_i e; exact zeros k e
      · have none_ : place = none := by
          cases place with
          | none => rfl
          | some p => exact (f (free'.mp rfl)).elim
        subst none_
        cases ok_injective h
        have no : ¬Wins objects s.last s.msvc prefer d a := fun w => f (wins.mp w).2
        rw [stay no]
        have na : ¬(find s.anti a.name).isSome = true := fun w => f (.inl w)
        refine ⟨modes,fun k => ?_,fun k => ?_,fun k x get => ?_,fun k e is why none_ => ?_,cache⟩
        · rw [names',same_names]; simpa using kept.names k
        · rw [antis]
          split
          · rename_i e
            subst e
            rw [here]
            have : ¬d.search = anti := fun w => na (anti_.mpr w)
            simp [Option.filter,this]
          · exact kept.anti k
        · rw [modes.1]
          by_cases e : k = a.name
          · subst e
            rw [zero1] at get
            split at get
            · cases get
            · exact kept.zero _ x get
          · rw [zeros k e] at get; exact kept.zero k x get
        · rw [modes.1] at why ⊢
          by_cases c : k = a.name
          · subst c
            rw [here] at is
            cases is
            by_cases get : find s.zero a.name = none
            · exact kept.due _ d here why get
            · obtain ⟨x,get⟩ := Option.ne_none_iff_exists'.mp get
              obtain ⟨xd,_⟩ := zero_ x get
              have l : ¬s.last = true := fun l => f (free.mpr (.inr (.inl l)))
              have n : nz = true := by
                by_contra n
                rw [zero1,ite_eq_right (by simp [na,l,n])] at none_
                rw [none_] at get; cases get
              refine ⟨by simpa using l,?_⟩
              by_contra strong
              exact f (free.mpr (.inr (.inr ⟨(nz_.mp n).1,(nz_.mp n).2,(why.resolve_left l).2,strong⟩)))
          · rw [zeros k c] at none_; exact kept.due k e is why none_
    · obtain ⟨rfl,rfl⟩ := cannot may
      cases ok_injective h
      rw [stay fun w => may (wins.mp w).1]
      exact ⟨modes,fun k => by rw [same_names]; exact kept.names k,kept.anti,kept.zero,kept.due,kept.cache⟩

#print axioms insert_keeps

end PeWeakRust
