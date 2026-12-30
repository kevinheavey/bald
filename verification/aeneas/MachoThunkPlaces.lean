import MachoThunk
import PartialLoop
import ParseRun

/-! Where Bald puts the thunks of a section. Each branch has a thunk that one branch to the same target writes, and no two thunks overlap. -/
open Aeneas Aeneas.Std Result bald_macho_thunks PartialLoop
open bald_macho_ids (AtomId OutputSectionId)
open std.collections.hash.map (HashMap)
namespace MachoThunkPlaces
-- Each rewrite below is used in only one of the two overflow modes.
set_option linter.unusedSimpArgs false

abbrev Key := AtomId × Std.U32

deriving instance DecidableEq for bald_macho_ids.AtomId
deriving instance DecidableEq for bald_macho_thunks.Target

theorem atom_eq (a b : AtomId) : bald_macho_ids.AtomId.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  obtain ⟨o,k⟩ := a
  obtain ⟨o',k'⟩ := b
  by_cases x : o = o' <;> by_cases y : k = k' <;>
    simp [bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq,bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq,
      bald_macho_ids.InputSectionId.Insts.CoreCmpPartialEqInputSectionId.eq,x,y,lift]

theorem first_kind (x) : Discriminant.read_discriminant (Target.Name x) = 0#isize := rfl
theorem second_kind (x y z) : Discriminant.read_discriminant (Target.Local x y z) = 1#isize := rfl
theorem third_kind (x y) : Discriminant.read_discriminant (Target.Unique x y) = 2#isize := rfl

theorem target_eq (a b : Target) : Target.Insts.CoreCmpEq.partialEqInst.eq a b = ok (decide (a = b)) := by
  have atoms (a b : AtomId) : bald_macho_ids.AtomId.Insts.CoreCmpPartialEqAtomId.eq a b = ok (decide (a = b)) := atom_eq a b
  cases a <;> cases b <;>
    simp [Target.Insts.CoreCmpPartialEqTarget.eq,first_kind,second_kind,third_kind,atoms,bald_macho_names.NameId.Insts.CoreCmpPartialEqNameId.eq,
      bald_macho_ids.ObjectId.Insts.CoreCmpPartialEqObjectId.eq,bald_macho_ids.SymbolId.Insts.CoreCmpPartialEqSymbolId.eq,lift]
  · split <;> [split; skip] <;> simp [*]
  · split <;> simp [*]

/-! ### Maps -/

/-- What a map has for a key. -/
def look {K V : Type} [DecidableEq K] (m : HashMap K V) (k : K) : Option V := (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

theorem look_new {K V : Type} [DecidableEq K] (m : HashMap K V) (q k : K) (v : V) :
    look ⟨(q,v) :: m.entries⟩ k = if k = q then some v else look m k := by
  unfold look
  by_cases h : k = q <;> simp [h]

/-- `m'` is `m` with `v` for `q`. -/
def Adds {K V : Type} [DecidableEq K] (m m' : HashMap K V) (q : K) (v : V) : Prop := ∀ k, look m' k = if k = q then some v else look m k

variable {th : BranchThunks} {a : AtomId} {r : Std.U32} {out : OutputSectionId}

theorem insert_is {slot : Slot} : Gives (BranchThunks.insert th a r slot) fun th' =>
    Adds th.sites th'.sites (a,r) slot ∧ a ∈ th'.atoms.keys ∧ ∀ b ∈ th.atoms.keys, b ∈ th'.atoms.keys := by
  unfold BranchThunks.insert
  refine Gives.step fun x one => Gives.step fun y two => Gives.ret ?_
  simp only [std.collections.hash.map.HashMap.insert] at one
  obtain ⟨old,_,one⟩ := bound one
  obtain rfl := ParseRun.same one
  refine ⟨fun k => look_new ..,?_⟩
  simp only [std.collections.hash.set.HashSet.insert] at two
  obtain ⟨found,search,two⟩ := bound two
  cases found with
  | true =>
    obtain rfl := ParseRun.same two
    refine ⟨?_,fun b h => h⟩
    generalize th.atoms.keys = keys at search
    induction keys with
    | nil => simp [std.collections.hash.set.search] at search
    | cons k keys ih =>
      obtain ⟨y,is,search⟩ := bound search
      obtain rfl := ParseRun.same is
      rw [atom_eq] at search
      obtain ⟨f,is,search⟩ := bound search
      obtain rfl := ParseRun.same is
      by_cases h : k = a
      · exact h ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by simpa only [h,decide_false,Bool.false_eq_true,ite_false] using search))
  | false =>
    obtain rfl := ParseRun.same two
    exact ⟨List.mem_cons_self,fun b h => List.mem_cons_of_mem _ h⟩

theorem look_mem {K V : Type} [DecidableEq K] {m : HashMap K V} {k : K} {v : V} (h : look m k = some v) : (k,v) ∈ m.entries := by
  unfold look at h
  obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp h
  have same : k = e.1 := by simpa using List.find?_some found
  exact same ▸ List.mem_of_find?_eq_some found

/-- A branch gets the thunk that its atom already has for the target, or the next. -/
theorem assign_is {site : Site} {next : Std.U64} {slots : HashMap Target Std.U64} : Gives (BranchThunks.assign th a out site next slots) fun x =>
    ∃ slot, Adds th.sites x.1.sites (a,site.relocation) slot ∧ (a ∈ x.1.atoms.keys ∧ ∀ b ∈ th.atoms.keys, b ∈ x.1.atoms.keys) ∧
      ((slot = ⟨out,next,true⟩ ∧ x.2.entries = (site.target,next) :: slots.entries) ∨
        ∃ o, (site.target,o) ∈ slots.entries ∧ slot = ⟨out,o,decide (o = next)⟩ ∧ x.2 = slots) := by
  intro x run
  simp only [BranchThunks.assign] at run
  obtain ⟨⟨e,back⟩,enter,run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨⟨o,put⟩,or_,run⟩ := bound run
  dsimp only [uncurry] at run
  obtain ⟨th',ins,run⟩ := bound run
  obtain rfl := ParseRun.same run
  obtain ⟨adds,atoms⟩ := insert_is th' ins
  refine ⟨_,adds,atoms,?_⟩
  simp only [HashMap.entry] at enter
  obtain ⟨n,at_,enter⟩ := bound enter
  rw [std.collections.hash.map.place.spec Target.Insts.CoreCmpEq _ _ (target_eq _)] at at_
  obtain rfl := ParseRun.same at_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same enter)
  cases found : slots.entries.findIdx? fun e => decide (site.target = e.1) with
  | none =>
    left
    rw [found] at or_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same or_)
    exact ⟨by simp,rfl⟩
  | some n =>
    obtain ⟨lt,here,_⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have here : site.target = slots.entries[n].1 := by simpa using here
    right
    rw [found] at or_
    simp only [std.collections.hash.map.Entry.or_insert,List.getElem?_eq_getElem lt] at or_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same or_)
    refine ⟨slots.entries[n].2,by rw [here]; exact List.getElem_mem lt,rfl,?_⟩
    simp [std.collections.hash.map.Entry.entries]

theorem len_is {K V : Type} {m : HashMap K V} : Gives (HashMap.len m) fun n => n.val = m.entries.length := by
  intro n run
  unfold HashMap.len at run
  split at run
  · rw [← ParseRun.same run]; rfl
  · simp at run

theorem extend_is {m new : HashMap Target Std.U64} :
    Gives (std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend Target.Insts.CoreCmpEq Target.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
      (std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectIntoIteratorPairIntoIter Target Std.U64 rustc_hash.FxBuildHasher alloc.alloc.Global)
      m new) fun m' => ∀ e ∈ m'.entries, e ∈ m.entries ∨ e ∈ new.entries := by
  unfold std.collections.hash.map.HashMap.Insts.CoreIterTraitsCollectExtendPair.extend
  refine Gives.step fun i into => ?_
  have mem : ∀ e ∈ (i : List (Target × Std.U64)), e ∈ new.entries := by
    have : (core.slice.Slice.ties new.entries).val = i := ParseRun.same into
    exact fun e h => (core.slice.Slice.ties new.entries).property.mem_iff.mp (this ▸ h)
  refine Gives.loops (fun x => (∀ e ∈ (x.1 : List (Target × Std.U64)), e ∈ new.entries) ∧ ∀ e ∈ x.2.entries, e ∈ m.entries ∨ e ∈ new.entries) ?_
    ⟨mem,fun e h => .inl h⟩
  rintro ⟨i,m'⟩ ⟨mem,held⟩
  refine Gives.step fun x next => ?_
  have next : ((i : List (Target × Std.U64)).head?,(i : List (Target × Std.U64)).tail) = x := ParseRun.same next
  subst next
  cases i with
  | nil => exact Gives.ret held
  | cons e i =>
    refine Gives.step fun x put => Gives.ret ⟨fun e h => mem e (List.mem_cons_of_mem _ h),fun q h => ?_⟩
    simp only [std.collections.hash.map.HashMap.insert] at put
    obtain ⟨old,_,put⟩ := bound put
    obtain rfl := ParseRun.same put
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr (mem _ List.mem_cons_self)
    · exact held q h

/-! ### What the branches have -/

/-- Branches with what their thunks jump to. -/
abbrev Done := List (Key × Target)

/-- Each branch has a slot, and one branch to the same target writes the thunk there. -/
def Served (out : OutputSectionId) (D : Done) (m : HashMap Key Slot) : Prop :=
  ∀ x ∈ D, ∃ slot, look m x.1 = some slot ∧ slot.out_sec = out ∧ ∃ y ∈ D, y.2 = x.2 ∧ look m y.1 = some ⟨out,slot.offset,true⟩

/-- A branch writes each thunk that a table of thunks lists. -/
def Backed (out : OutputSectionId) (D : Done) (m : HashMap Key Slot) (t : HashMap Target Std.U64) : Prop :=
  ∀ g o, (g,o) ∈ t.entries → ∃ y ∈ D, y.2 = g ∧ look m y.1 = some ⟨out,o,true⟩

/-- Every other branch keeps what it had. -/
def Others (old m : HashMap Key Slot) (D : Done) : Prop := ∀ k, (∀ x ∈ D, x.1 ≠ k) → look m k = look old k

variable {D : Done} {m m' old : HashMap Key Slot} {k : Key} {g : Target} {slot : Slot} {t : HashMap Target Std.U64}

theorem Adds.keeps (up : Adds m m' k slot) (fresh : ∀ x ∈ D, x.1 ≠ k) {y} (mem : y ∈ D) : look m' y.1 = look m y.1 :=
  (up y.1).trans (ite_eq_right (fresh y mem))

theorem Served.grows (served : Served out D m) (up : Adds m m' k slot) (fresh : ∀ x ∈ D, x.1 ≠ k) (sect : slot.out_sec = out)
    (by_ : slot.writes = true ∨ ∃ y ∈ D, y.2 = g ∧ look m y.1 = some ⟨out,slot.offset,true⟩) : Served out (D ++ [(k,g)]) m' := by
  intro x mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨s,at_,o,y,in_,same,writer⟩ := served x mem
    exact ⟨s,(up.keeps fresh mem).trans at_,o,y,List.mem_append_left _ in_,same,(up.keeps fresh in_).trans writer⟩
  · obtain rfl := List.mem_singleton.mp mem
    have here : look m' k = some slot := (up k).trans (ite_eq_left rfl)
    refine ⟨slot,here,sect,?_⟩
    rcases by_ with writes | ⟨y,in_,same,writer⟩
    · refine ⟨_,List.mem_append_right _ (List.mem_singleton.mpr rfl),rfl,here.trans (congrArg some ?_)⟩
      obtain ⟨_,_,_⟩ := slot
      cases sect; cases writes; rfl
    · exact ⟨y,List.mem_append_left _ in_,same,(up.keeps fresh in_).trans writer⟩

theorem Backed.grows (backed : Backed out D m t) (up : Adds m m' k slot) (fresh : ∀ x ∈ D, x.1 ≠ k) : Backed out (D ++ [(k,g)]) m' t := by
  intro q o h
  obtain ⟨y,in_,same,writer⟩ := backed q o h
  exact ⟨y,List.mem_append_left _ in_,same,(up.keeps fresh in_).trans writer⟩

theorem Others.grows (others : Others old m D) (up : Adds m m' k slot) : Others old m' (D ++ [(k,g)]) := by
  intro q no
  have : q ≠ k := fun h => no (k,g) (List.mem_append_right _ (List.mem_singleton.mpr rfl)) h.symm
  exact (up q).trans ((ite_eq_right this).trans (others q fun x mem => no x (List.mem_append_left _ mem)))

/-! ### One atom -/

/-- The thunks of one atom lie one after the other from `island`. -/
structure Row (island : Nat) (cur : Done) (m : HashMap Key Slot) (slots : HashMap Target Std.U64) : Prop where
  low : ∀ g o, (g,o) ∈ slots.entries → ∃ i < slots.entries.length, o.val = island + 12 * i
  spot : ∀ x ∈ cur, ∀ s, look m x.1 = some s → s.writes = true → ∃ i < slots.entries.length, s.offset.val = island + 12 * i
  one : ∀ x ∈ cur, ∀ y ∈ cur, ∀ s s', look m x.1 = some s → look m y.1 = some s' → s.writes = true → s'.writes = true →
    s.offset = s'.offset → x.1 = y.1

/-- The branch of a site, and what its thunk jumps to. -/
def key (a : AtomId) (s : Site) : Key × Target := ((a,s.relocation),s.target)

structure Inner (out : OutputSectionId) (D : Done) (before : BranchThunks) (a : AtomId) (island : Nat) (sites : List Site)
    (x : alloc.vec.into_iter.IntoIter Site × BranchThunks × HashMap Target Std.U64) (cur : Done) : Prop where
  split : sites.map (key a) = cur ++ (alloc.vec.Vec.val x.1).map (key a)
  served : Served out (D ++ cur) x.2.1.sites
  backed : Backed out (D ++ cur) x.2.1.sites x.2.2
  others : Others before.sites x.2.1.sites cur
  row : Row island cur x.2.1.sites x.2.2
  count : x.2.2.entries.length ≤ cur.length
  atoms : (∀ y ∈ cur, y.1.1 ∈ x.2.1.atoms.keys) ∧ ∀ b ∈ before.atoms.keys, b ∈ x.2.1.atoms.keys

variable {before : BranchThunks} {island : Nat} {sites : List Site} {it it' : alloc.vec.into_iter.IntoIter Site} {slots : HashMap Target Std.U64}
  {cur : Done} {site : Site} {latest : HashMap Target Std.U64}

theorem Row.kept (row : Row island cur m slots) (up : Adds m m' k slot) (fresh : ∀ x ∈ cur, x.1 ≠ k) {slots' : HashMap Target Std.U64}
    (more : slots.entries.length ≤ slots'.entries.length)
    (low : ∀ g o, (g,o) ∈ slots'.entries → ∃ i < slots'.entries.length, o.val = island + 12 * i)
    (new : slot.writes = true → slot.offset.val = island + 12 * slots.entries.length ∧ slots.entries.length < slots'.entries.length) :
    Row island (cur ++ [(k,g)]) m' slots' := by
  have here : look m' k = some slot := (up k).trans (ite_eq_left rfl)
  -- A branch wrote a thunk before, or this one writes a new one.
  have cases_ : ∀ x ∈ cur ++ [(k,g)], ∀ s, look m' x.1 = some s → s.writes = true →
      (x ∈ cur ∧ look m x.1 = some s) ∨ (x.1 = k ∧ s = slot) := by
    intro x mem s at_ writes
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl ⟨mem,(up.keeps fresh mem).symm.trans at_⟩
    · obtain rfl := List.mem_singleton.mp mem
      exact .inr ⟨rfl,(Option.some.inj (here.symm.trans at_)).symm⟩
  refine ⟨low,fun x mem s at_ writes => ?_,fun x mx y my s s' ax ay wx wy same => ?_⟩
  · rcases cases_ x mem s at_ writes with ⟨mem,at_⟩ | ⟨_,rfl⟩
    · obtain ⟨i,lt,is⟩ := row.spot x mem s at_ writes
      exact ⟨i,by omega,is⟩
    · obtain ⟨is,lt⟩ := new writes
      exact ⟨_,lt,is⟩
  · rcases cases_ x mx s ax wx with ⟨mx,ax⟩ | ⟨kx,rfl⟩ <;> rcases cases_ y my s' ay wy with ⟨my,ay⟩ | ⟨ky,rfl⟩
    · exact row.one x mx y my s s' ax ay wx wy same
    · obtain ⟨i,lt,is⟩ := row.spot x mx s ax wx
      have := (new wy).1
      have := congrArg UScalar.val same
      omega
    · obtain ⟨i,lt,is⟩ := row.spot y my s' ay wy
      have := (new wx).1
      have := congrArg UScalar.val same
      omega
    · exact kx.trans ky.symm

theorem Inner.next {th' : BranchThunks} {slots' : HashMap Target Std.U64} (inner : Inner out D before a island sites (it,th,slots) cur)
    (fresh : ∀ x ∈ D ++ cur, x.1 ≠ (a,site.relocation)) (left : alloc.vec.Vec.val it = site :: alloc.vec.Vec.val it')
    (up : Adds th.sites th'.sites (a,site.relocation) slot) (atoms : a ∈ th'.atoms.keys ∧ ∀ b ∈ th.atoms.keys, b ∈ th'.atoms.keys)
    (sect : slot.out_sec = out) (by_ : slot.writes = true ∨ ∃ y ∈ D ++ cur, y.2 = site.target ∧ look th.sites y.1 = some ⟨out,slot.offset,true⟩)
    (backed : Backed out (D ++ (cur ++ [key a site])) th'.sites slots') (row : Row island (cur ++ [key a site]) th'.sites slots')
    (count : slots'.entries.length ≤ slots.entries.length + 1) :
    Inner out D before a island sites (it',th',slots') (cur ++ [key a site]) where
  split := by
    rw [inner.split]
    change cur ++ (alloc.vec.Vec.val it).map _ = _
    rw [left]; simp
  served := by rw [← List.append_assoc]; exact inner.served.grows up fresh sect by_
  backed := backed
  others := inner.others.grows up
  row := row
  count := by have := inner.count; simp only [List.length_append,List.length_singleton]; dsimp only at *; omega
  atoms := by
    refine ⟨fun y mem => ?_,fun b h => atoms.2 b (inner.atoms.2 b h)⟩
    rcases List.mem_append.mp mem with mem | mem
    · exact atoms.2 _ (inner.atoms.1 y mem)
    · obtain rfl := List.mem_singleton.mp mem; exact atoms.1

/-- A thunk of the atom's own. -/
theorem Inner.own (inner : Inner out D before a island sites (it,th,slots) cur) (fresh : ∀ x ∈ D ++ cur, x.1 ≠ (a,site.relocation))
    (left : alloc.vec.Vec.val it = site :: alloc.vec.Vec.val it') {next : Std.U64} (is : next.val = island + 12 * slots.entries.length) :
    Gives (BranchThunks.assign th a out site next slots) fun x => Inner out D before a island sites (it',x.1,x.2) (cur ++ [key a site]) := by
  intro x run
  have row : Row island cur th.sites slots := inner.row
  obtain ⟨slot,up,atoms,kind⟩ := assign_is x run
  have apart : ∀ x ∈ cur, x.1 ≠ (a,site.relocation) := fun x mem => fresh x (List.mem_append_right _ mem)
  rcases kind with ⟨rfl,new⟩ | ⟨o,had,rfl,same⟩
  · have len := congrArg List.length new
    rw [List.length_cons] at len
    refine inner.next fresh left up atoms rfl (.inl rfl) ?_ (row.kept up apart (by omega) ?_ fun _ => ⟨is,by omega⟩) (by omega)
    · intro g o h
      rw [new] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact ⟨key a site,List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)),rfl,(up _).trans (ite_eq_left rfl)⟩
      · rw [← List.append_assoc]; exact inner.backed.grows up fresh g o h
    · intro g o h
      rw [new] at h
      rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨slots.entries.length,by omega,is⟩
      · obtain ⟨i,lt,is⟩ := row.low g o h
        exact ⟨i,by omega,is⟩
  · obtain ⟨i,lt,at_⟩ := row.low _ o had
    rw [same]
    refine inner.next fresh left up atoms rfl (.inr (inner.backed _ o had)) ?_ (row.kept up apart (Nat.le_refl _) row.low fun writes => ?_) (by omega)
    · rw [← List.append_assoc]; exact inner.backed.grows up fresh
    · have : o = next := by simpa using writes
      subst this; omega

/-- A thunk of an atom before. -/
theorem Inner.shared {o : Std.U64} (inner : Inner out D before a island sites (it,th,slots) cur) (fresh : ∀ x ∈ D ++ cur, x.1 ≠ (a,site.relocation))
    (left : alloc.vec.Vec.val it = site :: alloc.vec.Vec.val it') (held : ∃ y ∈ D ++ cur, y.2 = site.target ∧ look th.sites y.1 = some ⟨out,o,true⟩) :
    Gives (BranchThunks.insert th a site.relocation ⟨out,o,false⟩) fun x => Inner out D before a island sites (it',x,slots) (cur ++ [key a site]) := by
  intro x run
  have row : Row island cur th.sites slots := inner.row
  obtain ⟨up,atoms⟩ := insert_is x run
  refine inner.next fresh left up atoms rfl (.inr held) ?_ (row.kept up (fun x mem => fresh x (List.mem_append_right _ mem)) (le_refl _)
    row.low fun writes => by simp at writes) (by omega)
  rw [← List.append_assoc]; exact inner.backed.grows up fresh

theorem next_is {T : Type} {it : alloc.vec.into_iter.IntoIter T} : Gives (alloc.vec.into_iter.IteratorIntoIter.next it) fun x =>
    (x.1 = none ∧ alloc.vec.Vec.val it = []) ∨ ∃ y, x.1 = some y ∧ alloc.vec.Vec.val it = y :: alloc.vec.Vec.val x.2 := by
  intro x run
  unfold alloc.vec.into_iter.IteratorIntoIter.next at run
  split at run
  · rename_i nil
    obtain rfl := ParseRun.same run
    exact .inl ⟨rfl,nil⟩
  · rename_i hd tl cons
    obtain rfl := ParseRun.same run
    exact .inr ⟨hd,rfl,cons.trans (by rw [alloc.vec.Vec.from_val])⟩

theorem get_is {K V : Type} [DecidableEq K] {eq : core.cmp.Eq K} (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (m : HashMap K V) (q : K) :
    HashMap.get (core.borrow.Borrow.Blanket K) eq m q = ok (look m q) :=
  HashMap.get.spec _ eq m q id (fun _ _ => rfl) (same q)

theorem most : Std.U64.max = 2^64 - 1 := by simp [Std.U64.max,U64.numBits]

/-- The place of the next thunk. -/
theorem after {n : Std.Usize} {base : Std.U64} (count : n.val = slots.entries.length) (small : base.val + 12 * slots.entries.length < 2^63) :
    ∃ w next : Std.U64, (UScalar.cast .U64 n) * THUNK_SIZE = ok w ∧ Std.U64.wrapping_mul (UScalar.cast .U64 n) THUNK_SIZE = w ∧
      base + w = ok next ∧ Std.U64.wrapping_add base w = next ∧ next.val = base.val + 12 * slots.entries.length := by
  have twelve : THUNK_SIZE.val = 12 := by unfold THUNK_SIZE; rfl
  have wide := ParseRun.widened64 n
  obtain ⟨w,mul,mul',vw⟩ := Straight.times64 (UScalar.cast .U64 n) THUNK_SIZE (by rw [most,wide,twelve]; omega)
  obtain ⟨z,add,add',vz⟩ := Straight.plus64 base w (by rw [most,vw,wide,twelve]; omega)
  exact ⟨w,z,mul,mul',add,add',by rw [vz,vw,wide,twelve]; omega⟩

/-- All branches of an atom get their thunks. -/
theorem inner_done {base shift offset : Std.U64} (small : base.val + 12 * sites.length < 2^63) (fresh : (D ++ sites.map (key a)).map Prod.fst |>.Nodup)
    (held : Backed out D before.sites latest) {x} (cur : Done) (inner : Inner out D before a base.val sites x cur) :
    Gives (place_islands_loop0_loop0 x.1 x.2.1 out latest shift offset a base x.2.2) fun (y : BranchThunks × HashMap Target Std.U64) =>
      ∃ it, alloc.vec.Vec.val it = [] ∧ Inner out D before a base.val sites (it,y.1,y.2) (sites.map (key a)) := by
  unfold place_islands_loop0_loop0
  refine Gives.loops (fun x => ∃ cur, Inner out D before a base.val sites x cur) ?_ ⟨cur,inner⟩
  rintro ⟨it,th,slots⟩ ⟨cur,inner⟩
  dsimp only
  unfold place_islands_loop0_loop0.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases next_is _ next with ⟨no,left⟩ | ⟨site,some_,left⟩
  · dsimp only at no; subst no
    refine Gives.ret ⟨it,left,?_⟩
    have split := inner.split
    dsimp only at split
    rw [left] at split
    simp only [List.map_nil,List.append_nil] at split
    exact split ▸ inner
  · dsimp only at some_ left; subst some_
    have split := inner.split
    dsimp only at split
    rw [left] at split
    have count := inner.count
    dsimp only at count
    have total := congrArg List.length split
    simp only [List.length_map,List.length_append,List.length_cons] at total
    have fresh' : ∀ x ∈ D ++ cur, x.1 ≠ (a,site.relocation) := by
      intro x mem same
      rw [split,List.map_cons,← List.append_assoc,List.map_append,List.nodup_append] at fresh
      exact fresh.2.2 x.1 (List.mem_map_of_mem mem) (a,site.relocation) (by simp [key]) same
    -- The atom's own thunk, in each of the three places where Bald asks for one.
    have own (next : Std.U64) (is : next.val = base.val + 12 * slots.entries.length) (x) (run : BranchThunks.assign th a out site next slots = ok x) :
        ∃ cur, Inner out D before a base.val sites (it',x.1,x.2) cur := ⟨_,inner.own fresh' left is x run⟩
    refine Gives.step fun i _ => Gives.step fun at_ _ => Gives.step fun i1 _ => Gives.step fun i2 _ => Gives.step fun reach _ => ?_
    rw [get_is target_eq,bind_ok]
    cases had : look latest site.target with
    | none =>
      refine Gives.step fun n len => ?_
      have len := len_is n len
      obtain ⟨w,next,mul,mul',add,add',is⟩ := after (base := base) len (by omega)
      simp only [lift,bind_ok,mul,mul',add,add']
      exact Gives.step fun x run => Gives.ret (own next is x run)
    | some o =>
      refine Gives.step fun i3 _ => ?_
      split
      · refine Gives.step fun b has => ?_
        cases b with
        | true =>
          simp only [ite_true]
          refine Gives.step fun n len => ?_
          have len := len_is n len
          obtain ⟨w,next,mul,mul',add,add',is⟩ := after (base := base) len (by omega)
          simp only [lift,bind_ok,mul,mul',add,add']
          exact Gives.step fun x run => Gives.ret (own next is x run)
        | false =>
          simp only [Bool.false_eq_true,ite_false]
          refine Gives.step fun x run => Gives.ret ⟨_,inner.shared fresh' left ?_ x run⟩
          obtain ⟨y,mem,same,writer⟩ := held _ o (look_mem had)
          refine ⟨y,List.mem_append_left _ mem,same,(inner.others y.1 fun x mx same => ?_).trans writer⟩
          rw [split,List.map_append,List.nodup_append] at fresh
          exact fresh.2.2 y.1 (List.mem_map_of_mem mem) x.1 (by
            rw [List.map_append]; exact List.mem_append_left _ (List.mem_map_of_mem mx)) same.symm
      · refine Gives.step fun n len => ?_
        have len := len_is n len
        obtain ⟨w,next,mul,mul',add,add',is⟩ := after (base := base) len (by omega)
        simp only [lift,bind_ok,mul,mul',add,add']
        exact Gives.step fun x run => Gives.ret (own next is x run)

/-! ### One section -/

/-- A code atom: its offset, and its branches that may need a thunk. -/
abbrev Part := Std.U64 × AtomId × alloc.vec.Vec Site

def sizeOf (objects : Slice bald_macho_input.MachoObject) (a : AtomId) : Nat :=
  ((objects.val[a.object.val]?.bind fun x => x.sections.val[a.section.val]?).map fun s => s.size.val).getD 0

def endOf (objects : Slice bald_macho_input.MachoObject) (p : Part) : Nat := p.1.val + sizeOf objects p.2.1

/-- The branches of the atoms. -/
def all (parts : List Part) : Done := parts.flatMap fun p => p.2.2.val.map (key p.2.1)

/-- How far the islands before number `j` push what follows them. -/
def prior (islands : List (Std.U64 × Std.U64)) (j : Nat) : Nat := ((islands.take j).getLast?.map fun e => e.2.val).getD 0

/-- What Bald may take for granted: the atoms lie one after the other, no branch comes twice, and the output is not huge. -/
structure Fits (objects : Slice bald_macho_input.MachoObject) (alignment : Std.U64) (parts : List Part) : Prop where
  order : parts.Pairwise fun p q => endOf objects p ≤ endOf objects q
  low : ∀ p ∈ parts, endOf objects p < 2^61
  small : (parts.map fun p => 3 + 12 * p.2.2.val.length + alignment.val).sum < 2^61
  once : ((all parts).map Prod.fst).Nodup

/-- The thunks lie in the islands, and none overlaps another. An island lies between the end of an atom and what followed the atom. -/
structure Laid (objects : Slice bald_macho_input.MachoObject) (parts : List Part) (islands : List (Std.U64 × Std.U64)) (shift : Nat) (D : Done)
    (m : HashMap Key Slot) : Prop where
  inside : ∀ x ∈ D, ∀ s, look m x.1 = some s → s.writes = true → ∃ (j : Nat) (e sh : Std.U64), islands[j]? = some (e,sh) ∧
    e.val + prior islands j ≤ s.offset.val ∧ s.offset.val + 12 ≤ e.val + sh.val
  apart : ∀ x ∈ D, ∀ y ∈ D, ∀ s s', look m x.1 = some s → look m y.1 = some s' → s.writes = true → s'.writes = true →
    x.1 = y.1 ∨ s.offset.val + 12 ≤ s'.offset.val ∨ s'.offset.val + 12 ≤ s.offset.val
  grows : ∀ (j : Nat) (e sh : Std.U64), islands[j]? = some (e,sh) → prior islands j ≤ sh.val
  last : prior islands islands.length = shift
  ends : ∀ e ∈ islands, ∃ p ∈ parts, e.1.val = endOf objects p
  sorted : islands.Pairwise fun e f => e.1.val ≤ f.1.val

variable {objects : Slice bald_macho_input.MachoObject} {alignment : Std.U64} {parts ps : List Part} {islands : List (Std.U64 × Std.U64)} {p : Part}

theorem all_more : all (ps ++ [p]) = all ps ++ p.2.2.val.map (key p.2.1) := by simp [all]

theorem Others.same {cur : Done} (others : Others m m' cur) (once : ((D ++ cur).map Prod.fst).Nodup) {x} (mem : x ∈ D) : look m' x.1 = look m x.1 :=
  others x.1 fun y my same => by
    rw [List.map_append,List.nodup_append] at once
    exact once.2.2 x.1 (List.mem_map_of_mem mem) y.1 (List.mem_map_of_mem my) same.symm

theorem Backed.over {cur : Done} (backed : Backed out D m t) (others : Others m m' cur) (once : ((D ++ cur).map Prod.fst).Nodup) :
    Backed out (D ++ cur) m' t := by
  intro g o h
  obtain ⟨y,mem,same,writer⟩ := backed g o h
  exact ⟨y,List.mem_append_left _ mem,same,(others.same once mem).trans writer⟩

theorem prior_old {islands new : List (Std.U64 × Std.U64)} {j : Nat} (le : j ≤ islands.length) : prior (islands ++ new) j = prior islands j := by
  simp only [prior,List.take_append_of_le_length le]

theorem prior_new {islands : List (Std.U64 × Std.U64)} {e sh : Std.U64} : prior (islands ++ [(e,sh)]) (islands ++ [(e,sh)]).length = sh.val := by
  rw [prior,List.take_length]; simp

/-- An atom without a thunk of its own. -/
theorem Laid.skip {cur : Done} {shift : Nat} (laid : Laid objects ps islands shift D m) (others : Others m m' cur) (once : ((D ++ cur).map Prod.fst).Nodup)
    (no : ∀ x ∈ cur, ∀ s, look m' x.1 = some s → s.writes = true → False) : Laid objects (ps ++ [p]) islands shift (D ++ cur) m' where
  inside x mem s at_ writes := by
    rcases List.mem_append.mp mem with mem | mem
    · exact laid.inside x mem s ((others.same once mem).symm.trans at_) writes
    · exact (no x mem s at_ writes).elim
  apart x mx y my s s' ax ay wx wy := by
    rcases List.mem_append.mp mx with mx | mx <;> rcases List.mem_append.mp my with my | my
    · exact laid.apart x mx y my s s' ((others.same once mx).symm.trans ax) ((others.same once my).symm.trans ay) wx wy
    · exact (no y my s' ay wy).elim
    · exact (no x mx s ax wx).elim
    · exact (no x mx s ax wx).elim
  grows := laid.grows
  last := laid.last
  ends e mem := by obtain ⟨q,mem,is⟩ := laid.ends e mem; exact ⟨q,List.mem_append_left _ mem,is⟩
  sorted := laid.sorted

/-- An atom with an island of `n` thunks from `at_`. -/
theorem Laid.more {cur : Done} {shift at_ n : Nat} {e sh : Std.U64} {slots : HashMap Target Std.U64} (laid : Laid objects ps islands shift D m)
    (others : Others m m' cur) (once : ((D ++ cur).map Prod.fst).Nodup) (row : Row at_ cur m' slots) (len : slots.entries.length = n)
    (is : e.val = endOf objects p) (low : e.val + shift ≤ at_) (high : at_ + 12 * n ≤ e.val + sh.val)
    (top : ∀ x ∈ D, ∀ s, look m x.1 = some s → s.writes = true → s.offset.val + 12 ≤ e.val + shift) (up : shift ≤ sh.val)
    (later : ∀ q ∈ ps, endOf objects q ≤ endOf objects p) : Laid objects (ps ++ [p]) (islands ++ [(e,sh)]) sh.val (D ++ cur) m' where
  inside x mem s here writes := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j,e',sh',island,lo,hi⟩ := laid.inside x mem s ((others.same once mem).symm.trans here) writes
      have lt := (List.getElem?_eq_some_iff.mp island).1
      exact ⟨j,e',sh',by rw [List.getElem?_append_left lt]; exact island,by rw [prior_old (by omega)]; exact lo,hi⟩
    · obtain ⟨i,lt,off⟩ := row.spot x mem s here writes
      refine ⟨islands.length,e,sh,by simp,?_,by omega⟩
      rw [prior_old (Nat.le_refl _),laid.last]; omega
  apart x mx y my s s' ax ay wx wy := by
    rcases List.mem_append.mp mx with mx | mx <;> rcases List.mem_append.mp my with my | my
    · exact laid.apart x mx y my s s' ((others.same once mx).symm.trans ax) ((others.same once my).symm.trans ay) wx wy
    · obtain ⟨i,lt,off⟩ := row.spot y my s' ay wy
      have := top x mx s ((others.same once mx).symm.trans ax) wx
      omega
    · obtain ⟨i,lt,off⟩ := row.spot x mx s ax wx
      have := top y my s' ((others.same once my).symm.trans ay) wy
      omega
    · obtain ⟨i,lt,off⟩ := row.spot x mx s ax wx
      obtain ⟨j,lt',off'⟩ := row.spot y my s' ay wy
      by_cases same : i = j
      · exact .inl (row.one x mx y my s s' ax ay wx wy (UScalar.eq_of_val_eq (by omega)))
      · omega
  grows j e' sh' island := by
    by_cases lt : j < islands.length
    · rw [List.getElem?_append_left lt] at island
      rw [prior_old (by omega)]; exact laid.grows j e' sh' island
    · have : j = islands.length := by
        have := (List.getElem?_eq_some_iff.mp island).1
        simp at this; omega
      subst this
      simp only [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at island
      rw [prior_old (Nat.le_refl _),laid.last,← island.2]; exact up
  last := prior_new
  ends e' mem := by
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q,mem,is⟩ := laid.ends e' mem; exact ⟨q,List.mem_append_left _ mem,is⟩
    · obtain rfl := List.mem_singleton.mp mem; exact ⟨p,by simp,is⟩
  sorted := by
    refine List.pairwise_append.mpr ⟨laid.sorted,List.pairwise_singleton ..,fun e' mem f' only_ => ?_⟩
    obtain rfl := List.mem_singleton.mp only_
    obtain ⟨q,mq,at_⟩ := laid.ends e' mem
    have := later q mq
    dsimp only; omega

theorem align_is {v d : Std.U64} : Gives (align_up v d) fun r => ∀ z, r = .Ok z → v.val ≤ z.val ∧ z.val < v.val + d.val := by
  intro r run z is
  subst is
  simp only [align_up,lift,bind_ok,core.option.Option.Insts.AnyhowContextTNever.context] at run
  have spec := UScalar.checked_next_multiple_of_spec v d
  cases found : U64.checked_next_multiple_of v d with
  | none => rw [found] at run; simp at run
  | some n =>
    rw [found] at run
    rw [show UScalar.checked_next_multiple_of v d = some n from found] at spec
    obtain ⟨pos,is⟩ := spec
    have : n = z := by simpa using run
    subst this
    rw [is]
    refine ⟨(UScalar.roundUp_spec _ _ pos).1,?_⟩
    have := Nat.mul_div_le (v.val + d.val - 1) d.val
    unfold UScalar.roundUp
    omega

structure Outer (out : OutputSectionId) (before : BranchThunks) (objects : Slice bald_macho_input.MachoObject) (alignment : Std.U64) (parts : List Part)
    (x : alloc.vec.into_iter.IntoIter Part × BranchThunks × HashMap Target Std.U64 × alloc.vec.Vec (Std.U64 × Std.U64) × Std.U64) (ps : List Part) : Prop where
  split : parts = ps ++ alloc.vec.Vec.val x.1
  served : Served out (all ps) x.2.1.sites
  backed : Backed out (all ps) x.2.1.sites x.2.2.1
  others : Others before.sites x.2.1.sites (all ps)
  laid : Laid objects ps x.2.2.2.1.val x.2.2.2.2.val (all ps) x.2.1.sites
  top : ∀ p ∈ alloc.vec.Vec.val x.1, ∀ y ∈ all ps, ∀ s, look x.2.1.sites y.1 = some s → s.writes = true →
    s.offset.val + 12 ≤ endOf objects p + x.2.2.2.2.val
  bound : x.2.2.2.2.val ≤ (ps.map fun p => 3 + 12 * p.2.2.val.length + alignment.val).sum
  atoms : (∀ y ∈ all ps, y.1.1 ∈ x.2.1.atoms.keys) ∧ ∀ b ∈ before.atoms.keys, b ∈ x.2.1.atoms.keys

theorem empty_is {K V : Type} [DecidableEq K] (k : K) : look (⟨[]⟩ : HashMap K V) k = none := rfl

theorem size_is {i j : Std.Usize} {x : bald_macho_input.MachoObject} {s : bald_macho_input.MachoSection} (hi : i.val = a.object.val) (hj : j.val = a.section.val)
    (obj : Slice.index_usize objects i = ok x)
    (sect : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_input.MachoSection) x.sections j = ok s) : s.size.val = sizeOf objects a := by
  have one : objects.val[a.object.val]? = some x := by
    simp only [Slice.index_usize,Slice.getElem?_Usize_eq,hi] at obj
    split at obj
    · simp at obj
    · rename_i y at_
      rw [at_,ParseRun.same obj]
  have two : x.sections.val[a.section.val]? = some s := hj ▸ got s sect
  simp [sizeOf,one,two]

theorem fails {T E : Type} {e : E} : Gives (core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual T (core.convert.FromSame E) (.Err e))
    fun r => ∃ e, r = .Err e := by
  intro r run
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from,bind_ok] at run
  obtain ⟨_,_,run⟩ := bound run
  exact ⟨_,(ParseRun.same run).symm⟩

/-- One more atom gets its island. -/
theorem outer_step {x} {objects} (fits : Fits objects alignment parts) (outer : Outer out before objects alignment parts x ps) {incremental : Bool} :
    Gives (place_islands_loop0.body ⟨[]⟩ objects incremental out alignment x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun r => match r with
      | .cont y => ∃ ps, Outer out before objects alignment parts y ps
      | .done (.Ok (islands,shift),th) => Outer out before objects alignment parts ((alloc.vec.Vec.new Part : alloc.vec.into_iter.IntoIter Part),th,x.2.2.1,islands,shift) parts
      | .done (.Err _,_) => True := by
  obtain ⟨it,th,latest,islands,shift⟩ := x
  obtain ⟨split,served,backed,others,laid,top,bound_,atoms⟩ := outer
  dsimp only at *
  unfold place_islands_loop0.body
  refine Gives.step fun ⟨o,it'⟩ next => ?_
  rcases next_is _ next with ⟨no,left⟩ | ⟨⟨offset,a,sites⟩,some_,left⟩
  · dsimp only at no; subst no
    refine Gives.ret ?_
    rw [left,List.append_nil] at split
    subst split
    exact ⟨by simp,served,backed,others,laid,by simp,bound_,atoms⟩
  · dsimp only at some_ left; subst some_
    rw [left] at split
    -- What the atoms so far and this one say about sizes and names.
    have member : (offset,a,sites) ∈ parts := by rw [split]; simp
    have low := fits.low _ member
    have small := fits.small
    rw [split,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at small
    dsimp only at small
    have order := fits.order
    rw [split,List.pairwise_append] at order
    have later := (List.pairwise_cons.mp order.2.1).1
    have once := fits.once
    rw [split,show ps ++ (offset,a,sites) :: alloc.vec.Vec.val it' = (ps ++ [(offset,a,sites)]) ++ alloc.vec.Vec.val it' by simp,all,List.flatMap_append,
      List.map_append] at once
    replace once := (List.nodup_append.mp once).1
    rw [show List.flatMap _ (ps ++ [(offset,a,sites)]) = all (ps ++ [(offset,a,sites)]) from rfl,all_more] at once
    dsimp only at once
    refine Gives.step fun oi hoi => Gives.step fun i hi => Gives.step fun x obj => Gives.step fun si hsi => Gives.step fun j hj => Gives.step fun s sect => ?_
    obtain rfl := ParseRun.same hoi
    obtain rfl := ParseRun.same hsi
    have hi : i.val = a.object.val := by rw [← ParseRun.same hi]; exact ParseRun.widened _
    have hj : j.val = a.section.val := by rw [← ParseRun.same hj]; exact ParseRun.widened _
    have size := size_is hi hj obj sect
    have end_ : endOf objects (offset,a,sites) = offset.val + s.size.val := by rw [size]; rfl
    rw [end_] at low
    obtain ⟨e,add,add',ve⟩ := Straight.plus64 offset s.size (by rw [most]; omega)
    obtain ⟨f,sum,sum',vf⟩ := Straight.plus64 e shift (by rw [most]; omega)
    simp only [lift,add,add',sum,sum',bind_ok]
    refine Gives.step fun rounded align => ?_
    have align := align_is _ align
    cases rounded with
    | Err err =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      exact Gives.step fun r3 same => Gives.ret (by obtain ⟨_,rfl⟩ := fails _ same; trivial)
    | Ok base =>
      obtain ⟨from_,to_⟩ := align _ rfl
      have four : (4#u64 : Std.U64).val = 4 := rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Gives.step fun sites' into => ?_
      obtain rfl : sites = sites' := ParseRun.same into
      have fresh : ((all ps ++ sites.val.map (key a)).map Prod.fst).Nodup := once
      have start : Inner out (all ps) th a base.val sites.val ((sites : alloc.vec.into_iter.IntoIter Site),th,(⟨[]⟩ : HashMap Target Std.U64)) [] :=
        ⟨by simp,by simpa using served,fun g o h => by simp at h,fun _ _ => rfl,
          ⟨fun g o h => by simp at h,by simp,by simp⟩,by simp,by simp,fun b h => h⟩
      refine Gives.step fun ⟨th1,slots⟩ run => ?_
      obtain ⟨it0,_,inner⟩ := inner_done (by omega) fresh backed [] start _ run
      obtain ⟨_,served1,backing,others1,row,count,atoms1⟩ := inner
      dsimp only at *
      rw [List.length_map] at count
      have more : all (ps ++ [(offset,a,sites)]) = all ps ++ sites.val.map (key a) := all_more
      have backed1 := backed.over others1 fresh
      have others2 : Others before.sites th1.sites (all ps ++ sites.val.map (key a)) := fun k no =>
        (others1 k fun x mem => no x (List.mem_append_right _ mem)).trans (others k fun x mem => no x (List.mem_append_left _ mem))
      have atoms2 : (∀ y ∈ all ps ++ sites.val.map (key a), y.1.1 ∈ th1.atoms.keys) ∧ ∀ b ∈ before.atoms.keys, b ∈ th1.atoms.keys :=
        ⟨fun y mem => (List.mem_append.mp mem).elim (fun mem => atoms1.2 _ (atoms.1 y mem)) (atoms1.1 y),fun b h => atoms1.2 b (atoms.2 b h)⟩
      have split1 : parts = (ps ++ [(offset,a,sites)]) ++ alloc.vec.Vec.val it' := by rw [split]; simp
      have topped : ∀ p ∈ alloc.vec.Vec.val it', ∀ y ∈ all ps, ∀ s', look th1.sites y.1 = some s' → s'.writes = true →
          s'.offset.val + 12 ≤ endOf objects p + shift.val := fun p mem y my s' ay wy =>
        top p (left ▸ List.mem_cons_of_mem _ mem) y my s' ((others1.same fresh my).symm.trans ay) wy
      simp only [HashMap.is_empty,bind_ok]
      cases none_ : slots.entries.isEmpty with
      | true =>
        -- Every branch reuses a thunk.
        have zero : slots.entries.length = 0 := by simpa using none_
        simp only [uncurry,none_,ite_true]
        have no : ∀ x ∈ sites.val.map (key a), ∀ s', look th1.sites x.1 = some s' → s'.writes = true → False := by
          intro x mem s' at_ writes
          obtain ⟨i,lt,_⟩ := row.spot x mem s' at_ writes
          omega
        refine Gives.ret ⟨ps ++ [(offset,a,sites)],split1,more ▸ served1,more ▸ backed1,more ▸ others2,more ▸ laid.skip others1 fresh no,?_,?_,more ▸ atoms2⟩
        · intro p mem y my s' ay wy
          rw [more] at my
          rcases List.mem_append.mp my with my | my
          · exact topped p mem y my s' ay wy
          · exact (no y my s' ay wy).elim
        · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega
      | false =>
        simp only [uncurry,none_,Bool.false_eq_true,ite_false]
        obtain ⟨u,sub,sub',vu⟩ := Straight.minus64 base f (by omega)
        simp only [sub,sub',bind_ok]
        refine Gives.step fun n len => ?_
        have len := len_is n len
        have twelve : THUNK_SIZE.val = 12 := by unfold THUNK_SIZE; rfl
        have wide := ParseRun.widened64 n
        obtain ⟨w,mul,mul',vw⟩ := Straight.times64 (UScalar.cast .U64 n) THUNK_SIZE (by rw [most,wide,twelve]; omega)
        obtain ⟨used,add2,add2',vused⟩ := Straight.plus64 u w (by rw [most,vw,wide,twelve]; omega)
        rw [wide,twelve] at vw
        simp only [mul,mul',add2,add2',bind_ok]
        refine Gives.step fun grown align => ?_
        have align := align_is _ align
        cases grown with
        | Err err =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          exact Gives.step fun r3 same => Gives.ret (by obtain ⟨_,rfl⟩ := fails _ same; trivial)
        | Ok inserted =>
          obtain ⟨lo,hi⟩ := align _ rfl
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
          -- The new thunks serve later atoms, unless each has its own.
          refine Gives.step fun ⟨th2,latest2⟩ kept => ?_
          have same_ : th2.sites = th1.sites ∧ th2.atoms = th1.atoms ∧ Backed out (all ps ++ sites.val.map (key a)) th1.sites latest2 := by
            cases incremental with
            | true =>
              obtain ⟨⟨_,hm⟩,_,kept⟩ := bound kept
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same kept)
              exact ⟨rfl,rfl,backed1⟩
            | false =>
              obtain ⟨hm,more,kept⟩ := bound kept
              obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ParseRun.same kept)
              exact ⟨rfl,rfl,fun g o h => (extend_is _ more (g,o) h).elim (backed1 g o) (backing g o)⟩
          obtain ⟨sites2,atoms3,backed2⟩ := same_
          simp only [uncurry]
          refine Gives.step fun total sum3 => ?_
          cases total with
          | Err err =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
            exact Gives.step fun r3 same => Gives.ret (by obtain ⟨_,rfl⟩ := fails _ same; trivial)
          | Ok shift2 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
            have vs : shift2.val = shift.val + inserted.val := by
              simp only [core.option.Option.Insts.AnyhowContextTNever.context] at sum3
              have spec := U64.checked_add_bv_spec shift inserted
              cases found : U64.checked_add shift inserted with
              | none => rw [found] at sum3; simp at sum3
              | some z =>
                rw [found] at sum3 spec
                have : z = shift2 := by simpa using sum3
                exact this ▸ spec.2.1
            refine Gives.step fun islands1 push => Gives.ret ?_
            have push := PartialLoop.pushed _ push
            have laid1 := laid.more others1 fresh row rfl (ve.trans end_.symm) (by omega) (by omega) (fun x mem s' at_ writes => by
              have := top _ (left ▸ List.mem_cons_self) x mem s' at_ writes
              rw [end_] at this; omega) (show shift.val ≤ shift2.val by omega)
              (fun q mem => order.2.2 q mem _ List.mem_cons_self)
            refine ⟨ps ++ [(offset,a,sites)],split1,by rw [sites2,more]; exact served1,by rw [sites2,more]; exact backed2,
              by rw [sites2,more]; exact others2,by rw [sites2,more,push]; exact laid1,?_,?_,by rw [atoms3,more]; exact atoms2⟩
            · dsimp only
              rw [sites2,more]
              intro p mem y my s' ay wy
              have := later p mem
              rw [end_] at this
              rcases List.mem_append.mp my with my | my
              · have := topped p mem y my s' ay wy; omega
              · obtain ⟨i,lt,is⟩ := row.spot y my s' ay wy; omega
            · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]; omega

/-- The thunks of a section: each branch in `parts` has one that a branch to the same target writes, all lie in the islands, and none overlaps another. -/
theorem islands_are {incremental : Bool} (fits : Fits objects alignment parts) (vec : alloc.vec.Vec Part) (is : vec.val = parts) :
    Gives (place_islands before vec objects (out,alignment) incremental) fun r => ∀ islands shift, r.1 = .Ok (islands,shift) →
      Served out (all parts) r.2.sites ∧ Others before.sites r.2.sites (all parts) ∧
        Laid objects parts islands.val shift.val (all parts) r.2.sites ∧
          (∀ y ∈ all parts, y.1.1 ∈ r.2.atoms.keys) ∧ ∀ b ∈ before.atoms.keys, b ∈ r.2.atoms.keys := by
  unfold place_islands
  refine Gives.step fun latest empty => Gives.step fun it into => ?_
  obtain rfl : (⟨[]⟩ : HashMap Target Std.U64) = latest := ParseRun.same empty
  obtain rfl : vec = it := ParseRun.same into
  unfold place_islands_loop0
  refine Gives.loops (fun x => ∃ ps, Outer out before objects alignment parts x ps) ?_ ⟨[],?_⟩
  · rintro ⟨it,th,latest,islands,shift⟩ ⟨ps,outer⟩
    refine (outer_step fits outer).imp fun r h => ?_
    match r with
    | .cont y => exact h
    | .done (.Ok (islands,shift),th) =>
      intro islands' shift' same
      cases same
      exact ⟨h.served,h.others,h.laid,h.atoms⟩
    | .done (.Err _,_) => intro _ _ same; cases same
  · exact ⟨is.symm,fun x mem => by simp [all] at mem,fun g o h => by simp at h,fun _ _ => rfl,
      ⟨fun x mem => by simp [all] at mem,fun x mem => by simp [all] at mem,fun j e sh h => by simp at h,by simp [prior],fun e mem => by simp at mem,List.Pairwise.nil⟩,
      fun p _ y mem => by simp [all] at mem,by simp,fun y mem => by simp [all] at mem,fun b h => h⟩

#print axioms insert_is
#print axioms assign_is
#print axioms inner_done
#print axioms outer_step
#print axioms islands_are

end MachoThunkPlaces
