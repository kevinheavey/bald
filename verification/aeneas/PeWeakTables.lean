import PeWeak
import PartialLoop

/-! What the tables of weak names have after each change. -/
open Aeneas Aeneas.Std Result bald_pe_weak
open PartialLoop (bound)
namespace PeWeakRust
variable {σ : Type} [Foreign σ] [Calls σ] {V : Type}

abbrev Bytes := Slice Std.U8
abbrev Table (V : Type) := std.collections.hash.map.HashMap Bytes V

noncomputable instance : DecidableEq Bytes := Classical.typeDecidableEq _

/-- What a table has for a name. -/
noncomputable def find (m : Table V) (n : Bytes) : Option V := (m.entries.find? fun e => decide (n = e.1)).map Prod.snd

omit [Foreign σ] [Calls σ] in
theorem compares (a b : Bytes) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = ok (decide (a = b)) := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = _
  rw [core.slice.cmp.PartialEqSlice.eq_u8]
  congr 1
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h => (Slice.eq_iff _ _).mpr (List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) h),fun h => h ▸ rfl⟩

theorem search_ok (n : Bytes) : ∀ es : List (Bytes × V),
    std.collections.hash.map.search (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) n es =
      ok ((es.find? fun e => decide (n = e.1)).map Prod.snd) := fun es => by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold std.collections.hash.map.search
    show (do let k ← ok e.1; let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n k; if b then ok (some e.2) else _) = _
    rw [bind_tc_ok,compares,bind_tc_ok]
    by_cases h : n = e.1
    · simp [h]
    · simp [h,ih]

theorem get_ok {m : Table V} {n : Bytes} {o} (h : std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok o) :
    o = find m n := (ok_injective ((search_ok n m.entries).symm.trans h)).symm

theorem without {n : Bytes} {f : Bytes × V → List (Bytes × V) → Result (List (Bytes × V))} (one : ∀ e es, f e es = ok (if n = e.1 then es else e::es)) :
    ∀ es : List (Bytes × V), es.foldrM f [] = ok (es.filter fun e => decide (n ≠ e.1)) := fun es => by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldrM_cons,ih]
    show (ok _ >>= f e) = _
    rw [bind_tc_ok,one]
    by_cases h : n = e.1 <;> simp [h]

theorem find_without (n k : Bytes) (es : List (Bytes × V)) :
    find ⟨es.filter fun e => decide (n ≠ e.1)⟩ k = if k = n then none else find ⟨es⟩ k := by
  unfold find
  dsimp only
  by_cases h : k = n
  · subst h
    rw [ite_eq_left rfl,List.find?_eq_none.mpr fun e mem => by simpa using (List.mem_filter.mp mem).2]
    rfl
  · rw [ite_eq_right h]
    congr 1
    induction es with
    | nil => rfl
    | cons e es ih =>
      by_cases a : n = e.1
      · have b : k ≠ e.1 := fun b => h (b.trans a.symm)
        simpa [List.filter_cons,List.find?_cons,a,b] using ih
      · by_cases b : k = e.1
        · simp [a,b]
        · simpa [List.filter_cons,List.find?_cons,a,b] using ih

/-- No name is there twice. -/
def Once (m : Table V) : Prop := (m.entries.map (·.1)).Nodup

theorem insert_once {S H : Type} {eq : core.cmp.Eq Bytes} {hash : core.hash.Hash Bytes} {hasher : core.hash.BuildHasher S H} {m m' : Table V} {n : Bytes} {v : V} {old}
    (lawful : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (h : std.collections.hash.map.HashMap.insert (S := S) eq hash hasher m n v = ok (old,m')) (one : Once m) : Once m' := by
  unfold std.collections.hash.map.HashMap.insert at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨es,filtered,h⟩ := bound h
  rw [without (n := n) (fun e es => by rw [lawful]; by_cases x : n = e.1 <;> simp [x])] at filtered
  cases ok_injective filtered
  cases ok_injective h
  refine List.nodup_cons.mpr ⟨fun mem => ?_,one.sublist (List.filter_sublist.map _)⟩
  obtain ⟨e,me,is⟩ := List.mem_map.mp mem
  have := (List.mem_filter.mp me).2
  simp [is] at this

theorem once_find {m : Table V} (one : Once m) {n : Bytes} {v : V} : (n,v) ∈ m.entries ↔ find m n = some v := by
  unfold find Once at *
  generalize m.entries = es at *
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at one
    by_cases x : n = e.1
    · subst x
      have no : (e.1,v) ∉ es := fun mem => one.1 (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simp only [List.mem_cons,no,or_false,List.find?_cons,decide_true,Option.map_some,Option.some.injEq]
      exact ⟨fun w => by rw [← w],fun w => by rw [← w]⟩
    · have ne : (n,v) ≠ e := fun w => x (by rw [← w])
      simp only [List.mem_cons,ne,false_or,List.find?_cons,x,decide_false]
      exact ih one.2

theorem insert_ok {S H : Type} {eq : core.cmp.Eq Bytes} {hash : core.hash.Hash Bytes} {hasher : core.hash.BuildHasher S H} {m m' : Table V} {n : Bytes} {v : V} {old}
    (lawful : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (h : std.collections.hash.map.HashMap.insert (S := S) eq hash hasher m n v = ok (old,m')) (k : Bytes) : find m' k = if k = n then some v else find m k := by
  unfold std.collections.hash.map.HashMap.insert at h
  obtain ⟨_,_,h⟩ := bound h
  obtain ⟨es,filtered,h⟩ := bound h
  rw [without (n := n) (fun e es => by rw [lawful]; by_cases x : n = e.1 <;> simp [x])] at filtered
  cases ok_injective filtered
  cases ok_injective h
  have rest := find_without n k m.entries
  unfold find at rest ⊢
  by_cases x : k = n
  · simp [x]
  · rw [ite_eq_right x] at rest ⊢
    simpa [List.find?_cons,x] using rest

theorem remove_ok {S H : Type} {eq' : core.cmp.Eq Bytes} {hash hash' : core.hash.Hash Bytes} {hasher : core.hash.BuildHasher S H} {m m' : Table V} {n : Bytes} {old}
    (h : std.collections.hash.map.HashMap.remove (S := S) eq' hash' hasher (Shared0T.Insts.CoreBorrowBorrow Bytes) hash (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok (old,m')) :
    old = find m n ∧ ∀ k, find m' k = if k = n then none else find m k := by
  unfold std.collections.hash.map.HashMap.remove at h
  obtain ⟨o,searched,h⟩ := bound h
  obtain ⟨es,filtered,h⟩ := bound h
  rw [without (n := n) (fun e es => by
    show (do let k ← ok e.1; let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n k; ok (if b then es else e::es)) = _
    rw [bind_tc_ok,compares,bind_tc_ok]; by_cases x : n = e.1 <;> simp [x])] at filtered
  cases ok_injective filtered
  cases ok_injective h
  exact ⟨(ok_injective ((search_ok n m.entries).symm.trans searched)).symm,fun k => find_without n k m.entries⟩

/-- **`first_default`** -/
theorem first_ok {m m' : Table Bytes} {a : Alias} {b} (h : first_default m a = ok (b,m')) :
    b = (find m a.name).isNone ∧ (∀ k, find m' k = if k = a.name then some ((find m a.name).getD a.fallback) else find m k) ∧ (Once m → Once m') := by
  unfold first_default at h
  obtain ⟨len,before,h⟩ := bound h
  obtain ⟨⟨e,back⟩,entry,h⟩ := bound h
  obtain ⟨⟨s,put⟩,first,h⟩ := bound h
  obtain ⟨len',after,h⟩ := bound h
  have pair := ok_injective h
  have flag : b = decide (len < len') := by have := congrArg Prod.fst pair; simpa using this.symm
  have table : m' = back (put s) := (congrArg Prod.snd pair).symm
  have lawful : ∀ x, (Shared0A.Insts.CoreCmpEq (Slice.Insts.CoreCmpEq core.cmp.EqU8)).partialEqInst.eq a.name x = ok (decide (a.name = x)) := fun x => compares _ _
  have grew : b = decide (m.entries.length < m'.entries.length) := by
    rw [← table] at after
    unfold std.collections.hash.map.HashMap.len at before after
    split at before
    · split at after
      · cases ok_injective before; cases ok_injective after; rw [flag]; simp [UScalar.lt_equiv]
      · simp at after
    · simp at before
  unfold std.collections.hash.map.HashMap.entry at entry
  rw [std.collections.hash.map.place.spec _ _ _ lawful,bind_tc_ok] at entry
  have entry := ok_injective entry
  obtain ⟨e',put',is,first',all⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec _ m a.name a.fallback lawful
  unfold std.collections.hash.map.HashMap.entry at is
  rw [std.collections.hash.map.place.spec _ _ _ lawful,bind_tc_ok] at is
  have is := ok_injective is
  have e_ : e = e' := (congrArg Prod.fst entry).symm.trans (congrArg Prod.fst is)
  have back_ : back = fun e => ⟨e.entries⟩ := (congrArg Prod.snd entry).symm
  subst e_ back_
  rw [first'] at first
  have first := ok_injective first
  have s_ : s = _ := (congrArg Prod.fst first).symm
  have put_ : put = put' := (congrArg Prod.snd first).symm
  subst put_
  suffices main : b = (find m a.name).isNone ∧ (Once m → Once m') from ⟨main.1,fun k => by rw [table,s_]; exact all _ k,main.2⟩
  rw [grew,table]
  have which := (congrArg Prod.fst is).symm
  dsimp only at which
  unfold find
  cases found : m.entries.findIdx? (fun e => decide (a.name = e.1)) with
  | none =>
    have none_ : m.entries.find? (fun e => decide (a.name = e.1)) = none := by simpa using found
    rw [found] at which
    subst which
    unfold std.collections.hash.map.Entry.or_insert at first'
    have p := congrArg Prod.snd (ok_injective first')
    dsimp only at p
    rw [← p]
    refine ⟨by simp [none_,std.collections.hash.map.Entry.entries],fun one => ?_⟩
    have no : a.name ∉ m.entries.map (·.1) := fun mem => by
      obtain ⟨e,me,is⟩ := List.mem_map.mp mem
      have := List.find?_eq_none.mp none_ e me
      simp [is] at this
    simp only [Once,std.collections.hash.map.Entry.entries] at one ⊢
    exact List.nodup_cons.mpr ⟨no,one⟩
  | some n =>
    obtain ⟨lt,here,_⟩ := List.findIdx?_eq_some_iff_getElem.1 found
    have there : (m.entries.find? (fun e => decide (a.name = e.1))).isSome = true := by
      rw [List.find?_isSome]; exact ⟨_,List.getElem_mem lt,here⟩
    rw [found] at which
    subst which
    unfold std.collections.hash.map.Entry.or_insert at first'
    simp only [List.getElem?_eq_getElem lt] at first'
    have p := congrArg Prod.snd (ok_injective first')
    dsimp only at p
    rw [← p]
    obtain ⟨x,is_⟩ := Option.isSome_iff_exists.mp there
    refine ⟨by simp [is_,std.collections.hash.map.Entry.entries],fun one => ?_⟩
    simp only [Once,std.collections.hash.map.Entry.entries] at one ⊢
    rw [List.map_set]
    have same_ : (m.entries.map (·.1)).set n m.entries[n].1 = m.entries.map (·.1) := by
      rw [show m.entries[n].1 = (m.entries.map (·.1))[n]'(by simpa using lt) by simp]
      exact List.set_getElem_self _
    simpa [same_] using one
#print axioms first_ok

/-- The aliases of one name. -/
noncomputable def named (n : Bytes) (l : List Alias) : List Alias := l.filter fun a => decide (a.name = n)

omit [Foreign σ] [Calls σ] in
theorem named_set {n : Bytes} {a d : Alias} (an : a.name = n) (dn : d.name = n) : ∀ {l : List Alias} {i : Nat}, l[i]? = some d →
    (named n l = [d] → named n (l.set i a) = [a]) ∧ ∀ k, k ≠ n → named k (l.set i a) = named k l
  | [], _, h => by simp at h
  | x::l, 0, h => by
    obtain rfl : x = d := by simpa using h
    refine ⟨fun one => ?_,fun k ne => ?_⟩
    · simp only [named,List.set_cons_zero,List.filter_cons,an,dn,decide_true,ite_true,List.cons.injEq,true_and] at one ⊢
      exact one
    · have b : ¬n = k := fun e => ne e.symm
      simp [named,an,dn,b]
  | x::l, i+1, h => by
    have ih := named_set an dn (l := l) (i := i) (by simpa using h)
    refine ⟨fun one => ?_,fun k ne => ?_⟩
    · have mem : d ∈ named n l := List.mem_filter.mpr ⟨List.mem_of_getElem? (by simpa using h),by simp [dn]⟩
      simp only [named,List.filter_cons,List.set_cons_succ] at one ⊢
      by_cases e : x.name = n
      · simp only [e,decide_true,ite_true,List.cons.injEq] at one
        unfold named at mem
        rw [one.2] at mem; cases mem
      · simp only [e,decide_false,Bool.false_eq_true,ite_false] at one ⊢
        exact ih.1 one
    · have := ih.2 k ne
      unfold named at this ⊢
      simp only [List.set_cons_succ,List.filter_cons,this]

omit [Foreign σ] [Calls σ] in
theorem named_snoc {n : Bytes} {a : Alias} {l : List Alias} : named n (l ++ [a]) = named n l ++ if a.name = n then [a] else [] := by
  unfold named
  rw [List.filter_append]
  by_cases e : a.name = n <;> simp [e]

omit [Foreign σ] [Calls σ] in
theorem named_at {n : Bytes} {d : Alias} {l : List Alias} {i : Nat} (h : l[i]? = some d) (dn : d.name = n) : d ∈ named n l :=
  List.mem_filter.mpr ⟨List.mem_of_getElem? h,by simp [dn]⟩

end PeWeakRust
