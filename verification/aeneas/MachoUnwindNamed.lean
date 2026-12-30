import MachoUnwindEdges
import Aeneas.Std.BTreeMapSpec
import Aeneas.Std.IteratorPartition

/-! The parts of `index_eh_frame`: the lists of relocations by function, the map of CIEs, and the function that a record is about. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_unwind_graph
open PartialLoop (bound)
open MachoUnwindEdges (Info Object atom_exact Leads)
namespace MachoUnwindNamed
-- Only one of the two modes has an assertion.
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

theorem ok_injective {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-! ## Lists of relocations -/

/-- Relocation `r` is in one of the spans from link `at_` on. Links are counted from one. -/
inductive Linked (links : List NamedLink) (rels : List Info) : Std.Usize → Info → Prop
  | here {at_ : Std.Usize} {l : NamedLink} {r k} (some_ : at_.val ≠ 0) (is : links[at_.val-1]? = some l) (low : l.span.start.val ≤ k) (high : k < l.span.«end».val)
      (there : rels[k]? = some r) : Linked links rels at_ r
  | later {at_ : Std.Usize} {l : NamedLink} {r} (some_ : at_.val ≠ 0) (is : links[at_.val-1]? = some l) (more : Linked links rels l.next r) : Linked links rels at_ r

theorem prefix_at {α : Type} {l m : List α} {k : Nat} {x : α} (h : l[k]? = some x) : (l ++ m)[k]? = some x := by
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]; exact h

theorem Linked.grow {links : List NamedLink} {rels : List Info} {a r} (h : Linked links rels a r) (m : List NamedLink) (n : List Info) : Linked (links ++ m) (rels ++ n) a r := by
  induction h with
  | here some_ is low high there => exact .here some_ (prefix_at is) low high (prefix_at there)
  | later some_ is _ ih => exact .later some_ (prefix_at is) ih

/-- Atom `n` goes by relocation `r` of its frames. -/
def Names (row : NamedRow) (n : Nat) (r : Info) : Prop := ∃ h, row.heads.val[n]? = some h ∧ Linked row.links.val row.relocations.val h r

/-- What a row has stays, with the same numbers. -/
structure Grows (a b : NamedRow) : Prop where
  heads : b.heads.val.length = a.heads.val.length
  names : ∀ n r, Names a n r → Names b n r
  relocations : ∃ m, b.relocations.val = a.relocations.val ++ m

theorem Grows.refl {a : NamedRow} : Grows a a := ⟨rfl, fun _ _ h => h, [], by simp⟩
theorem Grows.trans {a b c : NamedRow} (h : Grows a b) (g : Grows b c) : Grows a c := by
  obtain ⟨m, hm⟩ := h.relocations
  obtain ⟨m', hm'⟩ := g.relocations
  exact ⟨g.heads.trans h.heads, fun n r x => g.names n r (h.names n r x), m ++ m', by rw [hm', hm, List.append_assoc]⟩

/-- More relocations at the end. -/
theorem Grows.more {a : NamedRow} {v : alloc.vec.Vec Info} {m} (h : v.val = a.relocations.val ++ m) : Grows a { a with relocations := v } where
  heads := rfl
  names n r x := by
    obtain ⟨h', at_, x⟩ := x
    refine ⟨h', at_, ?_⟩
    show Linked a.links.val v.val h' r
    rw [h]; simpa using x.grow [] m
  relocations := ⟨m, h⟩

/-- **A new link in front of the list of atom `f`.** -/
theorem linked {a : NamedRow} {f : Nat} {h i : Std.Usize} {span : core.ops.range.Range Std.Usize} {links : alloc.vec.Vec NamedLink} {heads : alloc.vec.Vec Std.Usize}
    (hh : a.heads.val[f]? = some h) (hl : links.val = a.links.val ++ [⟨span, h⟩]) (hi : i.val = links.val.length) (hs : heads.val = a.heads.val.set f i) :
    Grows a ⟨heads, links, a.relocations⟩ ∧ ∀ (k : Nat) r, span.start.val ≤ k → k < span.«end».val → a.relocations.val[k]? = some r → Names ⟨heads, links, a.relocations⟩ f r := by
  have lt := (List.getElem?_eq_some_iff.mp hh).1
  have front : heads.val[f]? = some i := by rw [hs]; exact List.getElem?_set_self lt
  have link : links.val[i.val-1]? = some ⟨span, h⟩ := by rw [hi, hl]; simp
  have some_ : i.val ≠ 0 := by rw [hi, hl]; simp
  refine ⟨⟨by show heads.val.length = _; rw [hs, List.length_set], ?_, [], by simp⟩, fun k r low high there => ⟨i, front, .here some_ link low high there⟩⟩
  rintro n r ⟨h', at_, x⟩
  have x : Linked links.val a.relocations.val h' r := by rw [hl]; simpa using x.grow [⟨span, h⟩] []
  by_cases e : n = f
  · subst e
    cases hh.symm.trans at_
    exact ⟨i, front, .later some_ link x⟩
  · refine ⟨h', ?_, x⟩
    show heads.val[n]? = _
    rw [hs, List.getElem?_set_ne (fun h => e h.symm)]; exact at_

/-! ## Relocations -/

/-- What a relocation does. -/
def kind (r : Info) : Std.U8 := UScalar.cast .U8 (⟨r.r_info.bv >>> 28 &&& 15#32⟩ : Std.U32)

theorem kind_is (r : Info) : bald_macho_types.RelocationInfo.r_type r = ok (kind r) := by
  straight [bald_macho_types.RelocationInfo.r_type]

omit [Calls σ] in
theorem solid {x : Object (σ := σ)} (wide : x.cputype.val ≠ 12) (r : Info) : is_scattered x r = ok false := by
  have arm : ¬x.cputype = bald_macho_types.CPU_TYPE_ARM := fun h => wide (by rw [h]; unfold bald_macho_types.CPU_TYPE_ARM; rfl)
  unfold is_scattered
  simp only [arm, ite_false]

/-! ## The function of a record -/

omit [Calls σ] in
/-- Looking up the atom of a relocation always returns. -/
theorem atom_runs {x : Object (σ := σ)} (wide : x.cputype.val ≠ 12) (scattered) (r : Info) : ∃ o, atom x scattered r = ok o := by
  have get {α : Type} (v : Slice α) (i : Std.Usize) : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice α) v i = ok v[i]? := rfl
  have sym : ∃ b, bald_macho_types.RelocationInfo.is_extern r = ok b := by
    have : bald_macho_types.RelocationInfo.is_extern r = ok ((r.r_info.bv >>> 27 &&& 1#32) != 0#32) := by
      straight [bald_macho_types.RelocationInfo.is_extern]
    exact ⟨_, this⟩
  obtain ⟨b, hb⟩ := sym
  unfold atom
  simp only [solid wide, bind_ok, bind_tc_ok, Bool.false_eq_true, ite_false, hb, bald_macho_types.RelocationInfo.symbolnum, lift, bald_macho_ids.SymbolId.from_raw,
    bald_macho_ids.SymbolId.from_u32, bald_macho_ids.SymbolId.index, get]
  cases b with
  | true =>
    simp only [ite_true]
    cases (alloc.vec.Vec.deref x.symbols)[(UScalar.cast .Usize (r.r_info &&& 16777215#u32) : Std.Usize)]? with
    | none => exact ⟨none, by simp [core.option.Try.branch, core.option.FromResidual.from_residual]⟩
    | some y =>
      simp only [core.option.Try.branch, bind_ok, bind_tc_ok, MachoUnwindEdges.inside_is]
      split
      · cases (alloc.vec.Vec.deref x.sym_sect)[(UScalar.cast .Usize (r.r_info &&& 16777215#u32) : Std.Usize)]? <;> exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    unfold bald_macho_ids.InputSectionId.from_macho_ordinal
    simp only [lift, bind_ok, bind_tc_ok]
    cases U32.checked_sub (r.r_info &&& 16777215#u32) 1#u32 with
    | none => exact ⟨_, rfl⟩
    | some i => exact ⟨some i, by simp [bald_macho_ids.InputSectionId.from_u32]⟩

abbrev Reference := Std.I32 × bald_macho_ids.InputSectionId

/-- By address, then by atom. -/
def before (a b : Reference) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ UScalar.val a.2 < UScalar.val b.2)

theorem order : core.slice.Slice.SortOrder (Pair.Insts.CoreCmpOrd core.cmp.OrdI32 bald_macho_ids.InputSectionId.Insts.CoreCmpOrd) before := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩ ⟨x, y⟩
    have part (x y : Std.I32) : core.cmp.impls.PartialOrdI32.partial_cmp x y = some (compare x.val y.val) := rfl
    have part' (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
    show core.cmp.PartialOrd.lt_body (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdI32.partialOrdInst
      bald_macho_ids.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId) (a, b) (x, y) = _
    simp only [core.cmp.PartialOrd.lt_body, core.tuple.PartialOrdPair.partial_cmp, before, liftFun2, lift, part, bind_ok, bind_tc_ok,
      bald_macho_ids.InputSectionId.Insts.CoreCmpPartialOrdInputSectionId.partial_cmp, bald_macho_ids.InputSectionId.Insts.CoreCmpOrd.cmp, part']
    rcases Int.lt_trichotomy a.val x.val with h | h | h
    · simp [Int.compare_eq_lt.mpr h, h]
    · rcases Nat.lt_trichotomy (UScalar.val b) (UScalar.val y) with k | k | k
      · simp [Int.compare_eq_eq.mpr h, Nat.compare_eq_lt.mpr k, h, k]
      · simp [Int.compare_eq_eq.mpr h, Nat.compare_eq_eq.mpr k, h, k]
      · simp [Int.compare_eq_eq.mpr h, Nat.compare_eq_gt.mpr k, h, show ¬ UScalar.val b < UScalar.val y by omega]
    · simp [Int.compare_eq_gt.mpr h, show ¬ a.val < x.val by omega, show ¬ a.val = x.val by omega]
  · intro a b h; simp only [before, decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [before, decide_eq_false_iff_not] at *; omega

omit [Calls σ] in
/-- **The function of a record** is what its first relocation leads to. -/
theorem first_exact {x : Object (σ := σ)} (wide : x.cputype.val ≠ 12) {scattered} {relocs : Slice Info} {sub : Std.U8} {refs refs' : alloc.vec.Vec Reference}
    (run : frame_references x scattered relocs sub refs = ok refs') {r0 : Info} {n : Nat} (mem : r0 ∈ relocs.val) (plain : kind r0 ≠ sub) (lead : Leads x r0 n)
    (least : ∀ r ∈ relocs.val, kind r ≠ sub → r0.r_address.val ≤ r.r_address.val ∧ (r.r_address.val = r0.r_address.val → r = r0)) :
    ∃ t rest, refs'.val = (r0.r_address, t) :: rest ∧ UScalar.val t = n := by
  choose value values using atom_runs wide scattered
  unfold frame_references at run
  obtain ⟨refs1, h1, run⟩ := bound run
  have empty : refs1.val = [] := by cases ok_injective h1; rfl
  obtain ⟨it, h2, run⟩ := bound run
  cases ok_injective h2
  obtain ⟨f, h3, run⟩ := bound run
  cases ok_injective h3
  obtain ⟨fm, h4, run⟩ := bound run
  cases ok_injective h4
  have yields := ((core.iter.traits.iterator.Iterator.Yields.ofSlice relocs 0).filter
    frame_references.closure.Insts.CoreOpsFunctionFnMutTupleShared7Shared5RelocationInfoBool sub (fun r => kind r != sub) (fun r _ => by
      show (do let i ← bald_macho_types.RelocationInfo.r_type r; ok (i != sub, sub)) = _
      rw [kind_is]
      simp only [bind_ok, bind_tc_ok])).filterMap
    frame_references.closure_1.Insts.CoreOpsFunctionFnMutTupleShared5RelocationInfoOptionPairI32InputSectionId (x, scattered)
    (fun r => (value r).map fun s => (r.r_address, s)) (fun r _ => by
      show (do let o ← atom x scattered r
               let o1 ← core.option.Option.map frame_references.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleInputSectionIdPairI32InputSectionId o r
               ok (o1, (x, scattered))) = _
      rw [values]
      cases value r <;> simp only [bind_ok, bind_tc_ok, Option.map_none, Option.map_some, core.option.Option.map, frame_references.closure_1.closure.Insts.CoreOpsFunctionFnOnceTupleInputSectionIdPairI32InputSectionId.call_once] <;> rfl)
  obtain ⟨refs2, h5, run⟩ := bound run
  rw [List.drop_zero] at yields
  let found := (relocs.val.filter fun r => kind r != sub).filterMap fun r => (value r).map fun s => (r.r_address, s)
  have room : (refs1.val ++ found).length ≤ Std.Usize.max := by
    rw [empty, List.nil_append]
    exact ((List.length_filterMap_le _ _).trans (List.length_filter_le _ _)).trans relocs.property
  have h5 := ok_injective ((alloc.vec.Vec.extend_eq (core.iter.traits.collect.IntoIterator.Blanket _) refs1 _ rfl yields room).symm.trans h5)
  have all : refs2.val = found := by rw [← h5]; simp [empty, found]
  simp only [lift, bind_ok, bind_tc_ok, alloc.vec.Vec.deref_mut] at run
  obtain ⟨s1, h6, run⟩ := bound run
  cases ok_injective run
  obtain ⟨s2, h7, perm, sorted⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ refs2.slice before order)
  cases ok_injective (h6.symm.trans h7)
  obtain ⟨t, ht, is⟩ := atom_exact wide lead (values r0)
  have mine : (r0.r_address, t) ∈ s1.val := by
    refine perm.mem_iff.mpr ?_
    show _ ∈ refs2.val
    rw [all]
    exact List.mem_filterMap.mpr ⟨r0, List.mem_filter.mpr ⟨mem, by simpa using plain⟩, by rw [ht]; rfl⟩
  show ∃ t rest, s1.val = _ ∧ _
  cases e : s1.val with
  | nil => rw [e] at mine; cases mine
  | cons a rest =>
    rw [e] at mine sorted
    -- The first one is no other.
    obtain ⟨r1, h1, h2⟩ := List.mem_filterMap.mp (show a ∈ found from all ▸ (perm.mem_iff.mp (by rw [e]; exact List.mem_cons_self)))
    obtain ⟨m1, p1⟩ := List.mem_filter.mp h1
    obtain ⟨s, hs, rfl⟩ := Option.map_eq_some_iff.mp h2
    obtain ⟨low, same⟩ := least r1 m1 (by simpa using p1)
    rcases List.mem_cons.mp mine with same_ | later
    · exact ⟨t, rest, by rw [same_], is⟩
    · have no := (List.pairwise_cons.mp sorted).1 _ later
      simp only [before, decide_eq_false_iff_not, not_or, not_and] at no
      obtain rfl := same (by omega)
      cases ht.symm.trans hs
      exact ⟨t, rest, rfl, is⟩

/-! ## The map of CIEs -/

open alloc.collections.btree.map
abbrev Cies (V : Type) := BTreeMap Std.Usize V alloc.alloc.Global
abbrev Keys {V : Type} (m : Cies V) : Prop := Ordered UScalar.val m.entries

theorem compares : Compares core.cmp.OrdUsize UScalar.val := fun _ _ => rfl

/-- An entry is found by its key. -/
theorem get_entry {V : Type} {m : Cies V} (sorted : Keys m) {k : Std.Usize} {v : V} (mem : (k, v) ∈ m.entries) :
    BTreeMap.get core.alloc.AllocatorCloneGlobal (core.borrow.Borrow.Blanket Std.Usize) core.cmp.OrdUsize core.cmp.OrdUsize m k = ok (some v) := by
  obtain ⟨l, h, r, run, cut⟩ := split.spec compares k sorted
  unfold BTreeMap.get BTreeMap.get_key_value
  rw [run]
  simp only [bind_ok, bind_tc_ok, uncurry]
  rw [cut.join] at mem
  simp only [List.mem_append, Option.mem_toList] at mem
  rcases mem with (mem | mem) | mem
  · exact absurd (cut.before _ mem) (Nat.lt_irrefl _)
  · rw [Option.mem_def.mp mem]; rfl
  · exact absurd (cut.after _ mem) (Nat.lt_irrefl _)

/-- What a larger key adds. -/
theorem insert_entry {V : Type} {m m' : Cies V} (sorted : Keys m) {k : Std.Usize} {v : V} (low : ∀ e ∈ m.entries, e.1.val < k.val) {o}
    (run : BTreeMap.insert core.alloc.AllocatorCloneGlobal core.cmp.OrdUsize m k v = ok (o, m')) : m'.entries = m.entries ++ [(k, v)] ∧ Keys m' := by
  obtain ⟨l, h, r, split_, cut⟩ := split.spec compares k sorted
  unfold BTreeMap.insert at run
  rw [split_] at run
  simp only [bind_ok, bind_tc_ok, uncurry] at run
  have none_ : h = none := by
    cases h with
    | none => rfl
    | some e =>
      have := low e (by rw [cut.join]; simp)
      have := cut.equal e rfl
      omega
  subst none_
  have nil : r = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun e mem => ?_
    have := low e (by rw [cut.join]; simp [mem])
    have := cut.after e mem
    omega
  subst nil
  have join : m.entries = l := by simpa using cut.join
  split at run
  · have e := ok_injective run
    simp only [Option.map_none, Option.getD_none] at e
    have e := (Prod.mk.inj e).2
    subst e
    refine ⟨by rw [join], ?_⟩
    show Ordered _ (l ++ [(k, v)])
    unfold Ordered
    rw [List.pairwise_append]
    refine ⟨by rw [← join]; exact sorted, by simp, ?_⟩
    rintro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact low a (by rw [join]; exact ha)
  · simp at run

/-! ## The relocations of a record -/

open MachoUnwindEdges (addr Sorted)

/-- Those before `lo` have been taken. The next ones before `hi` are those between. -/
theorem taken_mem {l : List Info} (sorted : Sorted l) {lo hi : Nat} {r : Info} :
    r ∈ (l.dropWhile fun r => decide (addr r < lo)).takeWhile (fun r => decide (addr r < hi)) ↔ r ∈ l ∧ lo ≤ addr r ∧ addr r < hi := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have up := (List.pairwise_cons.mp sorted)
    have ih := ih up.2
    by_cases h : addr a < lo
    · rw [List.dropWhile_cons_of_pos (by simpa using h), ih, List.mem_cons]
      constructor
      · rintro ⟨m, h1, h2⟩; exact ⟨.inr m, h1, h2⟩
      · rintro ⟨rfl | m, h1, h2⟩
        · omega
        · exact ⟨m, h1, h2⟩
    · rw [List.dropWhile_cons_of_neg (by simpa using h)]
      have go : ∀ {l : List Info}, Sorted l → (r ∈ l.takeWhile (fun r => decide (addr r < hi)) ↔ r ∈ l ∧ addr r < hi) := by
        intro l
        induction l with
        | nil => simp
        | cons b l ih =>
          intro s
          have s' := List.pairwise_cons.mp s
          by_cases g : addr b < hi
          · rw [List.takeWhile_cons_of_pos (by simpa using g), List.mem_cons, List.mem_cons, ih s'.2]
            constructor
            · rintro (rfl | ⟨m, h⟩)
              · exact ⟨.inl rfl, g⟩
              · exact ⟨.inr m, h⟩
            · rintro ⟨rfl | m, h⟩
              · exact .inl rfl
              · exact .inr ⟨m, h⟩
          · rw [List.takeWhile_cons_of_neg (by simpa using g)]
            constructor
            · simp
            · rintro ⟨m, h⟩
              rcases List.mem_cons.mp m with rfl | m
              · exact absurd h g
              · have := s'.1 _ m; omega
      rw [go sorted]
      constructor
      · rintro ⟨m, h2⟩
        refine ⟨m, ?_, h2⟩
        rcases List.mem_cons.mp m with rfl | m
        · omega
        · have := up.1 _ m; omega
      · rintro ⟨m, _, h2⟩; exact ⟨m, h2⟩

end MachoUnwindNamed
