import PeBindSearch
import PeWalkStep

/-! What the collector puts in its tables: what an object's symbols define, which definition of a name counts, which names import records
define, and which alternate names of pointers it drops. -/
open Aeneas Aeneas.Std Result bald_pe_section_gc
open PartialLoop (bound pushed)
open PeNameChains (Bytes Map Leads Right Lawful bytes_lawful)
open PeBindSearch (Ref place imp)
namespace PeBindRows
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-! ## Definitions -/

abbrev Definition := bald_pe_gc_definitions.Definition

/-- All definitions of a name, in input order, but for repetitions of the first alone. -/
def history (all : alloc.vec.Vec (alloc.vec.Vec Definition)) : Definition → List Definition
  | .Alternatives i => ((all.val[i.val]?).map (·.val)).getD []
  | d => [d]

/-- The first section among them. -/
def firstSection : List Definition → Option Ref
  | [] => none
  | .Section r _ :: _ => some r
  | _ :: ds => firstSection ds

/-- The history of this definition is there, and it isn't that of `d`. -/
def Other (all : alloc.vec.Vec (alloc.vec.Vec Definition)) (d e : Definition) : Prop := ∀ i, e = .Alternatives i → i.val < all.val.length ∧ d ≠ .Alternatives i

omit [Foreign σ] [Calls σ] in
/-- **`add` appends a definition to the history of its name,** and leaves those of others alone. -/
theorem add_exact {d new d' : Definition} {all all' : alloc.vec.Vec (alloc.vec.Vec Definition)} (there : ∀ i, d = .Alternatives i → i.val < all.val.length)
    (run : bald_pe_gc_definitions.Definition.add d new all = ok (d', all')) : history all' d' = history all d ++ [new] ∧
      (∀ i, d' = .Alternatives i → i.val < all'.val.length) ∧ ∀ e, Other all d e → history all' e = history all e := by
  have fresh : ∀ {e : Definition} {pair : alloc.vec.Vec Definition}, (∀ i, e ≠ .Alternatives i) → pair.val = [e, new] → history all e = [e] →
      (do let all1 ← alloc.vec.Vec.push all pair; ok ((.Alternatives (alloc.vec.Vec.len all) : Definition), all1)) = ok (d', all') → d = e →
      history all' d' = history all d ++ [new] ∧ (∀ i, d' = .Alternatives i → i.val < all'.val.length) ∧ ∀ e, Other all d e → history all' e = history all e := by
    intro e pair _ two one run same
    subst same
    obtain ⟨all1, push, run⟩ := bound run
    have push := pushed _ push
    cases ok_injective run
    refine ⟨?_, fun i h => ?_, fun e other => ?_⟩
    · rw [one]; simp [history, push, two]
    · cases h; simp [push]
    · cases e with
      | Alternatives i => simp only [history]; rw [push, List.getElem?_append_left (other i rfl).1]
      | _ => rfl
  unfold bald_pe_gc_definitions.Definition.add at run
  cases d with
  | Alternatives i =>
    obtain ⟨⟨v, back⟩, at_, run⟩ := bound run
    obtain ⟨here, set⟩ := PartialLoop.got_mut _ at_
    obtain ⟨v1, push, run⟩ := bound run
    have push := pushed _ push
    cases ok_injective run
    refine ⟨?_, fun j h => ?_, fun e other => ?_⟩
    · have lt := there i rfl
      have here : all.val[i.val]? = some v := here
      simp only [history]
      rw [show (back v1).val = all.val.set i.val v1 from set v1, here, List.getElem?_set_self lt]
      exact push
    · cases h; rw [show (back v1).val = all.val.set i.val v1 from set v1, List.length_set]; exact there i rfl
    · cases e with
      | Alternatives j =>
        have ne : i.val ≠ j.val := fun h => (other j rfl).2 (by rw [UScalar.eq_of_val_eq h])
        simp only [history]; rw [show (back v1).val = all.val.set i.val v1 from set v1, List.getElem?_set_ne ne]
      | _ => rfl
  | _ =>
    obtain ⟨y, two, run⟩ := bound run
    cases ok_injective two
    exact fresh (by simp) (by simp [alloc.slice.Slice.into_vec, Array.make]; rfl) rfl run rfl

omit [Calls σ] in
/-- **The section of a name is the first that its history has.** -/
theorem section_exact {defs : bald_pe_gc_definitions.Definitions (σ := σ)} {d : Definition} {r : Option Ref} (plain : ∀ l ∈ defs.alternatives.val, ∀ e ∈ l.val, ∀ i, e ≠ .Alternatives i)
    (run : bald_pe_gc_definitions.Definitions.section defs d = ok r) : r = firstSection (history defs.alternatives d) := by
  unfold bald_pe_gc_definitions.Definitions.section at run
  obtain ⟨ds, found, run⟩ := bound run
  have is : ds.val = history defs.alternatives d := by
    unfold bald_pe_gc_definitions.Definitions.candidates at found
    cases d with
    | Alternatives i =>
      obtain ⟨v, at_, found⟩ := bound found
      cases ok_injective found
      simp [history, PartialLoop.got _ at_, alloc.vec.Vec.deref]
    | _ => cases ok_injective found; simp [history]
  rw [← is]
  obtain ⟨it, start, run⟩ := bound run
  cases ok_injective start
  obtain ⟨⟨o, it'⟩, search, run⟩ := bound run
  cases ok_injective run
  unfold core.slice.iter.IteratorSliceIter.find_map core.iter.traits.iterator.Iterator.find_map.default at search
  have less : ∀ e ∈ ds.val, ∀ i, e ≠ .Alternatives i := by
    intro e mem i h
    rw [is] at mem
    unfold history at mem
    split at mem
    · rename_i j
      cases at_ : defs.alternatives.val[j.val]? with
      | none => simp [at_] at mem
      | some l => exact plain l (List.mem_of_getElem? at_) e (by simpa [at_] using mem) i h
    · rename_i no; cases List.mem_singleton.mp mem; exact no i h
  refine PartialLoop.returns (fun x : core.slice.iter.Iter Definition × _ => x.1.slice = ds ∧ firstSection ds.val = firstSection (ds.val.drop x.1.i))
    (fun y : Option Ref × _ => y.1 = firstSection ds.val) ?_ ⟨rfl, by simp⟩ search
  rintro ⟨it, f⟩ r ⟨rfl, same⟩ turn
  dsimp only at same turn
  obtain ⟨⟨x, it1⟩, next, turn⟩ := bound turn
  obtain ⟨h1, h2, h3⟩ := PartialLoop.next_element _ next
  dsimp only at h1 h2 h3
  cases x with
  | none =>
    cases ok_injective turn
    show none = _
    rw [same, List.drop_eq_nil_of_le (h2 rfl).1]; rfl
  | some e =>
    obtain ⟨at_, up⟩ := h3 e rfl
    obtain ⟨⟨y, f'⟩, call, turn⟩ := bound turn
    obtain ⟨y', here, call⟩ := bound call
    cases ok_injective call
    obtain ⟨lt, at_⟩ := List.getElem?_eq_some_iff.mp at_
    have split : it.slice.val.drop it.i = e :: it.slice.val.drop (it.i+1) := by rw [← at_]; exact List.drop_eq_getElem_cons lt
    rw [split] at same
    have here : bald_pe_gc_definitions.Definition.section e = ok y := here
    cases e with
    | Section m v =>
      cases ok_injective here
      cases ok_injective turn
      exact same.symm
    | Alternatives i => exact absurd rfl (less _ (List.mem_of_getElem (h := lt) at_) i)
    | _ =>
      cases ok_injective here
      cases ok_injective turn
      exact ⟨h1, by rw [same, up]; rfl⟩

omit [Foreign σ] [Calls σ] in
/-- Where an external symbol is: the number of its section, if it has one. -/
theorem external_section {e : bald_coff_index.External} {o : Option Std.Usize} (run : bald_coff_index.External.section e = ok o) :
    ∀ si : Nat, (∃ s, o = some s ∧ s.val = si) ↔ e.section_number.val = si+1 := by
  intro si
  unfold bald_coff_index.External.section at run
  obtain ⟨r, conv, run⟩ := bound run
  unfold Usize.Insts.CoreConvertTryFromI32TryFromIntError.try_from at conv
  cases ok_injective conv
  obtain ⟨o1, h1, run⟩ := bound run
  obtain ⟨cf, h2, run⟩ := bound run
  by_cases h : 0 ≤ e.section_number.val
  · rw [dite_eq_left h] at h1
    cases ok_injective h1
    cases ok_injective h2
    cases ok_injective run
    have sub := Usize.checked_sub_bv_spec (UScalar.ofNatCore e.section_number.val.toNat (by have := e.section_number.hBounds; scalar_tac) : Std.Usize) 1#usize
    split at sub
    · rename_i z eq
      simp only [UScalar.ofNatCore_val_eq] at sub
      obtain ⟨le, val, _⟩ := sub
      have one : (1#usize).val = 1 := rfl
      constructor
      · rintro ⟨s, h, is⟩; rw [eq] at h; cases h; omega
      · intro h; exact ⟨z, eq, by omega⟩
    · rename_i eq
      simp only [UScalar.ofNatCore_val_eq] at sub
      have one : (1#usize).val = 1 := rfl
      constructor
      · rintro ⟨s, h, is⟩; rw [eq] at h; cases h
      · intro h; omega
  · rw [dite_eq_right h] at h1
    cases ok_injective h1
    cases ok_injective h2
    cases ok_injective run
    simp; omega

/-- **What a symbol defines its name as.** It is a section only if selection kept that, and the symbol doesn't lead a copy that was replaced. -/
theorem define_exact {oi : Std.Usize} {object : bald_coff.CoffObject (σ := σ)} {e : bald_coff_index.External} {kept : Slice Bool}
    {roles : Slice (Option (bald_pe_comdat.Comdat (σ := σ)))} {wide : Slice Std.U64} {o : Option Definition} (small : oi.val < 2^32) (narrow : kept.val.length ≤ 2^32)
    (run : bald_pe_gc_definitions.scan.define oi object e kept roles wide = ok (.Ok o)) (r : Nat × Nat) :
    (∃ m v, o = some (.Section m v) ∧ place m = r) ↔ r.1 = oi.val ∧ e.section_number.val = r.2+1 ∧ kept.val[r.2]? = some true ∧
      ∃ role, roles.val[r.2]? = some role ∧ ∀ c, role = some c → bald_pe_comdat.Comdat.replaces c object (UScalar.cast .Usize e.index) = ok false := by
  unfold bald_pe_gc_definitions.scan.define at run
  obtain ⟨index, same, run⟩ := bound run
  cases ok_injective same
  obtain ⟨o1, where_, run⟩ := bound run
  have at_ := external_section where_ r.2
  cases o1 with
  | none =>
    -- It has no section, and defines none.
    have no : ∀ m v, o ≠ some (.Section m v) := by
      intro m v h
      subst h
      obtain ⟨b, _, run⟩ := bound run
      split at run
      · cases ok_injective run
      split at run
      · cases ok_injective run
      dsimp only at run
      split at run
      · obtain ⟨_, _, run⟩ := bound run; cases ok_injective run
      · obtain ⟨_, _, run⟩ := bound run; cases ok_injective run
    constructor
    · rintro ⟨m, v, h, _⟩; exact (no m v h).elim
    · rintro ⟨_, h, _⟩; obtain ⟨s, h, _⟩ := at_.mpr h; cases h
  | some si =>
    dsimp only at run
    split at run
    · obtain ⟨_, _, run⟩ := bound run; obtain ⟨_, _, run⟩ := bound run; cases ok_injective run
    rename_i inside
    have lt : si.val < kept.val.length := by simpa using inside
    obtain ⟨b, hb, run⟩ := bound run
    have hb := PeWalkStep.index_ok hb
    have number : e.section_number.val = r.2+1 ↔ si.val = r.2 := at_.symm.trans ⟨fun ⟨s, h, e⟩ => by cases h; exact e, fun e => ⟨si, rfl, e⟩⟩
    rw [number]
    -- The section that it defines, if it does.
    have gives : ∀ {m : Ref}, bald_pe_write_types.InputSectionRef.from_indices_unchecked oi si = ok m → place m = (oi.val, si.val) := by
      intro m h
      have top : U32.rMax = 2^32-1 := by simp [U32.rMax]
      have ho : oi.val ≤ U32.rMax := by omega
      have hs : si.val ≤ U32.rMax := by omega
      simp only [bald_pe_write_types.InputSectionRef.from_indices_unchecked, bald_pe_write_types.ObjectId.from_usize_unchecked,
        bald_pe_write_types.InputSectionId.from_usize_unchecked, bald_pe_write_types.InputSectionRef.new, lift, massert] at h
      simp [ho, hs] at h
      subst h
      have low {a : Std.Usize} (h : a.val < 2^32) : (UScalar.cast .U32 a : Std.U32).val = a.val := by
        simp only [UScalar.cast_val_eq, UScalarTy.numBits]; exact Nat.mod_eq_of_lt h
      exact Prod.ext (low small) (low (by omega))
    cases b with
    | false =>
      cases ok_injective run
      constructor
      · rintro ⟨_, _, h, _⟩; cases h
      · rintro ⟨_, h, stays, _⟩; rw [← h, hb] at stays; cases stays
    | true =>
      obtain ⟨role, hr, run⟩ := bound run
      have hr := PeWalkStep.index_ok hr
      have goes (free : ∀ c, role = some c → bald_pe_comdat.Comdat.replaces c object (UScalar.cast .Usize e.index) = ok false)
          (run : (do let isr ← bald_pe_write_types.InputSectionRef.from_indices_unchecked oi si; (ok (.Ok (some (.Section isr e.value))) : Result (core.result.Result (Option Definition) anyhow.Error))) = ok (.Ok o)) :
          (∃ m v, o = some (.Section m v) ∧ place m = r) ↔ r.1 = oi.val ∧ si.val = r.2 ∧ kept.val[r.2]? = some true ∧
            ∃ role, roles.val[r.2]? = some role ∧ ∀ c, role = some c → bald_pe_comdat.Comdat.replaces c object (UScalar.cast .Usize e.index) = ok false := by
        obtain ⟨m, ref, run⟩ := bound run
        cases ok_injective run
        constructor
        · rintro ⟨m', v, h, is⟩
          cases h
          have is := (gives ref).symm.trans is
          cases is
          exact ⟨rfl, rfl, hb, role, hr, free⟩
        · rintro ⟨h1, h2, _⟩
          exact ⟨m, _, rfl, (gives ref).trans (Prod.ext h1.symm h2)⟩
      cases role with
      | none => exact goes (by simp) run
      | some c =>
        obtain ⟨b1, asked, run⟩ := bound run
        cases b1 with
        | false => exact goes (fun c' h => by cases h; exact asked) run
        | true =>
          cases ok_injective run
          constructor
          · rintro ⟨_, _, h, _⟩; cases h
          · rintro ⟨_, h, _, role', at', free⟩
            rw [← h, hr] at at'
            cases at'
            cases ok_injective (asked.symm.trans (free c rfl))

omit [Foreign σ] [Calls σ] in
/-- The row of a name is right if all its definitions in sections that count are in the section that it means. -/
theorem first_right {ds : List Definition} {r : Nat × Nat} (here : ∃ m v, .Section m v ∈ ds) (all : ∀ m v, .Section m v ∈ ds → place m = r) :
    (firstSection ds).map place = some r := by
  induction ds with
  | nil => obtain ⟨_, _, h⟩ := here; cases h
  | cons d ds ih =>
    cases d with
    | Section m v => exact congrArg some (all m v (by simp))
    | _ =>
      refine ih ?_ fun m v h => all m v (List.mem_cons_of_mem _ h)
      obtain ⟨m, v, h⟩ := here
      exact ⟨m, v, by simpa using h⟩

/-! ## Imports -/

/-- What a map has for a name. -/
def look {V : Type} (m : Map Bytes V) (n : Bytes) : Option V := (m.entries.find? (fun e => decide (n = e.1))).map Prod.snd

omit [Foreign σ] [Calls σ] in
theorem compares (a b : Bytes) : (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = ok (decide (a = b)) := by
  change core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = _
  have e := core.slice.cmp.PartialEqSlice.eq_u8 a b
  rw [e]
  congr 1
  have := bytes_lawful a b _ (show (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq a b = _ from e)
  exact Bool.eq_iff_iff.mpr (by rw [this]; simp)

/-- **The import table has the names of all records**, each with whether one of them is code. -/
theorem imported_exact {I : Type} {inst : core.iter.traits.iterator.Iterator I (Bytes × Bool)} {it : I} {records : List (Bytes × Bool)}
    (yields : inst.Yields it records) {m : Map Bytes Bool} (run : bald_pe_gc_bindings.imported inst it = ok m) (n : Bytes) :
    look m n = if ∃ p ∈ records, p.1 = n then some (records.any fun p => decide (p.1 = n) && p.2) else none := by
  unfold bald_pe_gc_bindings.imported at run
  obtain ⟨m0, new, run⟩ := bound run
  cases ok_injective new
  unfold bald_pe_gc_bindings.imported_loop at run
  let Has (m : Map Bytes Bool) (l : List (Bytes × Bool)) := ∀ n, look m n = if ∃ p ∈ l, p.1 = n then some (l.any fun p => decide (p.1 = n) && p.2) else none
  suffices Has m records from this n
  refine PartialLoop.returns (fun x : I × Map Bytes Bool => ∃ did rest, records = did ++ rest ∧ inst.Yields x.1 rest ∧ Has x.2 did) (fun m => Has m records)
    ?_ ⟨[], records, rfl, yields, fun n => by simp [look]⟩ run
  rintro ⟨i, m1⟩ r ⟨did, rest, whole, yields, sofar⟩ turn
  dsimp only at yields sofar
  unfold bald_pe_gc_bindings.imported_loop.body at turn
  obtain ⟨⟨o, i'⟩, next, turn⟩ := bound turn
  cases yields with
  | nil stop =>
    cases ok_injective (stop.symm.trans next)
    cases ok_injective turn
    rw [whole, List.append_nil]; exact sofar
  | @cons _ _ p rest one tail =>
    cases ok_injective (one.symm.trans next)
    obtain ⟨k, code⟩ := p
    obtain ⟨e, put, entry, insert, after⟩ := std.collections.hash.map.HashMap.entry_or_insert.spec (Slice.Insts.CoreCmpEq core.cmp.EqU8) m1 k false (compares k)
    obtain ⟨⟨e', back⟩, entry', turn⟩ := bound turn
    cases ok_injective (entry.symm.trans entry')
    obtain ⟨⟨b, back'⟩, insert', turn⟩ := bound turn
    cases ok_injective (insert.symm.trans insert')
    cases ok_injective turn
    refine ⟨did ++ [(k, code)], rest, by simp [whole], tail, fun n => ?_⟩
    have at_ : look ⟨(put ((look m1 k).getD false || code)).entries⟩ n = if n = k then some ((look m1 k).getD false || code) else look m1 n := after _ n
    change look ⟨(put ((look m1 k).getD false || code)).entries⟩ n = _
    rw [at_]
    by_cases same : n = k
    · subst same
      rw [sofar n]
      by_cases old : ∃ p ∈ did, p.1 = n
      · simp [old]
      · have none_ : (did.any fun p => decide (p.1 = n) && p.2) = false :=
          List.any_eq_false.mpr fun p h => by simp [show p.1 ≠ n from fun e => old ⟨p, h, e⟩]
        simp [old, none_]
    · have ne : k ≠ n := fun e => same e.symm
      rw [sofar n]
      simp [same, ne]

/-! ## Pointers -/

/-- Whether the name is that of a pointer. -/
def Points (n : Bytes) : Prop := ∃ p : List Std.U8, n.val = imp ++ p

omit [Foreign σ] [Calls σ] in
theorem starts {n : Bytes} {b : Bool} (run : core.slice.Slice.starts_with core.cmp.PartialEqU8 n (Array.to_slice (Array.make 6#usize imp)) = ok b) :
    b = true ↔ Points n := by
  rw [core.slice.Slice.starts_with_u8] at run
  cases ok_injective run
  rw [List.isPrefixOf_iff_prefix]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨a, r, e, one, _⟩ := List.map_eq_append_iff.mp h.symm
    exact ⟨r, by rw [e, List.map_injective_iff.mpr (fun _ _ h => UScalar.eq_of_val_eq h) one]; simp [Array.make]⟩
  · rintro ⟨p, h⟩
    exact ⟨p.map UScalar.val, by rw [h, List.map_append]; simp [Array.make]⟩

omit [Foreign σ] in
/-- After `remove` a map has the entries with other keys. -/
theorem removed {eq : core.cmp.Eq Bytes} {hash hash'} {S H : Type} {hasher : core.hash.BuildHasher S H} {m m' : Map Bytes Bytes} {n : Bytes} {old}
    (run : std.collections.hash.map.HashMap.remove eq hash hasher (Shared0T.Insts.CoreBorrowBorrow Bytes) hash' (Slice.Insts.CoreCmpEq core.cmp.EqU8) m n = ok (old, m')) :
    ∀ p, p ∈ m'.entries ↔ p ∈ m.entries ∧ p.1 ≠ n := by
  unfold std.collections.hash.map.HashMap.remove at run
  obtain ⟨_, _, run⟩ := bound run
  obtain ⟨es, folded, run⟩ := bound run
  cases ok_injective run
  have kept : ∀ (l : List (Bytes × Bytes)) es, l.foldrM (fun (e : Bytes × Bytes) (es : List (Bytes × Bytes)) => do
      let k ← (Shared0T.Insts.CoreBorrowBorrow Bytes).borrow e.1
      let b ← (Slice.Insts.CoreCmpEq core.cmp.EqU8).partialEqInst.eq n k
      ok (if b then es else e :: es)) [] = ok es → ∀ p, p ∈ es ↔ p ∈ l ∧ p.1 ≠ n := by
    intro l
    induction l with
    | nil => intro es h; cases ok_injective h; simp
    | cons a l ih =>
      intro es h p
      rw [List.foldrM_cons] at h
      obtain ⟨es', h', h⟩ := bound h
      obtain ⟨k, hk, h⟩ := bound h
      cases ok_injective hk
      obtain ⟨b, hb, h⟩ := bound h
      cases ok_injective h
      have is := bytes_lawful _ _ _ hb
      have ih := ih _ h' p
      cases b with
      | true =>
        have same : n = a.1 := is.mp rfl
        rw [ite_eq_left rfl, ih, List.mem_cons]
        exact ⟨fun h => ⟨.inr h.1, h.2⟩, fun h => ⟨h.1.elim (fun e => absurd (e ▸ same.symm) h.2) id, h.2⟩⟩
      | false =>
        have other : n ≠ a.1 := fun e => by simpa using is.mpr e
        simp only [Bool.false_eq_true, ite_false, List.mem_cons, ih]
        exact ⟨fun h => h.elim (fun e => ⟨.inl e, e ▸ other.symm⟩) fun h => ⟨.inr h.1, h.2⟩, fun h => h.1.imp id (⟨·, h.2⟩)⟩
  exact kept _ _ folded

/-- What a name gives way to while pointers are dropped: the end is whether something defines it. -/
def step {T : Type} (inst : core.ops.function.Fn T Bytes Bool) (known : T) (alternate : Map Bytes Bytes) : Bytes → Result (core.result.Result Bytes Bool) :=
  bald_pe_gc_bindings.drop_dead_pointers.closure.Insts.CoreOpsFunctionFnTupleShared1SliceU8ResultShared2SliceU8Bool.call inst (known, alternate)

/-- **An alternate name of a pointer stays only if it leads to something that is defined.** All others stay. -/
theorem drop_exact {T : Type} {inst : core.ops.function.Fn T Bytes Bool} {known : T} {alternate out : Map Bytes Bytes} (keys : (alternate.entries.map Prod.fst).Nodup)
    (run : bald_pe_gc_bindings.drop_dead_pointers inst alternate known = ok out) :
    ∀ p, p ∈ out.entries ↔ p ∈ alternate.entries ∧ (Points p.1 → ∃ i, Leads (step inst known alternate) i p.2 true) := by
  unfold bald_pe_gc_bindings.drop_dead_pointers at run
  obtain ⟨m0, new, run⟩ := bound run
  cases ok_injective new
  obtain ⟨it, order, run⟩ := bound run
  cases ok_injective order
  obtain ⟨dead, first, run⟩ := bound run
  obtain ⟨it, start, run⟩ := bound run
  cases ok_injective start
  let Gone (p : Bytes × Bytes) := Points p.1 ∧ ∀ i, ¬Leads (step inst known alternate) i p.2 true
  have order := (core.slice.Slice.ties alternate.entries).property
  have found : (∀ n ∈ dead.val, ∃ p ∈ alternate.entries, p.1 = n ∧ Gone p) ∧ ∀ p ∈ alternate.entries, Gone p → p.1 ∈ dead.val := by
    unfold bald_pe_gc_bindings.drop_dead_pointers_loop0 at first
    refine PartialLoop.returns (fun x : List (Bytes × Bytes) × Map Bytes Bool × alloc.vec.Vec Bytes => (∀ p ∈ x.1, p ∈ alternate.entries) ∧
        (∀ p ∈ x.2.1.entries, Right (step inst known alternate) false p.1 p.2) ∧ (∀ n ∈ x.2.2.val, ∃ p ∈ alternate.entries, p.1 = n ∧ Gone p) ∧
        ∀ p ∈ alternate.entries, Gone p → p ∈ x.1 ∨ p.1 ∈ x.2.2.val)
      (fun dead : alloc.vec.Vec Bytes => (∀ n ∈ dead.val, ∃ p ∈ alternate.entries, p.1 = n ∧ Gone p) ∧ ∀ p ∈ alternate.entries, Gone p → p.1 ∈ dead.val)
      ?_ ⟨fun p h => order.mem_iff.mp h, by simp, by simp, fun p h _ => .inl (order.mem_iff.mpr h)⟩ first
    rintro ⟨l, ends, dead⟩ r ⟨sub, right, gone, all⟩ turn
    dsimp only at sub right gone all
    unfold bald_pe_gc_bindings.drop_dead_pointers_loop0.body at turn
    obtain ⟨⟨o, l'⟩, next, turn⟩ := bound turn
    cases ok_injective next
    cases l with
    | nil => cases ok_injective turn; exact ⟨gone, fun p h g => (all p h g).elim (by simp) id⟩
    | cons q l =>
      obtain ⟨n, t⟩ := q
      obtain ⟨s, same, turn⟩ := bound turn
      cases ok_injective same
      obtain ⟨b, asked, turn⟩ := bound turn
      have points := starts asked
      have sub' : ∀ p ∈ l, p ∈ alternate.entries := fun p h => sub p (List.mem_cons_of_mem _ h)
      -- This pair needs no more care: it isn't gone, or its name is among the dead.
      have rest {dead' : alloc.vec.Vec Bytes} (more : ∀ n ∈ dead.val, n ∈ dead'.val) (now : Gone (n, t) → n ∈ dead'.val) :
          ∀ p ∈ alternate.entries, Gone p → p ∈ l ∨ p.1 ∈ dead'.val := fun p h g => by
        rcases all p h g with h | h
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr (now g)
          · exact .inl h
        · exact .inr (more _ h)
      cases b with
      | false =>
        cases ok_injective turn
        exact ⟨sub', right, gone, rest (fun _ h => h) fun g => absurd (points.mpr g.1) (by simp)⟩
      | true =>
        obtain ⟨⟨b1, ends1⟩, ended, turn⟩ := bound turn
        obtain ⟨here, right'⟩ := PeNameChains.chain_end (copy := Shared0T.Insts.CoreMarkerCopy _) (copy' := core.marker.CopyBool) (fun a b r => bytes_lawful a b r) right ended
        cases b1 with
        | true =>
          cases ok_injective turn
          refine ⟨sub', right', gone, rest (fun _ h => h) fun g => ?_⟩
          rcases here with ⟨i, leads⟩ | ⟨no, _⟩
          · exact absurd leads (g.2 i)
          · cases no
        | false =>
          obtain ⟨dead1, push, turn⟩ := bound turn
          have push := pushed _ push
          cases ok_injective turn
          refine ⟨sub', right', fun k h => ?_, rest (by rw [push]; simp_all) fun _ => by rw [push]; simp⟩
          rw [push] at h
          rcases List.mem_append.mp h with h | h
          · exact gone k h
          · rw [List.mem_singleton.mp h]
            exact ⟨(n, t), sub _ (by simp), rfl, points.mp rfl, fun i leads => by have := here.only leads; cases this⟩
  unfold bald_pe_gc_bindings.drop_dead_pointers_loop1 at run
  have after : ∀ p, p ∈ out.entries ↔ p ∈ alternate.entries ∧ p.1 ∉ dead.val := by
    refine PartialLoop.returns (fun x : alloc.vec.into_iter.IntoIter Bytes × Map Bytes Bytes => ∃ did, dead.val = did ++ x.1.val ∧
        ∀ p, p ∈ x.2.entries ↔ p ∈ alternate.entries ∧ p.1 ∉ did)
      (fun m : Map Bytes Bytes => ∀ p, p ∈ m.entries ↔ p ∈ alternate.entries ∧ p.1 ∉ dead.val) ?_ ⟨[], rfl, by simp⟩ run
    rintro ⟨it, m⟩ r ⟨did, whole, sofar⟩ turn
    dsimp only at whole sofar
    unfold bald_pe_gc_bindings.drop_dead_pointers_loop1.body at turn
    obtain ⟨⟨o, it'⟩, next, turn⟩ := bound turn
    unfold alloc.vec.into_iter.IteratorIntoIter.next at next
    split at next
    · rename_i empty
      cases ok_injective next
      cases ok_injective turn
      rw [whole, empty, List.append_nil]; exact sofar
    · rename_i a rest some_
      cases ok_injective next
      obtain ⟨⟨_, m1⟩, gone, turn⟩ := bound turn
      cases ok_injective turn
      refine ⟨did ++ [a], whole.trans ((congrArg (did ++ ·) some_).trans (by simp)), fun p => ?_⟩
      rw [show p ∈ m1.entries ↔ _ from removed gone p, sofar p]
      simp only [List.mem_append, List.mem_singleton, not_or, and_assoc]
  intro p
  rw [after]
  refine and_congr_right fun mem => ⟨fun h points => ?_, fun h bad => ?_⟩
  · exact Classical.byContradiction fun no => h (found.2 p mem ⟨points, fun i l => no ⟨i, l⟩⟩)
  · obtain ⟨q, hq, same, points, no⟩ := found.1 _ bad
    have : q = p := by
      have := List.inj_on_of_nodup_map keys hq mem same
      exact this
    subst this
    obtain ⟨i, l⟩ := h points
    exact no i l

/-- **What counts as defined**: what an object defines, also weakly, and what an import record has the name of, or that of the pointer without
`__imp_`. -/
theorem known_exact {n : Bytes} {defs : bald_pe_gc_definitions.Definitions (σ := σ)} {weak : Map Bytes Bytes} {imports : Map Bytes Bool} {b : Bool}
    (run : bald_pe_gc_bindings.is_known n defs weak imports = ok b) :
    b = true ↔ bald_pe_names.names.NameMap.contains_key bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy defs.names n = ok true ∨
      (look weak n).isSome = true ∨ ∃ p : Bytes, (n.val = imp ++ p.val ∨ p = n ∧ ¬Points n) ∧ (look imports p).isSome = true := by
  have asks : ∀ {V : Type} {m : Map Bytes V} {k : Bytes} {b : Bool}, std.collections.hash.map.HashMap.contains_key (Shared0T.Insts.CoreBorrowBorrow Bytes)
      (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k = ok b → b = (look m k).isSome := by
    intro V m k b h
    obtain ⟨o, found, h⟩ := bound h
    cases ok_injective h
    have spec := std.collections.hash.map.HashMap.get.spec (Shared0T.Insts.CoreBorrowBorrow Bytes) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m k id (fun _ _ => rfl) (compares k)
    rw [ok_injective (found.symm.trans spec)]
    rfl
  unfold bald_pe_gc_bindings.is_known at run
  obtain ⟨o, cut, run⟩ := bound run
  have cut := PeBindSearch.strip cut
  obtain ⟨p, same, run⟩ := bound run
  cases ok_injective same
  have name_ : ∀ q : Bytes, (n.val = imp ++ q.val ∨ q = n ∧ ¬Points n) ↔ q = o.getD n := by
    intro q
    cases o with
    | some p =>
      have cut : n.val = imp ++ p.val := cut
      constructor
      · rintro (h | ⟨_, no⟩)
        · exact (Slice.eq_iff _ _).mpr (List.append_cancel_left (h.symm.trans cut))
        · exact absurd ⟨_, cut⟩ no
      · rintro rfl; exact .inl cut
    | none =>
      have cut : ∀ p : Bytes, n.val ≠ imp ++ p.val := cut
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact absurd h (cut q)
        · exact h
      · rintro rfl
        refine .inr ⟨rfl, fun ⟨p, h⟩ => cut (.from p ?_) (by rw [Slice.from_val]; exact h)⟩
        have := q.length_ineq
        rw [h] at this
        simp at this
        omega
  simp only [name_, exists_eq_left]
  obtain ⟨d, h1, run⟩ := bound run
  cases d with
  | true => cases ok_injective run; simp [h1]
  | false =>
    have h1 : ¬bald_pe_names.names.NameMap.contains_key bald_pe_gc_definitions.Definition.Insts.CoreMarkerCopy defs.names n = ok true := by
      rw [h1]; intro h; cases ok_injective h
    obtain ⟨w, h2, run⟩ := bound run
    have h2 := asks h2
    cases w with
    | true => cases ok_injective run; simp [← h2]
    | false =>
      have h3 := asks run
      simp only [h1, ← h2, Bool.false_eq_true, false_or, h3]
      cases o <;> rfl

#print axioms add_exact
#print axioms section_exact
#print axioms define_exact
#print axioms first_right
#print axioms known_exact
#print axioms imported_exact
#print axioms drop_exact
end PeBindRows
