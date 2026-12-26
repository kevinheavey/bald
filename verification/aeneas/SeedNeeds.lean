import ResolveExtractPipeline
import LinkResolveArchive
import Straight

/-! Which references of the named files still need an archive member. The
table has one byte for each name, which records the strongest definition so
far. Bald keeps a reference exactly when the reference linker finds no
definition for it among the loaded files. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_worklist
open LinkResolve (Object Defn Demand Served Answers)
namespace SeedNeeds
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Rust's order of definitions: none, weak, tentative (COMMON), strong. -/
def level (x : Defn) : Nat := if x.common.isSome then 2 else if x.weak then 1 else 3

/-- The strongest definition of a name in the loaded files. -/
def strongest (live : List Object) (k : Nat) : Nat :=
  (((live.flatMap Object.defs).filter (·.key == k)).map level).foldr max 0

private theorem most {l : List Nat} {n : Nat} (pos : 0 < n) : n ≤ l.foldr max 0 ↔ ∃ x ∈ l, n ≤ x := by
  induction l with
  | nil => simp; omega
  | cons a l ih => simp only [List.foldr_cons,List.mem_cons,exists_eq_or_imp,← ih]; omega

theorem strongest_le (live : List Object) (k : Nat) : strongest live k ≤ 3 := by
  refine Nat.le_of_not_lt fun h => ?_
  obtain ⟨x,mem,big⟩ := (most (by decide)).mp (show 4 ≤ _ from h)
  obtain ⟨d,_,rfl⟩ := List.mem_map.mp mem
  unfold level at big
  split_ifs at big <;> omega

theorem strongest_ge {live : List Object} {o : Object} {x : Defn} {k n : Nat} (mem : o ∈ live) (row : x ∈ o.defs)
    (key : x.key = k) (big : n ≤ level x) : n ≤ strongest live k := by
  rcases Nat.eq_zero_or_pos n with h | pos
  · omega
  · refine (most pos).mpr ⟨_,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨o,mem,row⟩,?_⟩,rfl⟩,big⟩
    simp [key]

/-- The byte tells whether a loaded file serves a demand. -/
theorem served_iff (live : List Object) (d : Demand) :
    Served live d ↔ (if d.upgrade then 3 else 1) ≤ strongest live d.ref.key := by
  have row (n : Nat) (pos : 0 < n) : n ≤ strongest live d.ref.key ↔
      ∃ o ∈ live, ∃ x ∈ o.defs, x.key = d.ref.key ∧ n ≤ level x := by
    rw [strongest,most pos]
    simp only [List.mem_map,List.mem_filter,List.mem_flatMap,beq_iff_eq]
    constructor
    · rintro ⟨_,⟨x,⟨⟨o,ho,hx⟩,k⟩,rfl⟩,big⟩
      exact ⟨o,ho,x,hx,k,big⟩
    · rintro ⟨o,ho,x,hx,k,big⟩
      exact ⟨_,⟨x,⟨⟨o,ho,hx⟩,k⟩,rfl⟩,big⟩
  have strong (x : Defn) : 3 ≤ level x ↔ x.weak = false ∧ x.common = none := by
    unfold level
    cases x.common <;> cases x.weak <;> simp
  have some_ (x : Defn) : 1 ≤ level x := by unfold level; split_ifs <;> omega
  unfold Served Answers
  cases up : d.upgrade
  · rw [show (if false = true then 3 else 1) = 1 from rfl,row 1 (by decide)]
    simp [some_]
  · rw [show (if true = true then 3 else 1) = 3 from rfl,row 3 (by decide)]
    simp [strong]

abbrev Table := bald_resolve_lazy_table.LazyTable
abbrev Entry := bald_resolve_extract_queue.QueueEntry

/-- The number that names the entry in the table. -/
def label (e : Entry) : Nat := e.entry.ordinal.inner.val.val / 4

/-- The two bytes of a name: definitions in objects, and in shared libraries. -/
def bytes (t : Table) (e : Entry) : Option (Nat × Nat) :=
  t.slots.states.val[label e - 1]?.map fun p => (p.regular.1.val,p.shared.1.val)

/-- An entry has a byte for the definitions in the output and one for those in shared libraries. The larger one records the strongest
definition of its name in the loaded files. These include the shared libraries, as objects that define what the library exports. -/
def Records (t : Table) (e : Entry) (live : List Object) (k : Nat) : Prop :=
  0 < label e ∧ ∃ r s, bytes t e = some (r,s) ∧ max r s = strongest live k

/-- No shared library defines the name. -/
def Unshared (t : Table) (n : bald_resolve_lazy_table.EntryRef) : Prop :=
  ∀ r s, t.slots.states.val[n.ordinal.inner.val.val / 4 - 1]?.map (fun p => (p.regular.1.val,p.shared.1.val)) = some (r,s) → s = 0

abbrev State := bald_resolve_lazy_table.Definition

deriving instance DecidableEq for bald_resolve_lazy_table.Definition

def state : Nat → State
  | 0 => .None
  | 1 => .Weak
  | 2 => .Common
  | _ => .Real

theorem load_exact (w : core.sync.atomic.Atomic Std.U8 (core.sync.atomic.private.Align1 Std.U8)) (small : w.1.val ≤ 3) :
    bald_resolve_lazy_table.Definition.load w = ok (state w.1.val) := by
  refine (Straight.pass (x := w.1) rfl _).trans ?_
  obtain ⟨b,f⟩ := w
  simp only at small ⊢
  have cases_ : b = 0#u8 ∨ b = 1#u8 ∨ b = 2#u8 ∨ b = 3#u8 := by
    simp only [UScalar.eq_equiv]
    change b.val = 0 ∨ b.val = 1 ∨ b.val = 2 ∨ b.val = 3
    omega
  rcases cases_ with h | h | h | h <;> subst h <;> rfl

theorem max_exact (m n : Nat) (hm : m ≤ 3) (hn : n ≤ 3) : core.cmp.Ord.max.trait_default
    bald_resolve_lazy_table.Definition.Insts.CoreCmpOrd (state m) (state n) = ok (state (max m n)) := by
  have order : ∃ c, bald_resolve_lazy_table.Definition.Insts.CoreCmpOrd.cmp (state n) (state m) = ok c ∧ (c = .lt ↔ n < m) ∧ (c = .eq ↔ n = m) := by
    have a : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have b : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases a with rfl | rfl | rfl | rfl <;> rcases b with rfl | rfl | rfl | rfl <;> exact ⟨_,rfl,by decide,by decide⟩
  obtain ⟨c,run,less,same⟩ := order
  have below : bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialOrdDefinition.partial_cmp (state n) (state m) = ok (some c) :=
    Straight.pass run _
  change core.cmp.Ord.max_body (core.cmp.PartialOrd.lt_body
    bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialOrdDefinition.partial_cmp) (state m) (state n) = _
  unfold core.cmp.Ord.max_body core.cmp.PartialOrd.lt_body
  rw [below]
  by_cases h : n < m
  · rw [less.mpr h,Nat.max_eq_left (by omega)]; simp
  · have : c ≠ .lt := fun e => h (less.mp e)
    rw [Nat.max_eq_right (by omega)]
    cases c <;> simp at this ⊢

theorem differs (a b : State) : core.cmp.PartialEq.ne.trait_default
    bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition a b = ok (decide (a ≠ b)) := by
  have eq : bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq a b = ok (decide (a = b)) := by
    cases a <;> cases b <;> rfl
  change core.cmp.PartialEq.ne.default bald_resolve_lazy_table.Definition.Insts.CoreCmpPartialEqDefinition.eq a b = _
  unfold core.cmp.PartialEq.ne.default
  rw [eq]
  by_cases h : a = b <;> simp [h]

theorem needs_exact (n : Nat) (small : n ≤ 3) (upgrade : Bool) :
    (state n).needs_provider upgrade = ok (decide (n < if upgrade then 3 else 1)) := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  unfold bald_resolve_lazy_table.Definition.needs_provider bald_resolve_lazy_table.Definition.is_defined
  rcases this with h | h | h | h <;> subst h <;> cases upgrade <;> simp [differs,state]

section
variable {t : Table} {e : Entry} {live : List Object} {k : Nat}

theorem state_exact (records : Records t e live k) :
    (∃ r s, bytes t e = some (r,s) ∧ max r s = strongest live k ∧ bald_resolve_lazy_table.EntryRef.regular_state e.entry t = ok (state r)) ∧
    bald_resolve_lazy_table.EntryRef.definition_state e.entry t = ok (state (strongest live k)) := by
  obtain ⟨some_,r,s,here,most_⟩ := records
  obtain ⟨pair,at_,value⟩ := Option.map_eq_some_iff.mp here
  have regular : pair.regular.1.val = r := congrArg Prod.fst value
  have shared : pair.shared.1.val = s := congrArg Prod.snd value
  have small := strongest_le live k
  have key_ : ∃ n, bald_resolve_lazy_buffers.NameOrdinal.key e.entry.ordinal = ok n ∧ n.val = label e := by
    obtain ⟨⟨⟨⟨x,hx⟩⟩,_⟩,_⟩ := e
    have wide : 2 < UScalarTy.Usize.numBits := by
      rw [UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    refine ⟨⟨x.bv >>> 2⟩,?_,?_⟩
    · unfold bald_resolve_lazy_buffers.NameOrdinal.key
      simp only [core.num.nonzero.NonZero.get,bind_ok]
      first
      | exact Straight.shr x 2#i32 ⟨by decide,wide⟩
      | refine congrArg ok ((UScalar.eq_equiv_bv_eq _ _).mpr ?_)
        exact congrArg x.bv.ushiftRight (Nat.mod_eq_of_lt wide)
    · change (x.bv >>> 2).toNat = x.val / 4
      rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
      rfl
  obtain ⟨n,first,en⟩ := key_
  obtain ⟨i,sub,wrap,ei⟩ := Straight.minusSize n 1#usize (by rw [en]; exact some_)
  have index : bald_resolve_lazy_buffers.NameOrdinal.index e.entry.ordinal = ok i := by
    first | exact (Straight.pass first _).trans sub | exact (Straight.pass first _).trans (congrArg ok wrap)
  have ei : i.val = label e - 1 := by rw [← en]; exact ei
  have cell : bald_resolve_lazy_buffers.Slots.state bald_resolve_lazy_providers.Metadata.Insts.CoreMarkerCopy t.slots i = ok pair := by
    rw [← ei] at at_
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    obtain ⟨x,run,ex⟩ := Straight.result (alloc.vec.Vec.index_usize_spec t.slots.states i lt)
    rw [eq] at ex
    exact ex ▸ run
  have one := load_exact pair.regular (by rw [regular]; omega)
  have two := load_exact pair.shared (by rw [shared]; omega)
  rw [regular] at one
  rw [shared] at two
  constructor
  · exact ⟨r,s,here,most_,(Straight.pass index _).trans ((Straight.pass cell _).trans one)⟩
  · exact (Straight.pass index _).trans ((Straight.pass cell _).trans ((Straight.pass one _).trans
      ((Straight.pass two _).trans ((max_exact _ _ (by omega) (by omega)).trans (by rw [most_])))))

/-- Without a definition in a shared library the regular byte says all. -/
theorem regular_exact (records : Records t e live k) (own : Unshared t e.entry) :
    bald_resolve_lazy_table.EntryRef.regular_state e.entry t = ok (state (strongest live k)) := by
  obtain ⟨⟨r,s,here,most_,run⟩,_⟩ := state_exact records
  rw [own r s here,Nat.max_eq_left (Nat.zero_le _)] at most_
  rw [run,most_]
end

/-- Bald keeps a reference of a named file if no loaded file has a
definition that serves it. A tentative definition also waits for a strong
one, so it is kept until there is one. -/
theorem keeps_exact {t : Table} {e : Entry} {live : List Object} {d : Demand} (records : Records t e live d.ref.key)
    (kind : d.upgrade = e.upgrade_common) (plain : e.local = true → e.upgrade_common = false)
    (own : e.local = true ∨ e.upgrade_common = true → Unshared t e.entry) :
    ∃ b, keeps_seed t e = ok b ∧ (b = true ↔ ¬Served live d) := by
  have regular h := regular_exact records (own h)
  have both := (state_exact records).2
  have small := strongest_le live d.ref.key
  refine ⟨decide (strongest live d.ref.key < if e.upgrade_common then 3 else 1),?_,?_⟩
  · have whole : e.local = false → bald_resolve_extract_queue.QueueEntry.definition_state e t =
        ok (state (strongest live d.ref.key)) := by
      intro l
      unfold bald_resolve_extract_queue.QueueEntry.definition_state
      rw [l]
      cases up : e.upgrade_common
      · exact both
      · refine (Straight.pass (x := t.order) rfl _).trans ((Straight.pass (x := t.order.lld) rfl _).trans ?_)
        cases t.order.lld
        · exact both
        · exact regular (.inr up)
    change (if e.local = true then (bald_resolve_lazy_table.EntryRef.regular_state e.entry t >>= fun s => s.needs_provider false)
      else (bald_resolve_extract_queue.QueueEntry.definition_state e t >>= fun s => s.needs_provider e.upgrade_common)) = _
    by_cases l : e.local = true
    · rw [ite_eq_left l,plain l]
      exact (Straight.pass (regular (.inl l)) _).trans (needs_exact _ small false)
    · rw [ite_eq_right l]
      exact (Straight.pass (whole (by simpa using l)) _).trans (needs_exact _ small _)
  · rw [decide_eq_true_eq,served_iff,kind]
    omega

#print axioms keeps_exact
end SeedNeeds
