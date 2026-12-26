/-! The section part of binding for GNU x86-64 without scripts, DSOs or wrapping.
The translations of assignment and GC have different Rust types. Project a section
definition to its (file,symbol), as in BindFinish.placedAt, before comparing them.
Names are bytes, including the suffix in the test in versions_bind_no_sections. -/
namespace DriverMarks

abbrev Bytes := List Nat
abbrev Id := Nat × Nat
abbrev Table := List (Bytes × Option Id)

def bounds := ["_edata","__bss_start","_end"].map fun s => s.toList.map Char.toNat

def Free (mid : Table) (n : Bytes) := ∀ p, (n,some p) ∉ mid

/-- A versioned global of a flagged file, split at the first '@'. -/
structure Version where
  base : Bytes
  suffix : Bytes
  undef : Bool

def Version.name (v : Version) := v.base ++ 64 :: v.suffix

structure Guard (mid : Table) (versions : List Version) : Prop where
  noBounds : ∀ n ∈ bounds, Free mid n
  versionsSafe : ∀ v ∈ versions, v.undef = true ∧ Free mid v.base ∧ Free mid v.name

/-- Boolean tests of the ready, ordinary GNU arm in finish-resolution.
With no DSOs or script assignments, both of those extra tests are true.
The caller supplies the flagged versioned symbols and faithful mid lookups. -/
def clearName (mid : Table) (n : Bytes) :=
  mid.all fun g => !(g.1 == n && g.2.isSome)

def allowed (mid : Table) (vs : List Version) :=
  bounds.all (clearName mid) &&
    vs.all fun v => v.undef && clearName mid v.base && clearName mid v.name

theorem guard_of_allowed {mid vs} (ok : allowed mid vs = true) : Guard mid vs := by
  have free (n) (h : clearName mid n = true) : Free mid n := by
    intro p hp
    have := List.all_eq_true.mp h (n,some p) hp
    simp at this
  obtain ⟨bs,safe⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨fun n hn => free n (List.all_eq_true.mp bs n hn),?_⟩
  intro v hv
  obtain ⟨pair,full⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp safe v hv)
  obtain ⟨u,base⟩ := Bool.and_eq_true_iff.mp pair
  exact ⟨u,free _ base,free _ full⟩

/-- BindFinish.Unbound specialized to bounds=true and the empty --defsym list
(latest [] is none). -/
def Unbound (mid : Table) := ∀ g ∈ mid, g.2.isSome = true → g.1 ∉ bounds

theorem Guard.unbound {mid vs} (h : Guard mid vs) : Unbound mid := by
  rintro ⟨n,_ | p⟩ mem placed hn
  · cases placed
  · exact h.noBounds n hn p mem

def Stays (a b : Table) := ∀ (i : Nat) g, a[i]? = some g → b[i]? = some g

/-- Apply the conclusion of BindFinish.sections_stay directly to the two
unprojected lists. G can be the assignment translation's Global. -/
theorem of_sections_stay {G : Type} (spell : G → Bytes) (placedAt : G → Option Id)
    {gs gs' : List G}
    (stay : ∀ (i : Nat) g, gs[i]? = some g → ∃ g', gs'[i]? = some g' ∧
      spell g' = spell g ∧ placedAt g' = placedAt g) :
    Stays (gs.map fun g => (spell g,placedAt g)) (gs'.map fun g => (spell g,placedAt g)) := by
  intro i g h
  rw [List.getElem?_map] at h ⊢
  obtain ⟨x,hx,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨y,hy,a,b⟩ := stay i x hx
  rw [hy,Option.map_some,a,b]

/-- A tail may copy the base definition into a versioned reference. Record the
source in the assigned table. The driver must account for every changed row. -/
def Fold (vs : List Version) (a b : Table) := ∀ (i : Nat) g, a[i]? = some g →
  b[i]? = some g ∨ ∃ v ∈ vs, g.1 = v.name ∧ ∃ j : Nat, ∃ p, a[j]? = some (v.base,p) ∧
    b[i]? = some (g.1,p)

/-- The two actual global arrays and the specialization of
BindFinish.sections_stay to Tabled, Settled, ranked globals and no
--defsym. The antecedent is the nontrivial part of BindFinish.Unbound.
Keep it under the quantifier so that the guard discharges it here. -/
def Assignment (mid assigned : Table) : Prop :=
  ∃ (G : Type) (spell : G → Bytes) (placedAt : G → Option Id) (gs gs' : List G),
    mid = gs.map (fun g => (spell g,placedAt g)) ∧
    assigned = gs'.map (fun g => (spell g,placedAt g)) ∧
    ((∀ g ∈ gs, (placedAt g).isSome = true → spell g ∉ bounds) →
      ∀ (i : Nat) g, gs[i]? = some g → ∃ g', gs'[i]? = some g' ∧
        spell g' = spell g ∧ placedAt g' = placedAt g)

theorem Assignment.stays {mid assigned} (a : Assignment mid assigned)
    (free : Unbound mid) : Stays mid assigned := by
  obtain ⟨G,spell,placedAt,gs,gs',rfl,rfl,stay⟩ := a
  apply of_sections_stay spell placedAt
  apply stay
  intro g mem
  exact free _ (List.mem_map_of_mem (f := fun g => (spell g,placedAt g)) mem)

structure Binding where
  mid : Table
  assigned : Table
  final : Table
  versions : List Version
  accepted : allowed mid versions = true
  assignment : Assignment mid assigned
  /-- Assignment creates no new section definitions. -/
  fresh : ∀ n p, (n,some p) ∈ assigned → (n,some p) ∈ mid
  fold : Fold versions assigned final

theorem Binding.guard (b : Binding) : Guard b.mid b.versions := guard_of_allowed b.accepted

theorem Binding.stable (b : Binding) : Stays b.mid b.final := by
  intro i g h
  rcases b.fold i g (b.assignment.stays b.guard.unbound i g h) with same | ⟨v,hv,name,j,p,src,dst⟩
  · exact same
  obtain ⟨_,base,full⟩ := b.guard.versionsSafe v hv
  cases p with
  | some p => exact absurd (b.fresh _ _ (List.mem_of_getElem? src)) (base p)
  | none =>
    obtain ⟨n,_ | q⟩ := g
    · exact dst
    · change n = v.name at name
      subst n
      exact absurd (List.mem_of_getElem? h) (full q)

/-- MidDefinitions::slot after checked_sub and the extra range check
of FinalDefinitions::slot. A successful lookup of a local gives none. -/
def checked (gs : Table) (o : Option Nat) := o.filter (· < gs.length)

def answer (gs : Table) (home : Id → Option Id) (i : Nat) :=
  gs[i]?.bind fun g => g.2.bind home

/-- The two successful-call comparisons needed by SameTargets.Agree.
Section answers use TargetRows.defined_exact (recorded hints agree with
sym_real_section). No comparison is needed beyond the old global table. -/
structure Agree (b : Binding) (slot : Nat → Option Nat) (home : Id → Option Id) : Prop where
  slots : ∀ n, slot n = checked b.final (slot n)
  sections : ∀ i, i < b.mid.length → answer b.mid home i = answer b.final home i

theorem Binding.answers (b : Binding) (home : Id → Option Id) (i : Nat) (hi : i < b.mid.length) :
    answer b.mid home i = answer b.final home i := by
  have h := List.getElem?_eq_getElem hi
  unfold answer
  rw [b.stable i _ h,h]

theorem Binding.agree (b : Binding) (slot : Nat → Option Nat) (home : Id → Option Id)
    (valid : ∀ n i, slot n = some i → i < b.mid.length) : Agree b slot home := by
  constructor
  · intro n
    cases h : slot n with
    | none => rfl
    | some i =>
      have row := b.stable i _ (List.getElem?_eq_getElem (valid n i h))
      have lt : i < b.final.length := by
        apply Nat.lt_of_not_ge
        intro no
        rw [List.getElem?_eq_none no] at row
        cases row
      simp [checked,Option.filter,lt]
  · exact b.answers home

#print axioms guard_of_allowed
#print axioms Assignment.stays
#print axioms Binding.stable
#print axioms Binding.agree
end DriverMarks
