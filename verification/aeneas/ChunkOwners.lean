import ChunkKeys

/-! Which run takes a section. A file has one first run for each output name,
script rule and class of types; GNU ld's default script names some output
sections without regard to the class. `first_run` finds exactly this run, with
or without the hash table. -/
open Aeneas Aeneas.Std Result bald_layout_bin_chunks
namespace ChunkOwners
open ChunkTypes (note nobits progbits merged together)
open ChunkKeys (Rank)
open std.collections.hash.map (HashMap)
set_option linter.unusedSimpArgs false
noncomputable local instance (a b : Rank) : Decidable (a = b) := Classical.propDecidable _

/-- What a section asks: its output name, script rule, flags and type. -/
structure Ask where
  «name» : Slice Std.U8
  rank : Rank
  flags : Std.U64
  kind : Std.U32

/-- GNU ld's default script has a statement for this name, which takes every type. -/
def Plain (look : lookup.ChunkLookup) (key : Slice Std.U8) : Prop :=
  look.default_script = true ∧ bald_layout_section_init.default_statement key = ok true

/-- The run with these flags and this type can hold the section. -/
def Joins (look : lookup.ChunkLookup) (c : Chunk) (q : Ask) : Prop :=
  c.name = q.name ∧ c.rank = q.rank ∧ (Plain look q.name ∨ together look.lld c.first_flags c.sh_type q.flags q.kind = true)

/-! ## Classes -/

theorem together_refl (l : Bool) (f : Std.U64) (t : Std.U32) : together l f t f t = true := by
  cases l <;> simp [together,UScalar.eq_equiv_bv_eq]

private theorem together_iff (l : Bool) (f g : Std.U64) (t u : Std.U32) :
    together l f t g u = true ↔ ChunkKeys.class_ l f t = ChunkKeys.class_ l g u := by
  exact (ChunkKeys.classes_exact l f g t u).symm

theorem together_symm {l : Bool} {f g : Std.U64} {t u : Std.U32} (h : together l f t g u = true) :
    together l g u f t = true := by
  rw [together_iff] at h ⊢
  exact h.symm

theorem together_trans {l : Bool} {f g h : Std.U64} {t u v : Std.U32} (a : together l f t g u = true)
    (b : together l g u h v = true) : together l f t h v = true := by
  rw [together_iff] at a b ⊢
  exact a.trans b

/-- A section that joins a run leaves the class of the run as it is. -/
theorem merged_class {l : Bool} {f g : Std.U64} {t u : Std.U32} (h : together l f t g u = true) :
    together l f (merged l t u) f t = true := by
  cases l
  · simp only [together,Bool.false_eq_true,ite_false,decide_eq_true_eq] at h ⊢
    refine ⟨by simp [UScalar.eq_equiv_bv_eq],?_⟩
    unfold merged
    split_ifs <;> simp_all
  · simp only [together,ite_true,decide_eq_true_eq] at h ⊢
    unfold merged
    by_cases e : t = u
    · simp [e]
    · by_cases n : t = note
      · exact absurd (n.trans (h.mp n).symm) e
      · have kept : (progbits = note ↔ t = note) := ⟨fun h => absurd h (by decide),fun h => absurd h n⟩
        simpa only [e,ite_true,ite_false] using kept

/-! ## The table -/

/-- The entry that a table finds. -/
def seek (m : HashMap (Slice Std.U8 × Std.U64) Std.Usize) (key : Slice Std.U8 × Std.U64) : Option Std.Usize :=
  (m.entries.find? fun e => decide (key = e.1)).map (·.2)

/-- The chunks and the table of one file. -/
structure Ready (look : lookup.ChunkLookup) (cs : List Chunk) : Prop where
  mode : look.default_script = true → look.lld = false
  /-- No two first runs could hold the same section. -/
  apart : ∀ (i j : Nat) (c d : Chunk), cs[i]? = some c → cs[j]? = some d → c.continued = false → d.continued = false →
    Joins look c ⟨d.name,d.rank,d.first_flags,d.sh_type⟩ → i = j
  /-- Before a run that follows another comes the first run of its name. -/
  first : ∀ (i : Nat) (c : Chunk), cs[i]? = some c → ∃ (j : Nat) (d : Chunk), j ≤ i ∧ cs[j]? = some d ∧ d.continued = false ∧ d.name = c.name ∧ d.rank = c.rank
  /-- The table leads to first runs of the right name, rule and class. -/
  leads : ∀ m, look.hashed = some m → ∀ key k i, seek m (key,k) = some i → ∃ (c : Chunk) (f : Std.U64) (t : Std.U32), cs[i.val]? = some c ∧
    c.continued = false ∧ lookup.rank_key c.rank t f look.lld = ok k ∧ Joins look c ⟨key,c.rank,f,t⟩
  /-- It leads to every first run, except where the name alone decides. -/
  covers : ∀ m, look.hashed = some m → ∀ (i : Nat) (c : Chunk) k, cs[i]? = some c → c.continued = false → ¬Plain look c.name →
    lookup.rank_key c.rank c.sh_type c.first_flags look.lld = ok k → (seek m (c.name,k)).map (·.val) = some i

/-- The run is the one for the section. -/
def Owner (look : lookup.ChunkLookup) (cs : List Chunk) (q : Ask) (i : Nat) : Prop :=
  ∃ c : Chunk, cs[i]? = some c ∧ c.continued = false ∧ Joins look c q

/-- There is at most one. -/
theorem owner_unique {look : lookup.ChunkLookup} {cs : List Chunk} {q : Ask} {i j : Nat} (r : Ready look cs)
    (a : Owner look cs q i) (b : Owner look cs q j) : i = j := by
  obtain ⟨c,ci,cf,cn,cr,cc⟩ := a
  obtain ⟨d,dj,df,dn,dr,dc⟩ := b
  refine r.apart i j c d ci dj cf df ⟨cn.trans dn.symm,cr.trans dr.symm,?_⟩
  rcases cc with p | cc
  · exact .inl (by rw [dn]; exact p)
  · rcases dc with p | dc
    · exact .inl (by rw [dn]; exact p)
    · exact .inr (together_trans cc (together_symm dc))

/-! ## The search -/

/-- The name and rule alone decide for a plain name. -/
theorem by_name {look : lookup.ChunkLookup} {cs : List Chunk} (r : Ready look cs) {q : Ask} (plain : Plain look q.name)
    (o : Option Nat) (is : o = cs.findIdx? fun c => decide (c.name = q.name) && decide (c.rank = q.rank)) (i : Nat) :
    o = some i ↔ Owner look cs q i := by
  subst is
  have found (i : Nat) (h : (cs.findIdx? fun c => decide (c.name = q.name) && decide (c.rank = q.rank)) = some i) :
      Owner look cs q i := by
    obtain ⟨lt,is,none_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at is
    have here : cs[i]? = some cs[i] := List.getElem?_eq_getElem lt
    obtain ⟨j,d,le,there,start,dn,dr⟩ := r.first i _ here
    obtain ⟨jt,de⟩ := List.getElem?_eq_some_iff.mp there
    have : j = i := by
      by_contra no
      have := none_ j (by omega)
      rw [de] at this
      simp [dn,dr,is.1,is.2] at this
    subst this
    exact ⟨d,there,start,dn.trans is.1,dr.trans is.2,.inl plain⟩
  constructor
  · exact found i
  · intro own
    cases e : cs.findIdx? fun c => decide (c.name = q.name) && decide (c.rank = q.rank) with
    | none =>
      obtain ⟨c,there,_,cn,cr,_⟩ := own
      have := List.findIdx?_eq_none_iff.mp e c (List.mem_of_getElem? there)
      simp [cn,cr] at this
    | some j => rw [owner_unique r (found j e) own]

/-- The search through the runs finds the owner, if the class has one. -/
theorem by_class {look : lookup.ChunkLookup} {cs : List Chunk} (q : Ask)
    (o : Option Nat) (is : o = cs.findIdx? fun c => decide (c.name = q.name) && !c.continued && decide (c.rank = q.rank) &&
      together look.lld c.first_flags c.sh_type q.flags q.kind) :
    (∀ i, o = some i → Owner look cs q i) ∧ (o = none → ¬Plain look q.name → ∀ i, ¬Owner look cs q i) := by
  subst is
  constructor
  · intro i h
    obtain ⟨lt,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at is
    exact ⟨_,List.getElem?_eq_getElem lt,is.1.1.2,is.1.1.1,is.1.2,.inr is.2⟩
  · rintro h plain i ⟨c,there,start,cn,cr,cc⟩
    have := List.findIdx?_eq_none_iff.mp h c (List.mem_of_getElem? there)
    simp [cn,cr,start,cc.resolve_left plain] at this

/-- So does the table. -/
theorem by_table {look : lookup.ChunkLookup} {cs : List Chunk} (r : Ready look cs) (q : Ask)
    {m : HashMap (Slice Std.U8 × Std.U64) Std.Usize} (table : look.hashed = some m) {k : Std.U64}
    (key : lookup.rank_key q.rank q.kind q.flags look.lld = ok k) :
    (∀ i, seek m (q.name,k) = some i → Owner look cs q i.val) ∧
      (seek m (q.name,k) = none → ¬Plain look q.name → ∀ i, ¬Owner look cs q i) := by
  constructor
  · intro i h
    obtain ⟨c,f,t,there,start,same,cn,_,cc⟩ := r.leads m table _ _ _ h
    obtain ⟨cr,class_⟩ := (ChunkKeys.keys_exact same key).mp rfl
    refine ⟨c,there,start,cn,cr,?_⟩
    rcases cc with p | cc
    · exact .inl p
    · exact .inr (together_trans cc class_)
  · rintro h plain i ⟨c,there,start,cn,cr,cc⟩
    obtain ⟨k',run,_⟩ := ChunkKeys.key_exact c.rank c.sh_type c.first_flags look.lld
    have same := (ChunkKeys.keys_exact run key).mpr ⟨cr,cc.resolve_left plain⟩
    have := r.covers m table i c k' there start (by rw [cn]; exact plain) run
    rw [cn,same,h] at this
    cases this

end ChunkOwners
