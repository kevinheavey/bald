import DynLayoutMir

/-!
Induction for build_requirements after provider lookup. A key consists of
the provider identity and the exact version bytes. The value abstracts
the index from seen and the flags in the provider's auxiliary vector at
the offset stored with that index. Both maps start empty.
-/
namespace Relr.Dynamic.Layout

abbrev Key := Nat × List Nat
abbrev Entry := Nat × Nat

structure Demand where
  key : Key
  weak : Bool

structure State where
  next : Nat
  rows : Key → Option Entry

def start (definitions : Nat) : State := ⟨Mir.first definitions, fun _ => none⟩

def assign (t : State) (d : Demand) :=
  Mir.intern t.next (t.rows d.key) d.weak

def insert (t : State) (d : Demand) : State :=
  let (index,flags,next) := assign t d
  ⟨next,fun k => if k = d.key then some (index,flags) else t.rows k⟩

def run (count : Nat) (ds : List Demand) := ds.foldl insert (start count)

structure Valid (count : Nat) (t : State) : Prop where
  lower : count + 2 ≤ t.next
  range : ∀ k e, t.rows k = some e → count + 2 ≤ e.1 ∧ e.1 < t.next
  unique : ∀ k e l f, t.rows k = some e → t.rows l = some f → e.1 = f.1 → k = l
  dense : ∀ i, count + 2 ≤ i → i < t.next → ∃ k e, t.rows k = some e ∧ e.1 = i

private theorem stays {t : State} {k : Key} {e : Entry}
    (h : t.rows k = some e) (d : Demand) :
    ∃ f, (insert t d).rows k = some f ∧ f.1 = e.1 := by
  by_cases eq : k = d.key
  · subst k; simp [insert,assign,Mir.intern,h]
  · simp [insert,eq,h]

private theorem step {count : Nat} {t : State} (v : Valid count t) (d : Demand) :
    Valid count (insert t d) := by
  have lo := v.lower
  have moved : t.next ≤ (insert t d).next ∧
      ((insert t d).next = t.next ∨
        ((insert t d).next = t.next + 1 ∧ (assign t d).1 = t.next)) := by
    cases h : t.rows d.key <;> simp [insert,assign,Mir.intern,h]
  have new : (insert t d).rows d.key = some ((assign t d).1,(assign t d).2.1) := by
    simp [insert]
  have source (k : Key) (e : Entry) (h : (insert t d).rows k = some e) :
      (∃ f, t.rows k = some f ∧ f.1 = e.1) ∨ (k = d.key ∧ e.1 = t.next) := by
    by_cases eq : k = d.key
    · subst k
      rw [new] at h
      cases h
      cases r : t.rows d.key <;> simp [assign,Mir.intern,r]
    · simp [insert,eq] at h
      exact .inl ⟨e,h,rfl⟩
  constructor
  · exact Nat.le_trans lo moved.1
  · intro k e h
    by_cases eq : k = d.key
    · subst k
      rw [new] at h
      cases h
      cases r : t.rows d.key with
      | none => simp [insert,assign,Mir.intern,r,lo]
      | some f => simpa [insert,assign,Mir.intern,r] using v.range _ _ r
    · simp [insert,eq] at h
      have := v.range k e h
      omega
  · intro k e l f a b same
    rcases source k e a with ⟨u,hu,eu⟩ | ⟨hk,ek⟩ <;>
      rcases source l f b with ⟨w,hw,ew⟩ | ⟨hl,el⟩
    · exact v.unique k u l w hu hw (by omega)
    · have := v.range _ _ hu; omega
    · have := v.range _ _ hw; omega
    · exact hk.trans hl.symm
  · intro i left right
    by_cases prior : i < t.next
    · obtain ⟨k,e,h,same⟩ := v.dense i left prior
      obtain ⟨f,hf,ef⟩ := stays h d
      exact ⟨k,f,hf,ef.trans same⟩
    · exact ⟨d.key,_,new,by omega⟩

private theorem byLast {motive : List Demand → Prop} (ds : List Demand)
    (nil : motive []) (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x])) : motive ds := by
  rw [← List.reverse_reverse ds]
  generalize ds.reverse = xs
  induction xs with
  | nil => exact nil
  | cons x xs ih => rw [List.reverse_cons]; exact append_singleton _ _ ih

theorem indices (count : Nat) (ds : List Demand) : Valid count (run count ds) := by
  induction ds using byLast with
  | nil =>
    simp only [run,List.foldl_nil,start,Mir.first]
    constructor <;> simp <;> intros <;> omega
  | append_singleton ds d ih =>
    simpa [run] using step ih d

/-- The running weak bit means all occurrences of this provider and
version have been weak. A later weak import cannot undo a strong one. -/
def strength (ds : List Demand) (k : Key) :=
  ds.all (fun d => d.key != k || d.weak)

theorem requirements (count : Nat) (ds : List Demand) (k : Key) :
    ((run count ds).rows k).map Prod.snd =
      if k ∈ ds.map Demand.key then some (if strength ds k then 2 else 0) else none := by
  induction ds using byLast with
  | nil => simp [run,start]
  | append_singleton ds d ih =>
    have more : run count (ds ++ [d]) = insert (run count ds) d := by simp [run]
    rw [more]
    by_cases same : k = d.key
    · subst k
      cases old : (run count ds).rows d.key with
      | none =>
        by_cases m : d.key ∈ ds.map Demand.key
        · simp [old,m] at ih
        · have weak : strength ds d.key := by
            simp only [strength,List.all_eq_true,Bool.or_eq_true,bne_iff_ne]
            exact fun x hx => .inl (fun e => m (List.mem_map.mpr ⟨x,hx,e⟩))
          cases w : d.weak <;> simp [insert,assign,Mir.intern,old,strength,List.all_append,w,
            show ds.all _ = true from weak]
      | some f =>
        by_cases m : d.key ∈ ds.map Demand.key
        · simp [old,m] at ih
          cases w : d.weak <;> simp [insert,assign,Mir.intern,old,ih,strength,List.all_append,w]
        · simp [old,m] at ih
    · simp only [insert, if_neg same, List.map_append, List.mem_append, List.map_singleton,
        List.mem_singleton, same, or_false, ih]
      simpa [strength,List.all_append,Ne.symm same] using ih

/-- Later uses can change strength, but never renumber a previous key. -/
theorem never_renumber (count : Nat) (prefixes suffixes : List Demand) (k : Key) (e : Entry)
    (found : (run count prefixes).rows k = some e) :
    ∃ f, (run count (prefixes ++ suffixes)).rows k = some f ∧ f.1 = e.1 := by
  induction suffixes using byLast with
  | nil => exact ⟨e,by simpa using found,rfl⟩
  | append_singleton ds d ih =>
    obtain ⟨f,hf,fe⟩ := ih
    obtain ⟨g,hg,gf⟩ := stays hf d
    exact ⟨g,by simpa [run] using hg,gf.trans fe⟩

/-- Every first use takes the next unused index, even when viewed at
the end of an arbitrary longer run. -/
theorem first_use (count : Nat) (before after : List Demand) (d : Demand)
    (fresh : d.key ∉ before.map Demand.key) :
    ∃ f, (run count (before ++ d::after)).rows d.key = some f ∧
      f.1 = (run count before).next := by
  have empty := requirements count before d.key
  simp [fresh] at empty
  have here : (run count (before ++ [d])).rows d.key =
      some ((run count before).next, if d.weak then 2 else 0) := by
    rw [show run count (before ++ [d]) = insert (run count before) d from by simp [run]]
    simp [insert,assign,Mir.intern,empty]
  simpa using never_renumber count _ after _ _ here

/-- The number of slots counted by the HashSet preflight agrees with
the next index of the ordered pass, for any set enumeration order. -/
theorem preflight (count : Nat) (ds : List Demand) (ks : List Key)
    (unique : ks.Nodup) (covers : ∀ k, k ∈ ks ↔ k ∈ ds.map Demand.key) :
    (run count ds).next = count + 2 + ks.length := by
  induction ds using byLast generalizing ks with
  | nil =>
    cases ks with
    | nil => simp [run,start,Mir.first,Nat.add_comm]
    | cons k ks => have impossible := covers k; simp at impossible
  | append_singleton ds d ih =>
    have hd : d.key ∈ ks := (covers _).mpr (by simp)
    have here := requirements count ds d.key
    rw [show run count (ds ++ [d]) = insert (run count ds) d by simp [run]]
    by_cases seen : d.key ∈ ds.map Demand.key
    · have prev := ih ks unique (by
        intro k
        rw [covers]
        simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton]
        exact ⟨fun h => h.elim id (fun e => e.symm ▸ seen), Or.inl⟩)
      cases h : (run count ds).rows d.key with
      | none => simp [h,seen] at here
      | some e => simp [insert,assign,Mir.intern,h,prev]
    · have prev := ih (ks.erase d.key) (unique.erase _) (by
        intro k
        by_cases same : k = d.key
        · subst k
          simp [seen,unique.not_mem_erase]
        · rw [List.mem_erase_of_ne same,covers]
          simp [same])
      rw [List.length_erase_of_mem hd] at prev
      have pos := List.length_pos.mpr (show ks ≠ [] from by rintro rfl; contradiction)
      simp [seen] at here
      simp [insert,assign,Mir.intern,here]
      omega

theorem bounds (count : Nat) (ds : List Demand) (fit : Mir.fits (run count ds).next)
    (k : Key) (e : Entry) (found : (run count ds).rows k = some e) :
    e.1 < 32768 ∧ ∀ i < count, Mir.node i < e.1 := by
  have := (indices count ds).range _ _ found
  simp [Mir.fits] at fit
  simp [Mir.node]
  constructor
  · omega
  intro i hi
  omega

theorem explicit_wins (i : Nat) (script : Option Nat) (defaultAlias : Bool) :
    Mir.explicitIndex false defaultAlias (some i) script =
      if defaultAlias then i else i ||| 32768 := by
  cases defaultAlias <;> rfl

theorem base_hidden (lookup script : Option Nat) :
    Mir.explicitIndex true false lookup script = 32769 := by rfl

theorem missing (script : Option Nat) (defaultAlias : Bool) :
    Mir.explicitIndex false defaultAlias none script = script.getD 1 := by
  cases script <;> rfl

theorem import_policy (lld strong : Bool) :
    Mir.weakImport lld strong ↔ lld = true ∧ strong = false := by
  cases lld <;> cases strong <;> decide

end Relr.Dynamic.Layout
