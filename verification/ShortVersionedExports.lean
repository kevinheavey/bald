import ShortPresentProofs

/-! From the spelling in a defining object to the version and hidden bit in the hash table. -/
namespace Short
open CoreLink (letters)
open SystemLink (Key)
open SystemLink.Meaning

/-- A default version participates in selection under its base name. The original
spelling still determines the exported version. -/
def exportSpelling (b v : Name) (isDefault : Bool) : Name :=
  versioned b (if isDefault then 64 :: v else v)

theorem split_export {b v : Name} (bare : 64 ∉ b) (clean : 64 ∉ v) (d : Bool) :
    splitName (exportSpelling b v d) = (b,some (v,d)) := by
  have all : ∀ a ∈ b, (a != 64) = true := fun a ma => by simp; rintro rfl; exact bare ma
  unfold splitName exportSpelling versioned
  rw [List.append_assoc,List.takeWhile_append_of_pos all]
  cases d with
  | true => simp
  | false =>
    cases v with
    | nil => simp
    | cons a vs =>
      have ne : a ≠ 64 := fun e => clean (by simp [e])
      simp [ne]

/-- The definition in the raw object and its name after Symbol.plain. -/
structure ExplicitVersion (raw n b v : String) (d : Bool) : Prop where
  parts : raw.splitOn "@" = if d then [b,"",v] else [b,v]
  bytes : letters raw = exportSpelling (letters b) (letters v) d
  bare : 64 ∉ letters b
  clean : 64 ∉ letters v
  named : v.isEmpty = false
  key : n = if d then b else raw

variable {raw n b v : String} {d : Bool} {x : Inputs} {r : Request} {c : Case} {moves : Bool}

theorem ExplicitVersion.base (a : ExplicitVersion raw n b v d) : (splitName (letters n)).1 = letters b := by
  rw [a.key]
  split
  · exact (base_name a.bare []).1
  · rw [a.bytes,split_export a.bare a.clean]

/-- A version script may suppress this definition entirely. If it is offered,
the script cannot replace its explicit version by another one. -/
theorem ExplicitVersion.offer (a : ExplicitVersion raw n b v d) {kind : Nat}
    (own : ownDefinition x (letters n) = some (kind,letters raw)) (shown : (offers x r (letters n)).isSome = true) :
    offers x r (letters n) = some (if letters v = [] then none else some (sysvHash (letters v),letters v),!d) ∧
    (visibility x (letters n) = 0 ∨ visibility x (letters n) = 3) := by
  unfold offers at shown ⊢
  rw [own] at shown ⊢
  split
  · rename_i visible
    rw [ite_eq_left visible] at shown
    refine ⟨?_,visible⟩
    simp only [Option.bind_some,tagged,a.bytes,split_export a.bare a.clean] at shown ⊢
    split
    · rename_i hidden
      rw [ite_eq_left hidden] at shown
      cases shown
    · rfl
  · rename_i closed
    rw [ite_eq_right closed] at shown
    cases shown

theorem Loaded.exported_explicit (h : Loaded c moves) (same : SameVersions c.bytes c.view)
    (once : ((versions c.bytes).map (·.number)).Nodup) {k : Key} {row : Nat}
    (ok : c.exportsName k row = true) (named : ∀ u ∈ c.view.own, u.2 ≠ [])
    {f : Nat} {y : SystemLink.InputSymbol} (def_ : c.link.definition k = some (f,y))
    (a : ExplicitVersion y.name n b v d) (kept : SystemLink.versioned c.plan v = true) {kind : Nat}
    (own : ownDefinition x (letters n) = some (kind,letters y.name))
    (shown : (offers x r (letters n)).isSome = true) (seen : visibility x (letters n) = c.plan.visibility k) :
    let q := nameRow c.bytes row
    q.name = (splitName (letters n)).1 ∧ some (q.version,q.hidden) = offers x r (letters n) ∧
      q.bind = y.binding ∧ q.visibility = visibility x (letters n) ∧ q.place ≠ 0 := by
  obtain ⟨e,_⟩ := h.exported_row ok
  obtain ⟨offer,visible⟩ := a.offer own shown
  have base : (SystemLink.splitVersion y.name).1 = b := by
    unfold SystemLink.splitVersion
    rw [a.parts]
    cases d <;> rfl
  have facts : Loaded.defined c k = (b,y.binding,y.kind,y.size) := by
    unfold Loaded.defined
    rw [def_]; simp only [base]
  have tag : Loaded.exportTag c k = some (v,!d) := by
    have link : c.plan.link.definition k = some (f,y) := def_
    unfold Loaded.exportTag SystemLink.ownVersion
    cases d <;> simp [link,a.parts,kept,a.named,Option.filter]
  refine ⟨?_,?_,?_,?_,e.place⟩
  · rw [e.name,facts,a.base]
  · rw [h.exported_version same once ok named,tag,offer]; rfl
  · rw [e.bind,facts]
  · rw [e.visibility,← seen]
    rcases visible with vis | vis <;> rw [vis]

/-- The completeness witness for a listed versioned definition with ordinary storage.
The address proof also covers TLS. COMMON and indirect functions require separate
storage and resolver evidence in Loaded.presents. -/
theorem Loaded.complete_explicit (h : Loaded c moves) (hash : c.hashed = true) (tags_ : tags c.bytes ≠ [])
    (readable : ∀ i < c.places.count, (c.view.symbol c.bytes i).isSome = true)
    (ok : c.exports = true) (loaded : c.loaded = true) {k : Nat} (listed : k ∈ SystemLink.exported c.options c.link)
    (inside : ∀ j ∈ c.places.row[k]?, j < c.places.count)
    (same : SameVersions c.bytes c.view) (once : ((versions c.bytes).map (·.number)).Nodup)
    (named : ∀ u ∈ c.view.own, u.2 ≠ []) {y : SystemLink.InputSymbol}
    (a : ExplicitVersion y.name n b v d) (kept : SystemLink.versioned c.plan v = true) {kind : Nat}
    (own : ownDefinition x (letters n) = some (kind,letters y.name))
    (shown : (offers x r (letters n)).isSome = true) (seen : visibility x (letters n) = c.plan.visibility k)
    {l : Layout} {common : Nat × Nat → Option Name} {o i : Nat}
    (both : DefinedBoth x c common o i k n y) (ad : Addressed (objects x) l c common)
    (lt : ∀ j, c.exportsName k j = true → (nameRow c.bytes j).value < 2^64)
    (block : ∀ t ∈ c.view.template, t.1 = (template (headers c.bytes)).elim 0 (·.address))
    (flat : ∀ q, (origin_ c q).tls = true → Case.mergeable (origin_ c q) = false ∧ common q = none)
    (direct : c.indirect k = false) (ordinary : y.kind ≠ 10) (real : (objects x)[o]!.symbols[i]!.common = false) :
    ∃ t ∈ tables c.bytes, ∃ j ∈ t (splitName (objects x)[o]!.symbols[i]!.name).1,
      Presents x r c.bytes l o i (nameRow c.bytes j) := by
  obtain ⟨f,def_⟩ := both.row
  apply h.complete_row hash tags_ readable ok loaded listed inside
  intro j _ exported
  have text := h.exported_explicit same once exported named def_ a kept own shown seen
  refine ⟨h.presents both exported ad (lt j exported) text block flat (fun _ => direct) ?_ ?_,by rw [both.name]; exact text.1⟩
  · intro indirect
    exact absurd (both.kind.trans indirect) ordinary
  · dsimp only
    intro yes
    rw [real] at yes
    cases yes

end Short
