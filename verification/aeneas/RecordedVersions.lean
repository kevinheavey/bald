import WantedVersions
import SystemLinkVersionChains

/-! The condition "records of versions" of `TablesClaim` for the tables of one link: each version number has a record, and only a symbol that the file defines has one of
the file's own versions. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open LoadedVersions (Solid)
open SymbolVersions (Asks Versioned)
open DefinedVersions (Defined Named)
open SystemLink (letters)
open SystemLink.Stages (Wanted Rows LoadedTables)
open SystemLink.VersionBytes (Table room space)
open Relr.Dynamic (Writer.needs Writer.defs)
namespace RecordedVersions
variable {σ : Type} [Foreign σ] [Calls σ]

/-- One condition of a list in which each has its own name. -/
theorem holds_at {l : List (String × Bool)} (apart : (l.map (·.1)).Nodup) {name_ : String} {b : Bool} {i : Nat} (at_ : l[i]? = some (name_,b)) (mem : (name_,true) ∈ l) :
    b = true := by
  obtain ⟨j,at_j⟩ := List.mem_iff_getElem?.1 mem
  have one : (l.map (·.1))[i]? = some name_ := by simp [at_]
  have two : (l.map (·.1))[j]? = some name_ := by simp [at_j]
  obtain rfl := (List.nodup_iff_getElem?_ne_getElem?.1 apart |> fun h => by
    by_contra no
    rcases Nat.lt_or_gt_of_ne no with lt | lt
    · exact h i j lt (List.getElem?_eq_some_iff.1 two).1 (one.trans two.symm)
    · exact h j i lt (List.getElem?_eq_some_iff.1 one).1 (two.trans one.symm) : i = j)
  exact congrArg Prod.snd (Option.some.inj (at_.symm.trans at_j))

variable {w : Wanted} {q : Rows} {t : LoadedTables}

theorem parts_apart : ((w.parts q t).map (·.1)).Nodup := by simp [Wanted.parts]
theorem limits_apart : (w.limits.map (·.1)).Nodup := by simp [Wanted.limits]

/-- A file with packed relocations that needs glibc asks for the version of glibc that knows them, since the command had to ask for it. -/
theorem packed (limit : ("packed relocations",true) ∈ w.limits) (needed : ("needed versions",true) ∈ w.parts q t)
    (libraries : ("needed libraries",true) ∈ w.parts q t) (places : ("places of other tables",true) ∈ w.parts q t) :
    (t.tag 36).isNone = true ∨ some (letters "libc.so.6") ∉ t.strings 1 ∨ ∃ i, (i,letters "libc.so.6",letters "GLIBC_ABI_DT_RELR") ∈ t.view.versions := by
  have limit := holds_at limits_apart (i := 5) rfl limit
  have needed := holds_at parts_apart (i := 6) rfl needed
  have libraries := holds_at parts_apart (i := 9) rfl libraries
  have places := holds_at parts_apart (i := 16) rfl places
  have tag_ : t.tag 36 = w.settings.lookup 36 := by
    simp only [Bool.and_eq_true,List.all_eq_true,beq_iff_eq] at places
    exact places.1 36 (by decide)
  have strings_ : t.strings 1 = w.needed.map some := beq_iff_eq.1 libraries
  rw [tag_,strings_]
  simp only [Bool.or_eq_true,Bool.not_eq_true',List.contains_iff_mem] at limit
  rcases limit with (none_ | other) | asked
  · exact .inl none_
  · refine .inr (.inl ?_)
    simpa [List.contains_iff_mem] using other
  · refine .inr (.inr ?_)
    simp only [Bool.and_eq_true,List.all_eq_true,List.any_eq_true,beq_iff_eq,Std.HashSet.mem_toList,Std.HashSet.mem_ofList] at needed
    obtain ⟨⟨i,v⟩,mem,rfl⟩ := needed.1.2 _ (List.contains_iff_mem.2 asked)
    exact ⟨i,mem⟩

variable {table own_table : List Std.U8} {dsos : Slice (bald_dynamic.SharedObject (σ := σ))} {s : symbols.Symbols (σ := σ)} {inputs : versions.RequirementInputs}
  {out : versions.Requirements} {script : Option (bald_version_script.VersionScript (σ := σ))} {base : Slice Std.U8} {explicit : DefinedVersions.Versions} {undeclared : Bool}

/-- The condition for a file with the tables of one link. The rows have to say which symbols the file defines (`placed`). -/
theorem recorded (is : Versioned table dsos s inputs out) (own : Defined script base explicit undeclared own_table s.definitions)
    (loaded : WantedVersions.Loaded dsos.val s inputs table out t.view.versions t.view.optional) (owned : LoadedVersions.Owned t.view.own s.definitions.records.val own_table)
    (solid : ∀ a, Asks dsos.val s inputs a → Solid a.2) (plain : ∀ text, Named script explicit undeclared text → Solid text) (ties : ∀ p ∈ explicit.entries, 0#u8 ∉ p.2.1.val)
    {rows : List SystemLink.SymbolRows.Row} {names : Nat → Option (List Nat)} (h : SystemLink.SymbolRows.Stored t rows names (out.symbols.val.map (·.val)))
    (count : q.count = rows.length) (small : ∀ r ∈ rows, r.Small) (named : ∀ r ∈ rows, (names r.name).isSome)
    (placed : ∀ (j : Nat) g r, inputs.dynsyms.val[j]? = some g → ProvidedVersions.Defines s g → rows[j+1]? = some r → r.place ≠ 0)
    (empty : ∀ r, rows[0]? = some r → r.info/16 = 0) {records : List bald_layout_types.VerDef}
    (needs_ : Table t 0x6ffffffe 0x6fffffff (out.needed.val.map LoadedVersions.need).length (Writer.needs (out.needed.val.map LoadedVersions.need)))
    (defs_ : Table t 0x6ffffffc 0x6ffffffd (records.map LoadedVersions.definition).length (Writer.defs (records.map LoadedVersions.definition)))
    (few : ∀ v ∈ out.needed.val, v.auxes.val.length < 2^16) (parents : ∀ v ∈ records, v.parent_name_offsets.val.length + 1 < 2^16)
    (needs_small : room (out.needed.val.map LoadedVersions.need) < 2^32) (defs_small : space (records.map LoadedVersions.definition) < 2^32)
    (limit : ("packed relocations",true) ∈ w.limits) (needed : ("needed versions",true) ∈ w.parts q t)
    (libraries : ("needed libraries",true) ∈ w.parts q t) (places : ("places of other tables",true) ∈ w.parts q t) : ("records of versions",true) ∈ w.parts q t := by
  refine SystemLink.VersionBytes.records_right h w q count small named (by simp; intro n _; exact n.hBounds)
    (SystemLink.VersionBytes.needs_right h.layout needs_ ?_ needs_small) (SystemLink.VersionBytes.defs_right h.layout defs_ ?_ defs_small) ?_ (packed limit needed libraries places) empty
  · intro v mem
    obtain ⟨x,here,rfl⟩ := List.mem_map.1 mem
    exact ⟨by simpa [LoadedVersions.need] using (is.only_ x here).1,by simpa [LoadedVersions.need] using few x here⟩
  · intro v mem
    obtain ⟨x,here,rfl⟩ := List.mem_map.1 mem
    simpa [LoadedVersions.definition] using parents x here
  · intro i n r at_ row
    rw [List.getElem?_map,Option.map_eq_some_iff] at at_
    obtain ⟨n,at_,rfl⟩ := at_
    refine (WantedVersions.numbers_recorded is own loaded owned solid plain ties at_).imp id (.imp id fun ⟨here,j,g,i_,at_g,defines⟩ => ⟨here,?_⟩)
    subst i_
    exact placed j g r at_g defines row

#print axioms packed
#print axioms recorded
end RecordedVersions
