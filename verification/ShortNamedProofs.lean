import ShortSupplierProofs

/-! The name and version for which the file asks the loader are those of the definition that a library of the link has. -/
namespace Short
open SystemLink (View Key SharedSymbol)
open SystemLink.Meaning
open CoreLink (letters)

variable {c : Case} {moves : Bool}

namespace Loaded

/-- A requested name has the version that the detailed description reads, with its hash. No linker gives a version one of the numbers 0 and 1, which stand
for none, or one with the mark for hidden versions. -/
theorem requested_version (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {i : Nat} (inside : i < c.places.count) (open_ : (nameRow c.bytes i).place = 0)
    {s : View.Symbol} (at_ : c.view.symbol c.bytes i = some s) : (nameRow c.bytes i).version = s.version.map fun v => (sysvHash v.2,v.2) := by
  have same := linked_versions h.mappable h.read close
  have shape : (nameRow c.bytes i).version = if (nameRow c.bytes i).number < 2 then none else
      ((versions c.bytes).find? (·.number == (nameRow c.bytes i).number)).map (·.version) := rfl
  have read := linked_symbol h.mappable h.read at_
  cases tag6 : tag c.bytes 0x6ffffff0 with
  | none =>
    obtain ⟨_,_,_,number,_,version,_⟩ := read.2 tag6
    rw [shape,number,version]
    cases found : c.view.versions.lookup 0 with
    | none => rfl
    | some e => have := (low _ (lookup_mem found)).1; omega
  | some t =>
    obtain ⟨w,row⟩ := read.1 (by rw [tag6]; rfl)
    -- The number has a record, unless it stands for no version, and then it has no mark.
    unfold Case.versioned at ok
    simp only [Bool.and_eq_true] at ok
    have rows := ok.1.1.1.2
    rw [linked_tag h.read,tag6] at rows
    have here := List.all_eq_true.mp (by simpa only [Option.all_some] using rows) i (List.mem_range.mpr inside)
    obtain ⟨v,stored_,here⟩ := any_some here
    have raw : (nameRow c.bytes i).number = v % 2^15 ∧ (nameRow c.bytes i).hidden = decide (2^15 ≤ v) := by
      unfold nameRow
      simp only [tag6,Option.elim,h.number_at stored_]
      exact ⟨trivial,trivial⟩
    have away : s.defined = false := by
      cases d : s.defined with
      | false => rfl
      | true => exact absurd open_ (row.defined.mp d)
    simp only [at_,Option.any_some,away,Bool.and_false,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at here
    have number := row.number
    have hidden := row.hidden
    rw [raw.1] at number
    rw [raw.2] at hidden
    have marks : 2^15 ≤ v ↔ 2^15 ≤ w := by simpa using hidden
    cases found : c.view.versions.lookup w with
    | some e =>
      obtain ⟨lib,name⟩ := e
      have version : s.version = some (lib,name) := row.version.trans found
      have low := low _ (lookup_mem found)
      rw [(same.asked once row version low.1 low.2).1,version]; rfl
    | none =>
      rw [row.version,found,shape]
      rcases here with small | ⟨some_,small⟩
      · rw [ite_eq_left (by rw [raw.1]; omega)]; rfl
      · have : v % 0x8000 = w := by omega
        rw [this,found] at some_; cases some_

/-- **The file asks for the definition that the library has**: its row has the name and the version of the library's row. -/
theorem requested_library (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {i : Nat} (inside : i < c.places.count) (open_ : (nameRow c.bytes i).place = 0)
    {k : Key} (asks : c.asks i k = true) {l j : Nat} (place : c.place k = .shared l j) {q : NameRow} (same : SameShared q c.link.source.libraries[l]!.symbols[j]!)
    (hashed : ∀ w ∈ q.version, w.1 = sysvHash w.2) :
    (nameRow c.bytes i).name = letters (SystemLink.splitVersion (c.label k)).1 ∧ (nameRow c.bytes i).version = q.version := by
  unfold Case.asks at asks
  simp only [Bool.and_eq_true] at asks
  obtain ⟨s,at_,fits⟩ := any_some asks.2
  simp only [Bool.and_eq_true,beq_iff_eq] at fits
  constructor
  · have := linked_symbol h.mappable h.read at_
    cases tag6 : tag c.bytes 0x6ffffff0 with
    | none => rw [← (this.2 tag6).1]; exact fits.1
    | some _ => obtain ⟨_,row⟩ := this.1 (by rw [tag6]; rfl); rw [← row.name]; exact fits.1
  · rw [h.requested_version ok close once low inside open_ at_,fits.2]
    unfold Case.version
    rw [place]
    dsimp only
    have versions_ := same.version
    generalize c.link.source.libraries[l]!.symbols[j]!.version = u at versions_ ⊢
    cases at_ : q.version with
    | none => rw [at_] at versions_; cases u with | none => rfl | some _ => cases versions_
    | some w =>
      rw [at_] at versions_
      obtain ⟨v,rfl,text⟩ := Option.map_eq_some_iff.mp versions_
      simp only [Option.map_some,Option.some.injEq]
      rw [show letters v = w.2 from text]
      exact Prod.ext (hashed w at_).symm rfl

end Loaded

/-- What the short description expects the loader to look for, if a library of the link has the name. The name has the default visibility, and neither an object
nor the linker defines it. -/
theorem asked_supplied {x : Inputs} {r : Request} {unasked : List Name} {n : Name} (visible : visibility x n = 0) (own : ownDefinition x n = none)
    (linker : purpose (objects x) n = none) (wanted : n ∉ unasked) {o : Object} {q : NameRow} (from_ : supplied x n = some (o,q)) :
    asked x r unasked n = some ((splitName n).1,q.version) := by
  unfold asked
  simp [visible,own,linker,wanted,from_]

namespace Loaded

/-- **The file looks for the name and version that the short description expects.** Neither the script nor an object defines the name `n`, and `cut` says that both
descriptions see the same version in it. -/
theorem asked_same (h : Loaded c moves) (ok : c.versioned = true) (close : Close c.bytes) (once : ((versions c.bytes).map (·.number)).Nodup)
    (low : ∀ e ∈ c.view.versions, 2 ≤ e.1 ∧ e.1 < 2^15) {i : Nat} (inside : i < c.places.count) (open_ : (nameRow c.bytes i).place = 0)
    {k : Key} {n : String} (label : c.label k = n) (asks : c.asks i k = true) (cut : (splitName (letters n)).1 = letters (SystemLink.splitVersion n).1)
    {x : Inputs} {r : Request} {unasked : List Name} (visible : visibility x (letters n) = 0) (own : ownDefinition x (letters n) = none)
    (linker : purpose (objects x) (letters n) = none) (wanted : letters n ∉ unasked)
    {q : SystemLink.Request} {inputs : List SystemLink.Input} {ch : SystemLink.Choosing} {es : List SystemLink.Entered} (chosen : q.Chooses inputs ch es)
    (script : n ∉ q.assigned) (objects_ : ∀ a b lost, SystemLink.Entered.object a b lost ∈ es → ∀ o ∈ (a.summary lost).offers, o.name ≠ n)
    (same : Agree (Answers n q.supplied) (libraries x) (es.filterMap SystemLink.Entered.library?)) (free : n ∉ q.supplied.supplied)
    (hashed : ∀ o ∈ libraries x, ∀ t ∈ o.rows, ∀ w ∈ t.version, w.1 = sysvHash w.2)
    {l j : Nat} (place : c.place k = .shared l j) (owner : ch.owner n = (.shared l j,false)) (libs : c.link.source.libraries = ch.libraries) :
    asked x r unasked (letters n) = some ((nameRow c.bytes i).name,(nameRow c.bytes i).version) := by
  rcases supplied_same chosen script objects_ same free with ⟨_,none_⟩ | ⟨o,lib,t,k',j',_,from_,at_,own_,symbol⟩
  · rw [none_] at owner; cases owner
  · rw [own_] at owner
    cases owner
    have there : c.link.source.libraries[l]! = lib := by rw [libs,getElem!_def,at_]
    have found : t ∈ o.rows ∧ o ∈ libraries x := by
      have shape : supplied x (letters n) = (libraries x).findSome? fun o => (o.row (letters n)).map (o,·) := rfl
      rw [shape] at from_
      obtain ⟨_,o',_,split_,here,_⟩ := List.findSome?_eq_some_iff.mp from_
      obtain ⟨t',row,made⟩ := Option.map_eq_some_iff.mp here
      cases made
      exact ⟨List.mem_of_find?_eq_some row,by rw [split_]; simp⟩
    obtain ⟨name,version⟩ := h.requested_library ok close once low inside open_ asks place (q := t) (by rw [there]; exact symbol) (hashed o found.2 t found.1)
    rw [asked_supplied visible own linker wanted from_,name,version,label,cut]

end Loaded
end Short
