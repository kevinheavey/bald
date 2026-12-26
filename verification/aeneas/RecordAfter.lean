import RecordPlaces
import RecordValues

/-! **What the reader of the cache finds after the writes of a plan**, value by value ([RecordValues](RecordValues.lean)). -/
open Aeneas Aeneas.Std Result
namespace RecordAfter
open CacheImage CacheFields CacheWrites CacheBytes PatchRows PatchTables RecordValues RecordPlaces RecordRepairs
open bald_input_cache_fingerprint bald_input_cache_fingerprint.bald_input_cache_types.patch_header
open PatchPlan PatchSaved
set_option linter.unusedSimpArgs false

/-- The row of a section in a table with rows of `n` bytes. -/
def rowAt (has : Std.U8 → Bool) (n base : Nat) (flags : Bytes) (s : Nat) : Option Nat := ((places has flags 0)[s]?.join).map fun m => base + n * (m - 1)

/-- The places of the tables `t`. -/
def placesOf (t : Tables) : Places where
  hash := rowAt hashed 8 t.hashesAt t.flags
  windows := rowAt windowed 8 t.windowsAt t.flags
  size := rowAt sized 4 t.sizesAt t.flags
  symbol k := if k < t.symbols.length then some (t.symbolsAt + 4 * k) else none

/-- What the reader makes of them (`View`). -/
def valuesOf (t : Tables) : Values where
  hash := ((spread hashed 0#u64 t.flags t.hashes)[·]?)
  windows := ((spread windowed 0#u64 t.flags t.windows)[·]?)
  size := ((spread sized 0#u32 t.flags t.sizes)[·]?)
  symbol := (t.symbols[·]?)

/-- Two sets of values that agree wherever the record has a place for one. -/
structure Agrees (p : Places) (a b : Values) : Prop where
  hash : ∀ {k o}, p.hash k = some o → a.hash k = b.hash k
  windows : ∀ {k o}, p.windows k = some o → a.windows k = b.windows k
  size : ∀ {k o}, p.size k = some o → a.size k = b.size k
  symbol : ∀ {k o}, p.symbol k = some o → a.symbol k = b.symbol k

/-- The tables have a row for each section that needs one. -/
structure Rowed (t : Tables) : Prop where
  sizes : t.sizes.length = t.flags.countP sized
  hashes : t.hashes.length = t.flags.countP hashed
  windows : t.windows.length = t.flags.countP windowed

section rows
variable {A : Type} {has : Std.U8 → Bool} {zero : A} {flags : Bytes} {n base : Nat} {old new : List A} {enc : A → Bytes} {ws : List Write} {value : Nat → Option A}

/-- From sections to rows. -/
private theorem rows_renewed (lo : old.length = flags.countP has) (ln : new.length = flags.countP has)
    (renews : ∀ {s o a b}, rowAt has n base flags s = some o → (spread has zero flags old)[s]? = some a → value s = some b → a = b ∨ (0 + o,enc b) ∈ ws)
    (agrees : ∀ {s o}, rowAt has n base flags s = some o → value s = (spread has zero flags new)[s]?) :
    ∀ (k : Nat) a b, old[k]? = some a → new[k]? = some b → a = b ∨ (base + n * k,enc b) ∈ ws := by
  intro k a b was now
  obtain ⟨s,place,b_⟩ := row_section has zero flags new 0 k b ln now
  obtain ⟨k',e,_,all⟩ := section_row (A := A) has zero flags 0 s _ place
  obtain rfl : k' = k := by omega
  have row : rowAt has n base flags s = some (base + n * k') := by simp [rowAt,place]
  have a_ : (spread has zero flags old)[s]? = some a := by rw [all old lo]; exact was
  have := renews row a_ (by rw [agrees row]; exact b_)
  rwa [Nat.zero_add] at this

private theorem row_field (ln : new.length = flags.countP has) (agrees : ∀ {s o}, rowAt has n base flags s = some o → value s = (spread has zero flags new)[s]?)
    {s o v} (place : rowAt has n base flags s = some o) (is : value s = some v) : ∃ k, new[k]? = some v ∧ o = base + n * k := by
  have at_ := agrees place
  obtain ⟨m,pm,rfl⟩ := Option.map_eq_some_iff.mp place
  obtain ⟨k,rfl,_,all⟩ := section_row (A := A) has zero flags 0 s m (Option.join_eq_some_iff.mp pm)
  exact ⟨k,by rw [← all new ln,← at_]; exact is,by simp⟩
end rows

/-- **The writes of a plan are writes of rows**, and renew each one that changed. -/
theorem rows {t n : Tables} (alike : Alike t n) (rowed : Rowed t) {new : Values} (agrees : Agrees (placesOf t) new (valuesOf n)) {ws r : List Write}
    (renews : Renews (placesOf t) (valuesOf t) new 0 ws) (puts : ∀ w ∈ ws, Puts (placesOf t) new 0 w ∨ w ∈ r) : Renewed t n ws ∧ ∀ w ∈ ws, Field t n r w := by
  have hs : n.sizes.length = t.flags.countP sized := by rw [alike.sizes,rowed.sizes]
  have hh : n.hashes.length = t.flags.countP hashed := by rw [alike.hashes,rowed.hashes]
  have hw : n.windows.length = t.flags.countP windowed := by rw [alike.windows,rowed.windows]
  have az : ∀ {s o}, rowAt sized 4 t.sizesAt t.flags s = some o → new.size s = (spread sized 0#u32 t.flags n.sizes)[s]? := fun h => by
    simpa only [valuesOf,alike.flags] using agrees.size h
  have ah : ∀ {s o}, rowAt hashed 8 t.hashesAt t.flags s = some o → new.hash s = (spread hashed 0#u64 t.flags n.hashes)[s]? := fun h => by
    simpa only [valuesOf,alike.flags] using agrees.hash h
  have aw : ∀ {s o}, rowAt windowed 8 t.windowsAt t.flags s = some o → new.windows s = (spread windowed 0#u64 t.flags n.windows)[s]? := fun h => by
    simpa only [valuesOf,alike.flags] using agrees.windows h
  refine ⟨⟨rows_renewed (enc := le32) rowed.sizes hs renews.size az,rows_renewed (enc := le64) rowed.hashes hh renews.hash ah,
    rows_renewed (enc := le64) rowed.windows hw renews.windows aw,fun k a b was now => ?_⟩,fun w m => ?_⟩
  · have lt := (List.getElem?_eq_some_iff.mp was).1
    have place : (placesOf t).symbol k = some (t.symbolsAt + 4 * k) := by simp [placesOf,lt]
    have := renews.symbol place was (by rw [agrees.symbol place]; exact now)
    rwa [Nat.zero_add] at this
  · rcases puts w m with h | h
    · cases h with
      | hash place value => obtain ⟨k,at_,rfl⟩ := row_field hh ah place value; rw [Nat.zero_add]; exact .hash k _ at_
      | windows place value => obtain ⟨k,at_,rfl⟩ := row_field hw aw place value; rw [Nat.zero_add]; exact .window k _ at_
      | size place value => obtain ⟨k,at_,rfl⟩ := row_field hs az place value; rw [Nat.zero_add]; exact .size k _ at_
      | @symbol k o v place value =>
        have e := agrees.symbol place
        obtain ⟨lt,rfl⟩ : k < t.symbols.length ∧ t.symbolsAt + 4 * k = o := by simpa [placesOf] using place
        rw [Nat.zero_add]; exact .symbol k _ (e.symm.trans value)
    · exact .record w h

/-- The part of the cache file that holds the record, from `blob` on, gets the writes that are inside of it. -/
theorem inside_file {len blob : Nat} {local_ : List Write} : ∀ {ws : List Write} {file : Bytes}, blob + len ≤ file.length →
    (∀ w ∈ ws, w.1 + w.2.length ≤ file.length) → (∀ w ∈ ws, blob ≤ w.1 ∧ w.1 + w.2.length ≤ blob + len ∨ w.1 + w.2.length ≤ blob ∨ blob + len ≤ w.1) →
    local_ = ws.filterMap (fun w => if blob ≤ w.1 ∧ w.1 + w.2.length ≤ blob + len then some (w.1 - blob,w.2) else none) →
    part (FieldRepairs.written file ws) blob len = FieldRepairs.written (part file blob len) local_ := by
  intro ws
  induction ws generalizing local_ with
  | nil => intro file _ _ _ e; subst e; rfl
  | cons w ws ih =>
    intro file size room sides e
    have fits := room w List.mem_cons_self
    have l : (put file w.1 w.2).length = file.length := put_length _ _ _
    have next := ih (file := put file w.1 w.2) (by rw [l]; exact size) (fun v m => by rw [l]; exact room v (List.mem_cons_of_mem _ m)) (fun v m => sides v (List.mem_cons_of_mem _ m)) rfl
    change part (FieldRepairs.written (put file w.1 w.2) ws) blob len = _
    rw [next,e,List.filterMap_cons]
    have pl : (part file blob len).length = len := part_length _ _ _ size
    by_cases here : blob ≤ w.1 ∧ w.1 + w.2.length ≤ blob + len
    · rw [ite_eq_left here]
      change _ = FieldRepairs.written (put (part file blob len) (w.1 - blob) w.2) _
      congr 1
      apply List.ext_getElem?
      intro i
      rw [put_get _ _ _ (by rw [pl]; omega)]
      simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get _ _ _ fits]
      by_cases lt : i < len
      · simp only [lt,ite_true]
        by_cases a : w.1 ≤ blob + i ∧ blob + i < w.1 + w.2.length
        · rw [ite_eq_left a,ite_eq_left (by omega)]; congr 1; omega
        · rw [ite_eq_right a,ite_eq_right (by omega)]
      · simp only [lt,ite_false]; rw [ite_eq_right (by omega)]
    · rw [ite_eq_right here]
      dsimp only
      congr 1
      have out := (sides w List.mem_cons_self).resolve_left here
      apply List.ext_getElem?
      intro i
      simp only [part,Stub.field,List.getElem?_take,List.getElem?_drop,put_get _ _ _ fits]
      by_cases lt : i < len
      · simp only [lt,ite_true]; rw [ite_eq_right (by omega)]
      · simp only [lt,ite_false]

variable {σ : Type} [Foreign σ] [Calls σ]

/-- **After a patch, the reader finds the new values**: `n` are the old tables of the record of `i`, but with the values `new` wherever the record has a place for one, and
the reader gives `n` behind the old header. `r` are the writes of relocation records, which are behind the tables. -/
theorem record_after {i : Input σ} {p : PatchBlobPlan (σ := σ)} (made : PatchBlobPlan.new i = ok (some p)) (native : i.fingerprint.arch ≠ .Riscv64)
    (inside : ∀ j ∈ i.jobs.val, (j.section : Std.U32).val < (secs i).length) {d e : Slice Std.U8} (holds : Holds i p.header d.val) {n : Tables} {new : Values} {r ws : List Write}
    (alike : Alike (tablesOf i) n) (agrees : Agrees (placesOf (tablesOf i)) new (valuesOf n)) (behind : Behind (tablesOf i) r) (records : ∀ w ∈ r, w.1 + w.2.length ≤ proofsAt i)
    (renews : Renews (placesOf (tablesOf i)) (valuesOf (tablesOf i)) new 0 ws) (puts : ∀ w ∈ ws, Puts (placesOf (tablesOf i)) new 0 w ∨ w ∈ r)
    (after : e.val = FieldRepairs.written d.val ws) :
    ∃ v, decode_patch_blob (σ := σ) e = ok (some v) ∧ View p.header n v ∧ v.blob.val = e.val.take (proofsAt i) := by
  obtain ⟨_,plan⟩ := PatchPlan.planned made
  have f := PatchBack.fits plan.heads inside
  obtain ⟨renewed,fields⟩ := rows alike ⟨f.sizes,f.hashes,f.windows⟩ agrees renews puts
  obtain ⟨v,run,view,blob,_⟩ := patched_record made native inside holds alike behind records fields renewed after
  exact ⟨v,run,view,blob⟩

private theorem place_counts (has : Std.U8 → Bool) : ∀ (fs : Bytes) (n k : Nat) f, fs[k]? = some f → (places has fs n)[k]? = some (if has f then some (n + (fs.take k).countP has + 1) else none)
  | [], n, k, f, h => by simp at h
  | g :: fs, n, k, f, h => by
    cases k with
    | zero => obtain rfl : g = f := by simpa using h
              unfold places; split <;> simp_all
    | succ k =>
      have h : fs[k]? = some f := by simpa using h
      unfold places
      by_cases yes : has g = true
      · rw [ite_eq_left yes,List.getElem?_cons_succ,place_counts has fs (n+1) k f h,List.take_succ_cons,List.countP_cons_of_pos yes]
        congr 2; congr 1; omega
      · rw [ite_eq_right yes,List.getElem?_cons_succ,place_counts has fs n k f h,List.take_succ_cons,List.countP_cons_of_neg yes]

/-- **These are the places that the reader names**: the sizes of sections follow each other, and the other places are those of `hash_places` and `symbol_place`. -/
theorem places_read {h : PatchBlobHeader} {t : Tables} {v : PatchBlobView} (view : View h t v) (rowed : Rowed t) (room : t.stop ≤ Std.Usize.max) :
    (∀ s : bald_input_types.SectionId, (s : Std.U32).val < t.flags.length → ∃ f, PatchBlobView.hash_field_offsets v s = ok (some f) ∧
      (placesOf t).hash (s : Std.U32).val = f.section.map (·.val) ∧ (placesOf t).windows (s : Std.U32).val = f.relocation_window.map (·.val)) ∧
    (∃ first, PatchBlobView.section_sizes_offset v = ok first ∧ ∀ (k : Nat) f, t.flags[k]? = some f →
      (placesOf t).size k = if sized f then some (first.val + 4 * (t.flags.take k).countP sized) else none) ∧
    ∀ s : bald_input_types.SymbolId, (s : Std.U32).val < t.symbols.length → ∃ o, PatchBlobView.symbol_size_field_offset v s = ok (some o) ∧ (placesOf t).symbol (s : Std.U32).val = some o.val := by
  refine ⟨fun s lt => ?_,⟨v.sizes_off,rfl,fun k f at_ => ?_⟩,fun s lt => ?_⟩
  · obtain ⟨f,run,a,b⟩ := hash_places view rowed.hashes rowed.windows room s lt
    exact ⟨f,run,a.symm,b.symm⟩
  · change ((places sized t.flags 0)[k]?.join).map _ = _
    rw [place_counts sized t.flags 0 k f at_,view.sizes.2]
    split <;> simp
  · obtain ⟨o,run,ov⟩ := symbol_place view room s lt
    exact ⟨o,run,by simp [placesOf,lt,ov]⟩

#print axioms places_read
#print axioms rows
#print axioms inside_file
#print axioms record_after
end RecordAfter
