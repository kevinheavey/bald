import PlanBuild

/-! **What a patch leaves in the cache.** The next patch rests on it, as this one rested on what the last link recorded. A plan's parts write hashes of the new input
into the cache. Here every hash that the cache has for a section with bytes in the output is the new one after that: a part writes it, or the
old one is equal. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id)
namespace PlanRecord
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The hashes that the parts write, with their places in the cache. -/
def hashes (parts : List PatchSec) : List (Std.Usize × Std.U64) := parts.flatMap fun part =>
  (part.section_hash.map fun h => (h.offset,h.value)).toList ++ (part.window_hash.map fun h => (h.offset,h.value)).toList

/-- The field `o` of the record, which starts at `blob` in the cache and held `old`, holds `new` after the writes. -/
def Current (writes : List (Std.Usize × Std.U64)) (blob o : Std.Usize) (old new : Std.U64) : Prop :=
  old = new ∨ ∃ at_, (at_,new) ∈ writes ∧ at_.val = (blob.val + o.val) % UScalar.size .Usize

omit [Foreign σ] [Calls σ] in
private theorem from_renewed {field : Option Std.Usize} {old new blob write writes o} (h : PlanStep.renewed field old new blob write) (has : field = some o)
    (sub : ∀ w, write = some w → w ∈ writes) : Current writes blob o old new := by
  cases write with
  | none => rcases h with h | h
            · rw [has] at h; cases h
            · exact .inl h
  | some w =>
    obtain ⟨value,o',e,at_⟩ := h
    rw [has] at e; cases e
    exact .inr ⟨w.1,by rw [← value]; exact sub w rfl,at_⟩

/-- Both hashes of a section are current. -/
structure Fresh (pb : Record) (blob : Std.Usize) (writes : List (Std.Usize × Std.U64)) (s : PlanLoop.Step) : Prop where
  hash : ∀ fields o was, bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields) → fields.section = some o →
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash s.i = ok was → Current writes blob o was s.sec.sechash
  windows : ∀ fields o was, bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields) → fields.relocation_window = some o →
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash s.i = ok was → Current writes blob o was s.sec.winhash

/-- A part that renews the hashes of the section makes them current. -/
private theorem from_part {pb : Record} {blob : Std.Usize} {s : PlanLoop.Step} {fields hash_ windows_ part} {parts : List PatchSec} (m : part ∈ parts)
    (has : bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields)) (was : PlanStep.Hashed pb s.i hash_ windows_)
    (renews : PlanStep.Renews fields s.sec blob hash_ windows_ part) : Fresh pb blob (hashes parts) s := by
  have in_ {w} (h : w ∈ (part.section_hash.map fun h => (h.offset,h.value)).toList ++ (part.window_hash.map fun h => (h.offset,h.value)).toList) : w ∈ hashes parts :=
    List.mem_flatMap.mpr ⟨part,m,h⟩
  constructor
  · intro fields' o was' has' e at_
    obtain rfl := Option.some.inj (ok_injective (has.symm.trans has'))
    rw [← was.hash _ at_]
    exact from_renewed renews.hash e fun w h => in_ (List.mem_append_left _ (by simp [h]))
  · intro fields' o was' has' e at_
    obtain rfl := Option.some.inj (ok_injective (has.symm.trans has'))
    rw [← was.windows _ at_]
    exact from_renewed renews.windows e fun w h => in_ (List.mem_append_right _ (by simp [h]))

omit [Foreign σ] [Calls σ] in
private theorem member {A B : Type} {R : A → B → Prop} {xs : List A} {ys : List B} (h : List.Forall₂ R xs ys) {x : A} (m : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨y,my,h⟩ := ih m; exact ⟨y,List.mem_cons_of_mem _ my,h⟩

/-- **The step of a section that gets a part, or is left for later as a table of relocations, leaves its hashes current.** -/
theorem step_fresh {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s)
    (part : s.planned = .Unplaced ∨ s.planned = .Kept ∨ (∃ tail routes, s.planned = .Grown tail routes) ∨ s.defers .Relocations) :
    Fresh pb cached.patch_file_off (hashes f.secs.val) s := by
  obtain ⟨old,seen,kind,was,_,good⟩ := (built.sound k s at_).good
  have ms : s ∈ steps := List.mem_of_getElem? at_
  have own {p} (m : p ∈ s.made) : p ∈ f.secs.val := by
    rw [built.parts]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,ms,m⟩)))
  rcases part with h | h | ⟨tail,routes,h⟩ | h
  · rw [h] at good
    obtain ⟨part,made,_,_,⟨fields,has,renews⟩,_⟩ := good
    exact from_part (own (by rw [made]; simp)) has was.hashed renews
  · rw [h] at good
    obtain ⟨part,_,_,_,_,made,_,_,_,_,_,⟨fields,has,renews⟩,_⟩ := good
    exact from_part (own (by rw [made]; simp)) has was.hashed renews
  · rw [h] at good
    obtain ⟨part,_,_,_,made,_,_,_,_,_,_,_,⟨fields,has,renews⟩,_⟩ := good
    exact from_part (own (by rw [made]; simp)) has was.hashed renews
  · -- The table has a part among those for tables.
    have m : s.i ∈ (steps.filter fun s => s.defers .Relocations).map (·.i) := List.mem_map_of_mem (List.mem_filter.mpr ⟨ms,by simpa using h⟩)
    obtain ⟨p,mp,_,s',sec,fields,named,has_sec,has,renews⟩ : ∃ p ∈ tables, PlanTables.Refreshes pb fp cached.patch_file_off s.i p := member built.tables.1 m
    have sound := built.sound k s at_
    obtain rfl := ok_injective (named.symm.trans sound.named)
    obtain rfl : sec = s.sec := by
      have a := PartialLoop.got _ has_sec
      rw [sound.i,sound.sec] at a
      exact (Option.some.inj a).symm
    refine from_part (hash_ := old.sechash) (windows_ := old.winhash) ?_ has was.hashed (renews _ _)
    rw [built.parts]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mp))

#print axioms step_fresh

end PlanRecord
