import PlanBuild
import SymCommits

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

/-- Section `i` has the number `i`. -/
def Numbered : Prop := ∀ i s, bald_input_types.SectionId.from_usize_unchecked (σ := σ) i = ok s → bald_input_types.SectionId.index s = ok i

/-- **The symbol table and the unwind section** leave their hashes current too, if they changed: the part for all symbols, or the one behind those of the records,
renews them. -/
theorem table_fresh {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (numbered : Numbered (σ := σ)) {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (table : s.defers .Symbols ∨ s.defers .Frames) :
    Fresh pb cached.patch_file_off (hashes f.secs.val) s := by
  have sound := built.sound k s at_
  obtain ⟨old,seen,kind,was,asked,good⟩ := sound.good
  have ms : s ∈ steps := List.mem_of_getElem? at_
  -- The table of the record is this section.
  have here {s' i sec} (is : some s' = some s.id) (index : bald_input_types.SectionId.index s' = ok i)
      (has : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec) : s' = s.id ∧ i = s.i ∧ sec = s.sec := by
    obtain rfl := Option.some.inj is
    obtain rfl := ok_injective (index.symm.trans (numbered _ _ sound.named))
    have a := PartialLoop.got _ has
    rw [sound.i,sound.sec] at a
    exact ⟨rfl,rfl,(Option.some.inj a).symm⟩
  rcases table with h | h
  · rw [show s.planned = .Defer .Symbols from h] at good
    have place : pb.symtab_idx = some s.id := asked.told _ good.2.2
    rcases built.symbols with ⟨_,_,_,b⟩ | ⟨no,_⟩
    · obtain ⟨s',i,sec,fields,hash_,windows_,part,_,_,place',index,has,fields_,was',rfl,_,renews,_⟩ := b.part
      obtain ⟨rfl,rfl,rfl⟩ := here (place'.symm.trans place) index has
      exact from_part (by rw [built.parts]; simp) fields_ was' renews
    · exact absurd h (no s ms)
  · rw [show s.planned = .Defer .Frames from h] at good
    have place : pb.eh_shndx = some s.id := asked.told _ good.2.2
    rcases built.frames with ⟨_,b⟩ | ⟨no,_⟩
    · obtain ⟨s',i,_,sec,fields,hash_,windows_,_,_,last,place',index,_,_,_,has,fields_,was',_,_,rfl,_,renews,_⟩ := b.parts
      obtain ⟨rfl,rfl,rfl⟩ := here (place'.symm.trans place) index has
      exact from_part (by rw [built.parts]; simp) fields_ was' renews
    · exact absurd h (no s ms)

/-- **A section that is left alone** has its old hash, if the cache has one, and in a section that is compared with the output the windows have theirs. Left out: sections
without bytes in the file (the flag), and those whose hash is shared or that reach no output. -/
theorem skipped_same {pb : Record} {fp : PlanBuild.Print} {bytes output windows blob incremental k} {s : PlanLoop.Step}
    (sound : s.Sound pb fp bytes output windows blob incremental k) (alone : s.planned = .Nothing)
    (takes : ∀ old, PlanStep.Recorded pb s.i s.check old → ¬ PlanVerdict.Flag old 128#u8) :
    (s.check = .Hashed → ∀ was, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash s.i = ok was → was = s.sec.sechash) ∧
    (s.check = .Output → ∀ was, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash s.i = ok was → was = s.sec.winhash) ∧
    (s.check = .Hashed ∨ s.check = .Output → ∀ was, pb.sizes.val[s.i.val]? = some was → was.val = s.sec.body.len.val) := by
  obtain ⟨old,seen,kind,was,_,good⟩ := sound.good
  rw [alone] at good
  have hash_ {w} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash s.i = ok w) : w = old.sechash := ok_injective (h.symm.trans was.hash)
  have windows_ {w} (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash s.i = ok w) : w = old.winhash := ok_injective (h.symm.trans was.windows)
  have size_ {w} (h : pb.sizes.val[s.i.val]? = some w) : w = old.size := Option.some.inj (h.symm.trans was.size)
  have check := was.check
  cases good.2 with
  | dropped flag => exact absurd flag (takes old was)
  | elsewhere e =>
    rw [check] at e
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · rw [h] at e; rcases e with e | e <;> cases e
    · rw [h] at e; rcases e with e | e <;> cases e
    · rcases h with h | h <;> rw [h] at e <;> rcases e with e | e <;> cases e
  | hash e size same =>
    refine ⟨fun _ w h => by rw [hash_ h,same],fun h => ?_,fun _ w h => by rw [size_ h]; exact size.symm⟩
    rw [← check,e] at h; cases h
  | output e windowed _ =>
    refine ⟨fun h => ?_,fun _ w h => by rw [windows_ h,windowed.2],fun _ w h => by rw [size_ h]; exact windowed.1.symm⟩
    rw [← check,e] at h; cases h

/-- **Sizes.** A section that gets a new size in the output has it written to the field that `Placed` gives for it. Any other one with bytes in the output kept the recorded size.
For a section without a place in the output, the size may stay the old one. -/
theorem size_current {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (own : s.check = .Hashed ∨ s.check = .Output) (placed : s.planned ≠ .Unplaced)
    (takes : ∀ old, PlanStep.Recorded pb s.i s.check old → ¬ PlanVerdict.Flag old 128#u8) :
    (∀ was, pb.sizes.val[s.i.val]? = some was → was.val = s.sec.body.len.val) ∨
      (⟨s.field,UScalar.cast .U32 s.sec.body.len⟩ : SymbolSizeCommit) ∈ f.symsize_commits.val := by
  have sound := built.sound k s at_
  obtain ⟨old,seen,kind,was,_,good⟩ := sound.good
  have kept (sized : PlanVerdict.Sized old s.sec) : ∀ w, pb.sizes.val[s.i.val]? = some w → w.val = s.sec.body.len.val := fun w h => by
    rw [Option.some.inj (h.symm.trans was.size)]; exact sized.symm
  cases p : s.planned with
  | Nothing => exact .inl ((skipped_same sound p takes).2.2 own)
  | Defer j => rw [p] at good; exact .inl (kept good.2.1)
  | Unplaced => exact absurd p placed
  | Kept => rw [p] at good; obtain ⟨_,_,_,_,_,_,_,windowed,_⟩ := good; exact .inl (kept windowed.1)
  | Grown tail routes =>
    obtain ⟨_,_,_,_,sizes,_⟩ := built.sizes
    refine .inr ?_
    rw [sizes]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨List.mem_of_getElem? at_,by simp [PlanLoop.Step.resized,p]⟩,rfl⟩)

/-- **Symbol sizes.** If the symbol table changed, each symbol has its new size in the cache after the writes. The other writes for sizes are those of sections. -/
theorem symbols_current {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (changed : ∃ s ∈ steps, s.defers .Symbols) :
    (∀ (k : Nat) old new, pb.sym_sizes.val[k]? = some old → fp.sym_sizes.val[k]? = some new →
      old = new ∨ ∃ w ∈ f.symsize_commits.val, ∃ i : Std.Usize, i.val = k ∧ SymCommits.Puts pb cached.patch_file_off i new w) ∧
    ∀ w ∈ f.symsize_commits.val, (∃ s ∈ steps, s.resized = true ∧ w = ⟨s.field,UScalar.cast .U32 s.sec.body.len⟩) ∨
      ∃ i new, fp.sym_sizes.val[i.val]? = some new ∧ SymCommits.Puts pb cached.patch_file_off i new w := by
  obtain ⟨_,more,_,_,sizes,⟨_,v,run,rfl⟩ | ⟨no,_⟩⟩ := built.sizes
  · obtain ⟨all,others⟩ := SymCommits.commits_sound run
    rw [sizes]
    refine ⟨fun k old new was now => ?_,fun w m => ?_⟩
    · rcases all k old new was now with h | ⟨w,m,h⟩
      · exact .inl h
      · exact .inr ⟨w,List.mem_append_right _ m,h⟩
    · rcases List.mem_append.mp m with m | m
      · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
        obtain ⟨ms,r⟩ := List.mem_filter.mp ms
        exact .inl ⟨s,ms,r,rfl⟩
      · obtain ⟨i,_,new,_,now,_,h⟩ := others w m
        exact .inr ⟨i,new,now,h⟩
  · obtain ⟨s,m,h⟩ := changed; exact absurd h (no s m)

/-- **Relocation records of a section with a new size.** Its part has the new records and the place of the old ones in the cache, which take as many bytes. -/
theorem records_current {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (sized : s.resized = true) :
    ∃ part ∈ f.secs.val, ∃ o size slot transplants at_ copy old rela, part.output = some o ∧ o.mode = .Resize size slot transplants at_ copy ∧
      bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s.id = ok (some old) ∧ at_.val = (cached.patch_file_off.val + old.offset.val) % UScalar.size .Usize ∧
      PlanParts.Table bytes s.sec.rela rela ∧ copy.val = rela.val ∧ rela.len = old.bytes.len := by
  obtain ⟨_,_,_,_,_,good⟩ := (built.sound k s at_).good
  cases p : s.planned with
  | Grown tail routes =>
    rw [p] at good
    obtain ⟨part,_,_,_,made,_,_,_,run,out,_⟩ := good
    obtain ⟨_,_,old,rela,_,_,_,_,copy,_,_,_,_,_,has,_,_,_,snap,is,_,placed,copied,len,table⟩ := PlanParts.grown_sound run
    refine ⟨part,?_,_,_,_,_,snap,copy,old,rela,out,by rw [is],has,placed,table,copied,len⟩
    rw [built.parts]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,List.mem_of_getElem? at_,by rw [made]; simp⟩)))
  | _ => simp [PlanLoop.Step.resized,p] at sized

#print axioms step_fresh
#print axioms table_fresh
#print axioms skipped_same
#print axioms size_current
#print axioms symbols_current
#print axioms records_current

end PlanRecord
