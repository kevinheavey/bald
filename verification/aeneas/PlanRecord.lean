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

/-- `from_usize_unchecked` makes the section with the number that it is given. -/
def Numbered (σ : Type) [Foreign σ] [Calls σ] : Prop :=
  ∀ i s, bald_input_types.SectionId.index s = ok i → bald_input_types.SectionId.from_usize_unchecked (σ := σ) i = ok s

private theorem index_of (numbered : Numbered σ) {i s} (low : i.val < 2^32) (h : bald_input_types.SectionId.from_usize_unchecked (σ := σ) i = ok s) :
    bald_input_types.SectionId.index s = ok i := by
  have e : bald_input_types.SectionId.index (UScalar.cast .U32 i) = ok i := by
    unfold bald_input_types.SectionId.index
    refine congrArg ok (UScalar.eq_of_val_eq ?_)
    have a : (UScalar.cast .U32 i : Std.U32).val = i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt low
    change (UScalar.cast .Usize (UScalar.cast .U32 i : Std.U32)).val = i.val
    rw [Std.U32.cast_Usize_val_eq,a]
  rwa [ok_injective (h.symm.trans (numbered _ _ e))]

/-- **The symbol table and the unwind section** leave their hashes current too, if they changed: the part for all symbols, or the one behind those of the records,
renews them. -/
theorem table_fresh {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (numbered : Numbered σ) (few : fp.secs.val.length ≤ 2^32) {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (table : s.defers .Symbols ∨ s.defers .Frames) :
    Fresh pb cached.patch_file_off (hashes f.secs.val) s := by
  have sound := built.sound k s at_
  obtain ⟨old,seen,kind,was,asked,good⟩ := sound.good
  have ms : s ∈ steps := List.mem_of_getElem? at_
  have low : s.i.val < 2^32 := by have := (List.getElem?_eq_some_iff.mp sound.sec).1; rw [sound.i]; omega
  -- The table of the record is this section.
  have here {s' i sec} (is : some s' = some s.id) (index : bald_input_types.SectionId.index s' = ok i)
      (has : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec) : s' = s.id ∧ i = s.i ∧ sec = s.sec := by
    obtain rfl := Option.some.inj is
    obtain rfl := ok_injective (index.symm.trans (index_of numbered low sound.named))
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

/-- A write of the plan is for one of the two hashes of a section that is not left alone, and has the new one. -/
def Known (pb : Record) (blob : Std.Usize) (steps : List PlanLoop.Step) (w : Std.Usize × Std.U64) : Prop :=
  ∃ s ∈ steps, s.planned ≠ .Nothing ∧ ∃ fields o, bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields) ∧ w.1.val = (blob.val + o.val) % UScalar.size .Usize ∧
    (fields.section = some o ∧ w.2 = s.sec.sechash ∨ fields.relocation_window = some o ∧ w.2 = s.sec.winhash)

private theorem known {pb : Record} {blob : Std.Usize} {steps : List PlanLoop.Step} {s : PlanLoop.Step} (m : s ∈ steps) (busy : s.planned ≠ .Nothing) {fields hash_ windows_ part}
    (has : bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s.id = ok (some fields)) (renews : PlanStep.Renews fields s.sec blob hash_ windows_ part) :
    ∀ w ∈ hashes [part], Known pb blob steps w := by
  intro w mw
  simp only [hashes,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,Option.mem_toList] at mw
  rcases mw with e | e
  · have h := renews.hash
    rw [e] at h
    obtain ⟨value,o,is,at_⟩ := h
    exact ⟨s,m,busy,fields,o,has,at_,.inl ⟨is,value⟩⟩
  · have h := renews.windows
    rw [e] at h
    obtain ⟨value,o,is,at_⟩ := h
    exact ⟨s,m,busy,fields,o,has,at_,.inr ⟨is,value⟩⟩

/-- **A plan writes no other hashes** into the cache. -/
theorem no_others {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (numbered : Numbered σ) (few : fp.secs.val.length ≤ 2^32) : ∀ w ∈ hashes f.secs.val, Known pb cached.patch_file_off steps w := by
  -- The step of a section that a part names.
  have step {i s sec} (named : bald_input_types.SectionId.from_usize_unchecked i = ok s) (has : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec)
      {t : PlanLoop.Step} (m : t ∈ steps) (is : t.i = i) : t.id = s ∧ t.sec = sec := by
    obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
    have sound := built.sound _ _ e
    have at_ := PartialLoop.got _ has
    rw [← is,sound.i] at at_
    have n := sound.named
    rw [is] at n
    exact ⟨ok_injective (n.symm.trans named),Option.some.inj (sound.sec.symm.trans at_)⟩
  -- The table of symbols or the unwind section.
  have table {t : PlanLoop.Step} (m : t ∈ steps) {kind} (d : t.defers kind) {s i sec} (is : (kind = .Symbols ∧ pb.symtab_idx = some s) ∨ (kind = .Frames ∧ pb.eh_shndx = some s))
      (index : bald_input_types.SectionId.index s = ok i) (has : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec) :
      t.planned ≠ .Nothing ∧ t.id = s ∧ t.sec = sec := by
    obtain ⟨k,e⟩ := List.mem_iff_getElem?.mp m
    have sound := built.sound _ _ e
    obtain ⟨old,seen,kind',was,asked,good⟩ := sound.good
    rw [show t.planned = .Defer kind from d] at good
    have same : t.id = s := by
      rcases is with ⟨rfl,is⟩ | ⟨rfl,is⟩
      · exact Option.some.inj ((asked.told _ good.2.2).symm.trans is)
      · exact Option.some.inj ((asked.told _ good.2.2).symm.trans is)
    have low : t.i.val < 2^32 := by have := (List.getElem?_eq_some_iff.mp sound.sec).1; rw [sound.i]; omega
    have here : t.i = i := ok_injective ((index_of numbered low sound.named).symm.trans (same ▸ index))
    exact ⟨by rw [show t.planned = .Defer kind from d]; simp,same,(step (numbered _ _ index) has m here).2⟩
  have all : ∀ part ∈ f.secs.val, ∀ w ∈ hashes [part], Known pb cached.patch_file_off steps w := by
    intro part m
    rw [built.parts] at m
    simp only [List.mem_append] at m
    rcases m with ((m | m) | m) | m
    · obtain ⟨s,ms,m⟩ := List.mem_flatMap.mp m
      obtain ⟨k,at_⟩ := List.mem_iff_getElem?.mp ms
      obtain ⟨old,_,_,_,_,good⟩ := (built.sound k s at_).good
      cases p : s.planned with
      | Nothing => rw [p] at good; rw [good.1] at m; cases m
      | Defer j => rw [p] at good; rw [good.1] at m; cases m
      | Unplaced =>
        rw [p] at good
        obtain ⟨q,made,_,_,⟨fields,has,renews⟩,_⟩ := good
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        exact known ms (by rw [p]; simp) has renews
      | Kept =>
        rw [p] at good
        obtain ⟨q,_,_,_,_,made,_,_,_,_,_,⟨fields,has,renews⟩,_⟩ := good
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        exact known ms (by rw [p]; simp) has renews
      | Grown tail routes =>
        rw [p] at good
        obtain ⟨q,_,_,_,made,_,_,_,_,_,_,_,⟨fields,has,renews⟩,_⟩ := good
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        exact known ms (by rw [p]; simp) has renews
    · obtain ⟨i,mi,_,s,sec,fields,named,at_,has,renews⟩ := (SymCommits.related built.tables.1).2 part m
      obtain ⟨t,mt,is⟩ := List.mem_map.mp mi
      obtain ⟨mt,d⟩ := List.mem_filter.mp mt
      obtain ⟨rfl,rfl⟩ := step named at_ mt is
      have d : t.defers .Relocations := by simpa using d
      exact known mt (by rw [show t.planned = .Defer .Relocations from d]; simp) has (renews 0#u64 0#u64)
    · rcases built.symbols with ⟨⟨t,mt,d⟩,_,_,b⟩ | ⟨_,none_⟩
      · obtain ⟨s,i,sec,fields,_,_,part',_,_,place,index,at_,has,_,made,_,renews,_⟩ := b.part
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        obtain ⟨busy,rfl,rfl⟩ := table mt d (.inl ⟨rfl,place⟩) index at_
        exact known mt busy has renews
      · rw [none_] at m; cases m
    · rcases built.frames with ⟨⟨t,mt,d⟩,b⟩ | ⟨_,none_⟩
      · obtain ⟨s,i,_,sec,fields,_,_,_,records,last,place,index,_,_,_,at_,has,_,_,_,made,_,renews,_,each⟩ := b.parts
        obtain ⟨busy,rfl,rfl⟩ := table mt d (.inr ⟨rfl,place⟩) index at_
        rw [made] at m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨l,ml,m⟩ := List.mem_flatten.mp m
          obtain ⟨k,atl⟩ := List.mem_iff_getElem?.mp ml
          obtain ⟨_,old,_,_,_,_,one⟩ := each k l atl
          split at one
          · rw [one] at m; cases m
          · obtain ⟨q,_,_,made,_,renews,_⟩ := one
            rw [made] at m; obtain rfl := List.mem_singleton.mp m
            exact known mt busy has renews
        · obtain rfl := List.mem_singleton.mp m
          exact known mt busy has renews
      · rw [none_] at m; cases m
  intro w mw
  obtain ⟨part,m,h⟩ := List.mem_flatMap.mp mw
  exact all part m w (List.mem_flatMap.mpr ⟨part,by simp,h⟩)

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

/-- **The windows of a section that is left alone while its table of relocations changed** have the recorded hash. For a table that did not change this is a matter of
hashes: the windows are made from the table. -/
theorem skipped_windows {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (numbered : Numbered σ) {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (alone : s.planned = .Nothing) (few : fp.secs.val.length ≤ 2^32)
    {j : Nat} {t : PlanLoop.Step} (table : steps[j]? = some t) (changed : t.defers .Relocations)
    (of : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option Id)) fp.rela_target t.i = ok (some s.id)) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.winhash s.i = ok s.sec.winhash := by
  have sound := built.sound k s at_
  obtain ⟨resized,are,words,_,settled⟩ := built.tables.2
  have m : t.i ∈ (steps.filter fun s => s.defers .Relocations).map (·.i) :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_of_getElem? table,by simpa using changed⟩)
  obtain ⟨ws,_,s',i,target,index,how⟩ := member settled m
  obtain rfl := Option.some.inj (ok_injective (of.symm.trans target))
  have low : s.i.val < 2^32 := by have := (List.getElem?_eq_some_iff.mp sound.sec).1; rw [sound.i]; omega
  obtain rfl := ok_injective (index.symm.trans (index_of numbered low sound.named))
  rcases how with ⟨big,_⟩ | again
  · -- It was not resized.
    have no : resized.val[s.i.val]? = some false := by
      rw [are,sound.i,List.getElem?_map,at_]; simp [PlanLoop.Step.resized,alone]
    simp [Slice.index_usize,no] at big
  · obtain ⟨_,sec,_,_,has,_,_,same,_⟩ := again.parts
    have a := PartialLoop.got _ has
    rw [sound.i,sound.sec] at a
    rw [Option.some.inj a]; exact same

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

/-- **Symbol sizes.** If the symbol table changed, each symbol has its new size in the cache after the writes. -/
theorem symbols_current {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (changed : ∃ s ∈ steps, s.defers .Symbols) (k : Nat) (old new) (was : pb.sym_sizes.val[k]? = some old) (now : fp.sym_sizes.val[k]? = some new) :
    old = new ∨ ∃ w ∈ f.symsize_commits.val, ∃ i : Std.Usize, i.val = k ∧ SymCommits.Puts pb cached.patch_file_off i new w := by
  obtain ⟨_,_,_,_,sizes,⟨_,v,run,rfl⟩ | ⟨no,_⟩⟩ := built.sizes
  · rw [sizes]
    exact ((SymCommits.commits_sound run).1 k old new was now).imp id fun ⟨w,m,h⟩ => ⟨w,List.mem_append_right _ m,h⟩
  · obtain ⟨s,m,h⟩ := changed; exact absurd h (no s m)

/-- **A plan writes no other sizes**: each one is that of a section that is resized in the output, or that of a symbol, if the symbol table changed. -/
theorem no_other_sizes {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) :
    ∀ w ∈ f.symsize_commits.val, (∃ s ∈ steps, s.resized = true ∧ w = ⟨s.field,UScalar.cast .U32 s.sec.body.len⟩) ∨
      (∃ s ∈ steps, s.defers .Symbols) ∧ ∃ i new, fp.sym_sizes.val[i.val]? = some new ∧ SymCommits.Puts pb cached.patch_file_off i new w := by
  obtain ⟨_,_,_,_,sizes,more⟩ := built.sizes
  rw [sizes]
  intro w m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
    obtain ⟨ms,r⟩ := List.mem_filter.mp ms
    exact .inl ⟨s,ms,r,rfl⟩
  · rcases more with ⟨some_,v,run,rfl⟩ | ⟨_,rfl⟩
    · obtain ⟨i,_,new,_,now,_,h⟩ := (SymCommits.commits_sound run).2 w m
      exact .inr ⟨some_,i,new,now,h⟩
    · cases m

/-- The part has the relocation records of a section in the new input `data`, and the place of the old ones in the cache, which take as many bytes. -/
def Records (pb : Record) (blob : Std.Usize) (data : Slice Std.U8) (s : PlanLoop.Step) (part : PatchSec) : Prop :=
  ∃ o size slot transplants at_ copy old rela, part.output = some o ∧ o.mode = .Resize size slot transplants at_ copy ∧
    bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s.id = ok (some old) ∧ at_.val = (blob.val + old.offset.val) % UScalar.size .Usize ∧
    PlanParts.Table data s.sec.rela rela ∧ copy.val = rela.val ∧ rela.len = old.bytes.len

private theorem grown_records {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (sized : s.resized = true) : ∃ part, s.made = [part] ∧ Records pb cached.patch_file_off bytes s part := by
  obtain ⟨_,_,_,_,_,good⟩ := (built.sound k s at_).good
  cases p : s.planned with
  | Grown tail routes =>
    rw [p] at good
    obtain ⟨part,_,_,_,made,_,_,_,run,out,_⟩ := good
    obtain ⟨_,_,old,rela,_,_,_,_,copy,_,_,_,_,_,has,_,_,_,snap,is,_,placed,copied,len,table⟩ := PlanParts.grown_sound run
    exact ⟨part,made,_,_,_,_,snap,copy,old,rela,out,by rw [is],has,placed,table,copied,len⟩
  | _ => simp [PlanLoop.Step.resized,p] at sized

/-- **Relocation records.** A section that is resized in the output has its new ones in the plan. -/
theorem records_current {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s) (sized : s.resized = true) : ∃ part ∈ f.secs.val, Records pb cached.patch_file_off bytes s part := by
  obtain ⟨part,made,h⟩ := grown_records built at_ sized
  refine ⟨part,?_,h⟩
  rw [built.parts]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨s,List.mem_of_getElem? at_,by rw [made]; simp⟩)))

/-- **A plan writes no other relocation records.** -/
theorem no_other_records {cached : CachedPatch} {c chash time data output} {f : PatchFile} {pb : Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    {part : PatchSec} (m : part ∈ f.secs.val) {o size slot transplants at_ copy} (out : part.output = some o) (mode : o.mode = .Resize size slot transplants at_ copy) :
    ∃ s ∈ steps, s.resized = true ∧ Records pb cached.patch_file_off bytes s part := by
  rw [built.parts] at m
  simp only [List.mem_append] at m
  rcases m with ((m | m) | m) | m
  · obtain ⟨s,ms,m⟩ := List.mem_flatMap.mp m
    obtain ⟨k,at_'⟩ := List.mem_iff_getElem?.mp ms
    by_cases r : s.resized = true
    · obtain ⟨q,made,h⟩ := grown_records built at_' r
      rw [made] at m; obtain rfl := List.mem_singleton.mp m
      exact ⟨s,ms,r,h⟩
    · obtain ⟨old,_,_,_,_,good⟩ := (built.sound k s at_').good
      cases p : s.planned with
      | Nothing => rw [p] at good; rw [good.1] at m; cases m
      | Defer j => rw [p] at good; rw [good.1] at m; cases m
      | Unplaced =>
        rw [p] at good
        obtain ⟨q,made,none_,_⟩ := good
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        rw [none_] at out; cases out
      | Kept =>
        rw [p] at good
        obtain ⟨q,_,_,how,o',made,_,_,_,run,is,_⟩ := good
        rw [made] at m; obtain rfl := List.mem_singleton.mp m
        obtain rfl := Option.some.inj (is.symm.trans out)
        obtain ⟨_,_,⟨_,_,e,_⟩ | ⟨_,_,_,_,_,_,_,e⟩⟩ := PlanParts.restored_sound run
        · rw [e] at mode; cases how <;> simp [PlanParts.copied] at mode
        · rw [e] at mode; cases mode
      | Grown tail routes => simp [PlanLoop.Step.resized,p] at r
  · rw [PlanTables.Refreshes.quiet built.tables.1 part m] at out; cases out
  · rcases built.symbols with ⟨_,_,_,b⟩ | ⟨_,none_⟩
    · obtain ⟨_,_,_,_,_,_,part',_,_,_,_,_,_,_,made,is,_⟩ := b.part
      rw [made] at m; obtain rfl := List.mem_singleton.mp m
      obtain rfl := Option.some.inj (is.symm.trans out)
      cases mode
    · rw [none_] at m; cases m
  · rcases built.frames with ⟨_,b⟩ | ⟨_,none_⟩
    · obtain ⟨_,_,_,_,_,_,_,_,records,last,_,_,_,_,_,_,_,_,_,_,made,none_,_,_,each⟩ := b.parts
      rw [made] at m
      rcases List.mem_append.mp m with m | m
      · obtain ⟨l,ml,m⟩ := List.mem_flatten.mp m
        obtain ⟨k,atl⟩ := List.mem_iff_getElem?.mp ml
        obtain ⟨_,old,_,_,_,_,one⟩ := each k l atl
        split at one
        · rw [one] at m; cases m
        · obtain ⟨q,_,_,made,is,_,_,_,_,window,_⟩ := one
          rw [made] at m; obtain rfl := List.mem_singleton.mp m
          obtain rfl := Option.some.inj (is.symm.trans out)
          rw [window] at mode; cases mode
      · obtain rfl := List.mem_singleton.mp m
        rw [none_] at out; cases out
    · rw [none_] at m; cases m

#print axioms step_fresh
#print axioms table_fresh
#print axioms no_others
#print axioms skipped_same
#print axioms skipped_windows
#print axioms size_current
#print axioms symbols_current
#print axioms no_other_sizes
#print axioms records_current
#print axioms no_other_records

end PlanRecord
