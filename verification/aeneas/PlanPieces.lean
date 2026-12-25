import PlanWrites

/-! **The relocation records that a plan writes into the cache are pieces of the new ones, and cover what changed.** -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record)
open RecordValues PlanRecord
namespace PlanPieces
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `scalar_changes` gives for two tables of records: each word that it names is one of the new table, and each byte that changed is in such a word.
It should follow from `changes_exact` and `replay_all` ([ScalarEdits](ScalarEdits.lean)), but is assumed here. -/
def Exact (σ : Type) [Foreign σ] [Calls σ] : Prop := ∀ arch (old new : Slice Std.U8) changes, bald_elf_incr_route.scalar_changes (σ := σ) arch old new = ok (some changes) →
  old.val.length = new.val.length ∧ (∀ w ∈ PlanRoutes.renamed 0 changes.val, w.1 + 4 ≤ new.val.length ∧ le4 w.2 = (new.val.drop w.1).take 4) ∧
    ∀ j, old.val[j]? ≠ new.val[j]? → ∃ w ∈ PlanRoutes.renamed 0 changes.val, w.1 ≤ j ∧ j < w.1 + 4

/-- The writes of relocation records: some words, or all records of a section. -/
def recordWrites (f : PatchFile (σ := σ)) : List Write :=
  f.additional_checks.val.map (fun w => (w.1.val,le4 w.2)) ++ f.secs.val.flatMap fun part => match part.output with
    | some ⟨_,_,_,.Resize _ _ _ at_ records⟩ => [(at_.val,records.val)]
    | _ => []

/-- The old and new records of the section of a step, which the cache has at `o`. -/
def Has (pb : Record) (blob : Std.Usize) (data : Slice Std.U8) (s : PlanLoop.Step) (o : Nat) (old new : List Std.U8) : Prop :=
  ∃ was now, bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s.id = ok (some was) ∧ PlanParts.Table data s.sec.rela now ∧
    o = blob.val + was.offset.val ∧ old = was.bytes.val ∧ new = now.val

/-- The kept records are inside of the cache. -/
def Inside (pb : Record) (blob : Std.Usize) : Prop := ∀ s was, bald_input_cache_fingerprint.PatchBlobView.relocation_snapshot pb s = ok (some was) →
  blob.val + was.offset.val < UScalar.size .Usize

theorem le4_length (v : Std.U32) : (le4 v).length = 4 := by simp [le4]

private theorem named_moved (base at_ mask : Nat) : ∀ (ws : List Std.U32) (n : Nat),
    PlanRoutes.named (base + at_) mask n ws = (PlanRoutes.named at_ mask n ws).map fun w => (base + w.1,w.2)
  | [], _ => rfl
  | w :: ws, n => by
    simp only [PlanRoutes.named,named_moved base at_ mask ws (n+1),List.map_append]
    congr 1; split <;> simp [Nat.add_assoc]
private theorem moved (base : Nat) (cs : List bald_elf_incr_route.ScalarChange) : PlanRoutes.renamed base cs = (PlanRoutes.renamed 0 cs).map fun w => (base + w.1,w.2) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [PlanRoutes.renamed,List.flatMap_cons,List.map_append] at ih ⊢
    rw [ih,Nat.add_assoc,Nat.add_assoc,named_moved]; simp

variable {cached : CachedPatch} {c : PatchCandidate} {chash : Std.U64} {time : Option bald_input_name.NoteTime} {data : bald_input_patch_bytes.InputBytes} {output : Slice Std.U8}
  {f : PatchFile} {pb : Record} {fp : PlanBuild.Print} {bytes : Slice Std.U8} {windows} {steps : List PlanLoop.Step} {tables symbols frames : List PatchSec}

/-- The section whose relocations name other symbols, and its words. -/
private theorem rerouted_words (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) (exact_ : Exact σ)
    {t : Std.Usize} {words incremental} (again : PlanTables.Rerouted pb fp bytes cached.patch_file_off incremental t words) :
    ∃ s, steps[t.val]? = some s ∧ ∃ o old new, Has pb cached.patch_file_off bytes s o old new ∧ old.length = new.length ∧
      (∀ w ∈ words, ∃ j, w.1 = o + j ∧ j + 4 ≤ new.length ∧ le4 w.2 = (new.drop j).take 4) ∧ ∀ j, old[j]? ≠ new[j]? → ∃ w ∈ words, w.1 ≤ o + j ∧ o + j < w.1 + 4 := by
  obtain ⟨id,sec,_,named,has,_,_,_,_,_,was,rela,now,changes,snap,is,read,run,rfl⟩ := again.parts
  have at_ := PartialLoop.got _ has
  have lt := (List.getElem?_eq_some_iff.mp at_).1
  have e : steps[t.val]? = some (steps[t.val]'(by rw [built.each]; exact lt)) := List.getElem?_eq_getElem _
  have sound := built.sound _ _ e
  generalize steps[t.val]'(by rw [built.each]; exact lt) = s at e sound
  have same : s.i = t := UScalar.eq_of_val_eq sound.i
  have n := sound.named
  rw [same] at n
  obtain rfl := ok_injective (n.symm.trans named)
  obtain rfl := Option.some.inj (sound.sec.symm.trans at_)
  obtain ⟨len,parts,all⟩ := exact_ _ _ _ _ run
  refine ⟨s,e,_,_,_,⟨was,now,snap,by rw [is]; exact read,rfl,rfl,rfl⟩,len,fun w m => ?_,fun j ne => ?_⟩
  · rw [moved] at m
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    exact ⟨v.1,rfl,parts v mv⟩
  · obtain ⟨v,mv,a,b⟩ := all j ne
    exact ⟨_,by rw [moved]; exact List.mem_map.mpr ⟨v,mv,rfl⟩,by dsimp only; omega,by dsimp only; omega⟩

/-- **Each write of relocation records is a piece of a section's new ones**, at its place among them. -/
theorem plan_pieces (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) (exact_ : Exact σ)
    (inside : Inside pb cached.patch_file_off) : ∀ w ∈ recordWrites f, ∃ s ∈ steps, ∃ o old new j, Has pb cached.patch_file_off bytes s o old new ∧ old.length = new.length ∧
      w.1 = o + j ∧ j + w.2.length ≤ new.length ∧ w.2 = (new.drop j).take w.2.length := by
  intro w m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨resized,_,words,said,settled⟩ := built.tables.2
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    have mv : (v.1.val,v.2) ∈ words.flatten := by rw [← said]; exact List.mem_map_of_mem mv
    obtain ⟨ws,mws,mv⟩ := List.mem_flatten.mp mv
    obtain ⟨_,_,_,_,_,_,⟨_,rfl⟩ | again⟩ := (SymCommits.related settled).2 ws mws
    · cases mv
    · obtain ⟨s,at_,o,old,new,has,len,parts,_⟩ := rerouted_words built exact_ again
      obtain ⟨j,e,room,is⟩ := parts _ mv
      exact ⟨s,List.mem_of_getElem? at_,o,old,new,j,has,len,e,by rw [le4_length]; exact room,by rw [le4_length]; exact is⟩
  · obtain ⟨part,mp,m⟩ := List.mem_flatMap.mp m
    split at m
    · rename_i a b d size slot moves at_ records out
      obtain rfl := List.mem_singleton.mp m
      obtain ⟨s,ms,_,o,_,_,_,_,copy,was,now,out',mode,snap,placed,table,copied,len⟩ := no_other_records built mp out rfl
      obtain rfl := Option.some.inj (out.symm.trans out')
      cases mode
      have len : now.val.length = was.bytes.val.length := by have := congrArg UScalar.val len; simpa using this
      refine ⟨s,ms,_,_,_,0,⟨was,now,snap,table,rfl,rfl,rfl⟩,len.symm,?_,by rw [copied]; dsimp only; omega,by rw [copied]; simp⟩
      dsimp only; rw [placed,Nat.mod_eq_of_lt (inside _ _ snap)]; rfl
    · cases m

/-- **Each byte that changed is written**, for a section with another size in the output, and for one whose table of relocations changed (`t` is the table's step). For other
sections the hash of the table says that the records are the old ones. -/
theorem plan_covers (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames) (exact_ : Exact σ) (numbered : Numbered σ)
    (few : fp.secs.val.length ≤ 2^32) (inside : Inside pb cached.patch_file_off) {k : Nat} {s : PlanLoop.Step} (at_ : steps[k]? = some s)
    (changed : s.resized = true ∨ ∃ t ∈ steps, t.defers .Relocations ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Option PlanParts.Id)) fp.rela_target t.i = ok (some s.id))
    {o old new} (has : Has pb cached.patch_file_off bytes s o old new) {j : Nat} (ne : old[j]? ≠ new[j]?) :
    ∃ w ∈ recordWrites f, w.1 ≤ o + j ∧ o + j < w.1 + w.2.length := by
  -- Both ways to say what the section has are the same.
  have one {o' old' new'} (has' : Has pb cached.patch_file_off bytes s o' old' new') : o' = o ∧ old' = old ∧ new' = new := by
    obtain ⟨was,now,snap,table,rfl,rfl,rfl⟩ := has
    obtain ⟨was',now',snap',table',rfl,rfl,rfl⟩ := has'
    obtain rfl := Option.some.inj (ok_injective (snap.symm.trans snap'))
    refine ⟨rfl,rfl,?_⟩
    unfold PlanParts.Table at table table'
    cases r : s.sec.rela with
    | none => rw [r] at table table'; exact table'.trans table.symm
    | some r' => rw [r] at table table'; rw [Option.some.inj (ok_injective (table'.symm.trans table))]
  have big (r : s.resized = true) : ∃ w ∈ recordWrites f, w.1 ≤ o + j ∧ o + j < w.1 + w.2.length := by
    obtain ⟨part,mp,out_,size,slot,moves,place,copy,was,now,out,mode,snap,placed,table,copied,len⟩ := records_current built at_ r
    obtain ⟨rfl,rfl,rfl⟩ := one ⟨was,now,snap,table,rfl,rfl,rfl⟩
    have len : now.val.length = was.bytes.val.length := by have := congrArg UScalar.val len; simpa using this
    refine ⟨(place.val,copy.val),List.mem_append_right _ (List.mem_flatMap.mpr ⟨part,mp,?_⟩),?_,?_⟩
    · obtain ⟨a,b,d,m⟩ := out_
      dsimp only at mode; subst mode
      rw [out]; simp
    · dsimp only; rw [placed,Nat.mod_eq_of_lt (inside _ _ snap)]; omega
    · dsimp only; rw [placed,Nat.mod_eq_of_lt (inside _ _ snap),copied]
      by_contra far
      exact ne (by rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)])
  rcases changed with r | ⟨t,mt,d,of⟩
  · exact big r
  obtain ⟨resized,are,words,said,settled⟩ := built.tables.2
  have m : t.i ∈ (steps.filter fun s => s.defers .Relocations).map (·.i) := List.mem_map_of_mem (List.mem_filter.mpr ⟨mt,by simpa using d⟩)
  obtain ⟨ws,mws,s',i,target,index,how⟩ := (SymCommits.related settled).1 _ m
  obtain rfl := Option.some.inj (ok_injective (of.symm.trans target))
  have sound := built.sound k s at_
  have i_ : i.val = k := by
    have a := numbered _ _ index
    have low : s.i.val < 2^32 := by have := (List.getElem?_eq_some_iff.mp sound.sec).1; rw [sound.i]; omega
    have b : bald_input_types.SectionId.index s.id = ok s.i := by
      have e : bald_input_types.SectionId.index (UScalar.cast .U32 s.i) = ok s.i := by
        unfold bald_input_types.SectionId.index
        refine congrArg ok (UScalar.eq_of_val_eq ?_)
        have a : (UScalar.cast .U32 s.i : Std.U32).val = s.i.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt low
        change (UScalar.cast .Usize (UScalar.cast .U32 s.i : Std.U32)).val = s.i.val
        rw [Std.U32.cast_Usize_val_eq,a]
      rwa [ok_injective (sound.named.symm.trans (numbered _ _ e))]
    rw [ok_injective (index.symm.trans b)]; exact sound.i
  rcases how with ⟨grew,_⟩ | again
  · have r : resized.val[i.val]? = some s.resized := by rw [are,i_,List.getElem?_map,at_]; rfl
    refine big ?_
    simpa [Slice.index_usize,r] using grew
  · obtain ⟨s',at',o',old',new',has',_,_,all⟩ := rerouted_words built exact_ again
    rw [i_,at_] at at'
    obtain rfl := Option.some.inj at'
    obtain ⟨rfl,rfl,rfl⟩ := one has'
    obtain ⟨w,mw,a,b⟩ := all j ne
    have : w ∈ PlanRoutes.seen f.additional_checks.val := by rw [said]; exact List.mem_flatten.mpr ⟨ws,mws,mw⟩
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp this
    exact ⟨_,List.mem_append_left _ (List.mem_map_of_mem mv),a,by rw [le4_length]; exact b⟩

#print axioms plan_pieces
#print axioms plan_covers
end PlanPieces
