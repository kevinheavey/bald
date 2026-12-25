import FastRelinkCommit
import PartialLoop

/-! **What a commit writes into the cache for the inputs of a patch** (`write_patch_fields`): the fields of each input, one after the other. A write that fails does not stop
the ones after it, and the commit then is not valid. -/
open Aeneas Aeneas.Std Result ControlFlow bald_fast_relink_commit bald_input_cache_patch
namespace CommitFields
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- A place in the cache file and the bytes for it. -/
abbrev Write := Std.Usize × Slice Std.U8
def word8 (v : Std.U64) : Slice Std.U8 := Std.Array.to_slice (core.num.U64.to_le_bytes v)
def word4 (v : Std.U32) : Slice Std.U8 := Std.Array.to_slice (core.num.U32.to_le_bytes v)

/-- The caller's `write` ran for each of these in a row, and each one says whether it worked. -/
inductive Runs {T : Type} (write : core.ops.function.FnMut T Write Bool) : T → List Write → List Bool → T → Prop
  | nil {f} : Runs write f [] [] f
  | cons {f g h w b ws bs} (first : write.call_mut f w = ok (b,g)) (rest : Runs write g ws bs h) : Runs write f (w :: ws) (b :: bs) h

variable {T : Type} {write : core.ops.function.FnMut T Write Bool}

theorem Runs.append {f g h : T} {a b us bs} (x : Runs write f a us g) (y : Runs write g b bs h) : Runs write f (a ++ b) (us ++ bs) h := by
  induction x with
  | nil => exact y
  | cons first _ ih => exact .cons first (ih y)

/-- These were written, from `f` to `g`, and `after` says whether all of it worked, as `before` does for what came before. -/
def Wrote (write : core.ops.function.FnMut T Write Bool) (f : T) (before : Bool) (ws : List Write) (g : T) (after : Bool) : Prop :=
  ∃ bs, Runs write f ws bs g ∧ after = (before && bs.all id)

theorem Wrote.none (f : T) (v : Bool) : Wrote write f v [] f v := ⟨[],.nil,by simp⟩
theorem Wrote.one {f g : T} {w b} (v : Bool) (h : write.call_mut f w = ok (b,g)) : Wrote write f v [w] g (v && b) := ⟨[b],.cons h .nil,by simp⟩
theorem Wrote.append {f g h : T} {u v w a b} (x : Wrote write f u a g v) (y : Wrote write g v b h w) : Wrote write f u (a ++ b) h w := by
  obtain ⟨us,x,rfl⟩ := x; obtain ⟨bs,y,rfl⟩ := y
  exact ⟨us ++ bs,x.append y,by simp [Bool.and_assoc]⟩

/-- A loop over a list that writes the fields of each element. -/
theorem each {X R : Type} {body : core.slice.iter.Iter X × T × Bool → Result (ControlFlow (core.slice.iter.Iter X × T × Bool) R)} (last : T → Bool → R) (Fields : X → List Write → Prop)
    (step : ∀ it f v r, body (it,f,v) = ok r → ∃ o it', core.slice.iter.IteratorSliceIter.next it = ok (o,it') ∧ match o with
      | none => r = done (last f v)
      | some x => ∃ ws g u, Fields x ws ∧ Wrote write f v ws g u ∧ r = cont (it',g,u)) {xs : Slice X} {f : T} {v : Bool} {r : R} (run : loop body (⟨xs,0⟩,f,v) = ok r) :
    ∃ lists g u, List.Forall₂ Fields xs.val lists ∧ Wrote write f v lists.flatten g u ∧ r = last g u := by
  have ends := PartialLoop.returns (body := body)
    (fun s => ∃ lists, s.1.slice = xs ∧ List.Forall₂ Fields (xs.val.take s.1.i) lists ∧ Wrote write f v lists.flatten s.2.1 s.2.2)
    (fun r => ∃ lists g u, List.Forall₂ Fields xs.val lists ∧ Wrote write f v lists.flatten g u ∧ r = last g u) ?_ ⟨[],rfl,by simp,.none f v⟩ run
  · exact ends
  rintro ⟨it,g,u⟩ r ⟨lists,same,all,wrote⟩ ran
  obtain ⟨o,it',next,out⟩ := step it g u r ran
  obtain ⟨same',stop,more⟩ := PartialLoop.next_element (o,it') next
  dsimp only at same all wrote same' stop more
  cases o with
  | none =>
    subst out
    have le := (stop rfl).1
    rw [same] at le
    rw [List.take_of_length_le le] at all
    exact ⟨lists,g,u,all,wrote,rfl⟩
  | some x =>
    obtain ⟨ws,g',u',is,w,rfl⟩ := out
    obtain ⟨at_,i⟩ := more x rfl
    rw [same] at at_
    refine ⟨lists ++ [ws],same'.trans same,?_,?_⟩
    · dsimp only; rw [i,List.take_add_one,at_]
      exact List.rel_append all (.cons is .nil)
    · dsimp only; rw [List.flatten_append]; simpa using wrote.append w

/-- The writes for a section: its two hashes, and its relocation records if it has another size in the output. -/
def ofPart (part : PatchSec) : List Write :=
  (part.section_hash.map fun h => (h.offset,word8 h.value)).toList ++ (part.window_hash.map fun h => (h.offset,word8 h.value)).toList ++
    match part.output with
    | some ⟨_,_,_,.Resize _ _ _ at_ records⟩ => [(at_,alloc.vec.Vec.deref records)]
    | _ => []

/-- The writes for the time at which an input was read, if it was found unchanged since. -/
def Timed (file : PatchFile (σ := σ)) : List Write → Prop := match file.verified_time with
  | none => fun ws => ws = []
  | some time => fun ws => ∃ note stamp entry, NoteFields.mtime file.note = ok note ∧ bald_input_cache_notes.note_stamp_field_offset (σ := σ) note = ok stamp ∧
      bald_input_cache_format.CacheEntryRecord.stamp_field_offset (σ := σ) file.entry_mtime_off = ok entry ∧
      ws = [(note,word8 time.mtime_ns),(stamp,word4 time.stamp),(file.entry_mtime_off,word8 time.mtime_ns),(entry,word4 time.stamp)]

/-- The writes for an input: its time, hash, checksum and size, the checksums and names that the plan has, and the sizes, hashes and relocation records of its record. -/
def OfFile (file : PatchFile (σ := σ)) (ws : List Write) : Prop :=
  ∃ times hash check size, Timed file times ∧ NoteFields.hash file.note = ok hash ∧
    bald_input_cache_format.CacheEntryRecord.patch_check_field_offset (σ := σ) file.entry_mtime_off = ok check ∧ NoteFields.size file.note = ok size ∧
    ws = times ++ [(hash,word8 file.new_chash),(check,word4 file.new_patch_check),(size,word8 file.input_size)] ++ file.additional_checks.val.map (fun x => (x.1,word4 x.2)) ++
      file.key_renames.val ++ file.symsize_commits.val.map (fun x => (x.cache_offset,word4 x.size)) ++ file.secs.val.flatMap ofPart

theorem listed {X : Type} {g : X → List Write} {xs : List X} {lists} (h : List.Forall₂ (fun x ws => ws = g x) xs lists) : lists.flatten = xs.flatMap g := by
  induction h with
  | nil => rfl
  | cons one _ ih => subst one; rw [List.flatten_cons,List.flatMap_cons,ih]
theorem singles {X : Type} (g : X → Write) (xs : List X) : xs.flatMap (fun x => [g x]) = xs.map g := by induction xs <;> simp_all

/-- Take the first call of a run that returned. -/
macro "call_" run:ident "as" x:rintroPat e:ident : tactic => `(tactic| (
  obtain ⟨y,ey,next⟩ := PartialLoop.bound $run
  clear $run
  have $run := next
  clear next
  revert $run ey
  revert y
  rintro $x $e:ident $run:ident))

private theorem contents {X : Type} (v : alloc.vec.Vec X) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]

theorem checks_written {xs : Slice (Std.Usize × Std.U32)} {f g : T} {v u : Bool} (run : write_patch_fields_loop0_loop0 write ⟨xs,0⟩ f v = ok (g,u)) :
    Wrote write f v (xs.val.map fun x => (x.1,word4 x.2)) g u := by
  obtain ⟨lists,g',u',all,wrote,e⟩ := each (write := write) (fun f v => (f,v)) (fun x ws => ws = [(x.1,word4 x.2)]) (fun it f v r ran => by
    dsimp only at ran
    unfold write_patch_fields_loop0_loop0.body at ran
    call_ ran as ⟨o,it'⟩ en
    refine ⟨o,it',en,?_⟩
    cases o with
    | none => exact (ok_injective ran).symm
    | some x =>
      dsimp only at ran ⊢
      call_ ran as a ea; obtain rfl := ok_injective ea
      call_ ran as s es; obtain rfl := ok_injective es
      call_ ran as ⟨b,h⟩ ew
      exact ⟨_,h,_,rfl,.one v ew,(ok_injective ran).symm⟩) run
  cases e
  rw [listed all,singles] at wrote; exact wrote

theorem renames_written {xs : Slice Write} {f g : T} {v u : Bool} (run : write_patch_fields_loop0_loop1 write ⟨xs,0⟩ f v = ok (g,u)) : Wrote write f v xs.val g u := by
  obtain ⟨lists,g',u',all,wrote,e⟩ := each (write := write) (fun f v => (f,v)) (fun x ws => ws = [x]) (fun it f v r ran => by
    dsimp only at ran
    unfold write_patch_fields_loop0_loop1.body at ran
    call_ ran as ⟨o,it'⟩ en
    refine ⟨o,it',en,?_⟩
    cases o with
    | none => exact (ok_injective ran).symm
    | some x =>
      dsimp only at ran ⊢
      call_ ran as ⟨b,h⟩ ew
      exact ⟨_,h,_,rfl,.one v ew,(ok_injective ran).symm⟩) run
  cases e
  rw [listed all] at wrote
  have e := singles (fun x : Write => x) xs.val
  rw [List.map_id'] at e
  rwa [e] at wrote

theorem sizes_written {xs : Slice SymbolSizeCommit} {f g : T} {v u : Bool} (run : write_patch_fields_loop0_loop2 write ⟨xs,0⟩ f v = ok (g,u)) :
    Wrote write f v (xs.val.map fun x => (x.cache_offset,word4 x.size)) g u := by
  obtain ⟨lists,g',u',all,wrote,e⟩ := each (write := write) (fun f v => (f,v)) (fun x ws => ws = [(x.cache_offset,word4 x.size)]) (fun it f v r ran => by
    dsimp only at ran
    unfold write_patch_fields_loop0_loop2.body at ran
    call_ ran as ⟨o,it'⟩ en
    refine ⟨o,it',en,?_⟩
    cases o with
    | none => exact (ok_injective ran).symm
    | some x =>
      dsimp only at ran ⊢
      call_ ran as a ea; obtain rfl := ok_injective ea
      call_ ran as s es; obtain rfl := ok_injective es
      call_ ran as ⟨b,h⟩ ew
      exact ⟨_,h,_,rfl,.one v ew,(ok_injective ran).symm⟩) run
  cases e
  rw [listed all,singles] at wrote; exact wrote

omit [Calls σ] in
theorem parts_written {xs : Slice PatchSec} {f g : T} {v u : Bool} (run : write_patch_fields_loop0_loop3 write ⟨xs,0⟩ f v = ok (g,u)) :
    Wrote write f v (xs.val.flatMap ofPart) g u := by
  obtain ⟨lists,g',u',all,wrote,e⟩ := each (write := write) (fun f v => (f,v)) (fun x ws => ws = ofPart x) (fun it f v r ran => by
    dsimp only at ran
    unfold write_patch_fields_loop0_loop3.body at ran
    call_ ran as ⟨o,it'⟩ en
    refine ⟨o,it',en,?_⟩
    cases o with
    | none => exact (ok_injective ran).symm
    | some x =>
      dsimp only at ran ⊢
      call_ ran as ⟨f1,v1⟩ e1
      call_ ran as ⟨f2,v2⟩ e2
      -- One of the two hashes.
      have hash_ {f f' : T} {v v' : Bool} {at_ : Std.Usize} {value : Std.U64} (h : (do
          let a ← lift (core.num.U64.to_le_bytes value)
          let s ← lift (Std.Array.to_slice a)
          let (b,f) ← write.call_mut f (at_,s)
          ok (f,v && b)) = ok (f',v')) : Wrote write f v [(at_,word8 value)] f' v' := by
        call_ h as a ea; obtain rfl := ok_injective ea
        call_ h as s es; obtain rfl := ok_injective es
        call_ h as ⟨b,k⟩ ew
        cases ok_injective h; exact .one v ew
      have w1 : Wrote write f v (x.section_hash.map fun h => (h.offset,word8 h.value)).toList f1 v1 := by
        cases h : x.section_hash with
        | none => rw [h] at e1; cases ok_injective e1; exact .none f v
        | some w => rw [h] at e1; exact hash_ e1
      have w2 : Wrote write f1 v1 (x.window_hash.map fun h => (h.offset,word8 h.value)).toList f2 v2 := by
        cases h : x.window_hash with
        | none => rw [h] at e2; cases ok_injective e2; exact .none f1 v1
        | some w => rw [h] at e2; exact hash_ e2
      have both := w1.append w2
      obtain ⟨output,section_,window⟩ := x
      rcases output with _ | ⟨a,b,c,mode⟩
      · exact ⟨_,f2,v2,rfl,by simpa [ofPart] using both,(ok_injective ran).symm⟩
      · cases mode with
        | Resize size slot moves at_ records =>
          dsimp only at ran
          call_ ran as ⟨b,h⟩ ew
          exact ⟨_,h,_,rfl,both.append (.one v2 ew),(ok_injective ran).symm⟩
        | _ => exact ⟨_,f2,v2,rfl,by simpa [ofPart] using both,(ok_injective ran).symm⟩) run
  cases e
  rw [listed all] at wrote; exact wrote

/-- **The commit writes the fields of each input, in order, and nothing else.** It is valid if all of it worked. -/
theorem fields_written {plan : PatchPlan (σ := σ)} {f g : T} {valid : Bool} (run : write_patch_fields write plan f = ok (valid,g)) :
    ∃ lists, List.Forall₂ OfFile plan.files.val lists ∧ Wrote write f true lists.flatten g valid := by
  unfold write_patch_fields at run
  call_ run as it ei
  obtain rfl : ⟨alloc.vec.Vec.deref plan.files,0⟩ = it := ok_injective ei
  obtain ⟨lists,g',u',all,wrote,e⟩ := each (write := write) (fun f v => (v,f)) OfFile (fun it f v r ran => by
    dsimp only at ran
    unfold write_patch_fields_loop0.body at ran
    call_ ran as ⟨o,it'⟩ en
    refine ⟨o,it',en,?_⟩
    cases o with
    | none => exact (ok_injective ran).symm
    | some file =>
      dsimp only at ran ⊢
      call_ ran as ⟨f1,v1⟩ et
      obtain ⟨times,timed,w1⟩ : ∃ times, Timed file times ∧ Wrote write f v times f1 v1 := by
        unfold Timed
        cases time : file.verified_time with
        | none => rw [time] at et; cases ok_injective et; exact ⟨[],rfl,.none f v⟩
        | some t =>
          rw [time] at et
          dsimp only at et ⊢
          call_ et as note en'
          call_ et as ⟨b,f2⟩ ea
          call_ et as ⟨b',f3⟩ eb
          unfold write_note_time at ea
          call_ ea as a h; obtain rfl := ok_injective h
          call_ ea as s h; obtain rfl := ok_injective h
          call_ ea as ⟨b1,h1⟩ c1
          call_ ea as stamp es
          call_ ea as a h; obtain rfl := ok_injective h
          call_ ea as s h; obtain rfl := ok_injective h
          call_ ea as ⟨b2,h2⟩ c2
          cases ok_injective ea
          unfold write_entry_time at eb
          call_ eb as a h; obtain rfl := ok_injective h
          call_ eb as s h; obtain rfl := ok_injective h
          call_ eb as ⟨b3,h3⟩ c3
          call_ eb as entry ee
          call_ eb as a h; obtain rfl := ok_injective h
          call_ eb as s h; obtain rfl := ok_injective h
          call_ eb as ⟨b4,h4⟩ c4
          cases ok_injective eb
          cases ok_injective et
          exact ⟨_,⟨note,stamp,entry,en',es,ee,rfl⟩,[b1,b2,b3,b4],.cons c1 (.cons c2 (.cons c3 (.cons c4 .nil))),by simp [Bool.and_assoc]⟩
      call_ ran as hash eh
      call_ ran as a h; obtain rfl := ok_injective h
      call_ ran as s h; obtain rfl := ok_injective h
      call_ ran as ⟨b1,f2⟩ c1
      call_ ran as check ec
      call_ ran as a h; obtain rfl := ok_injective h
      call_ ran as s h; obtain rfl := ok_injective h
      call_ ran as ⟨b2,f3⟩ c2
      call_ ran as size es
      call_ ran as a h; obtain rfl := ok_injective h
      call_ ran as s h; obtain rfl := ok_injective h
      call_ ran as ⟨b3,f4⟩ c3
      call_ ran as i2 h; obtain rfl := ok_injective h
      call_ ran as ⟨f5,v5⟩ e5
      call_ ran as i3 h; obtain rfl := ok_injective h
      call_ ran as ⟨f6,v6⟩ e6
      call_ ran as i4 h; obtain rfl := ok_injective h
      call_ ran as ⟨f7,v7⟩ e7
      call_ ran as i5 h; obtain rfl := ok_injective h
      call_ ran as ⟨f8,v8⟩ e8
      have three : Wrote write f1 v1 [(hash,word8 file.new_chash),(check,word4 file.new_patch_check),(size,word8 file.input_size)] f4 (((v1 && b1) && b2) && b3) :=
        ⟨[b1,b2,b3],.cons c1 (.cons c2 (.cons c3 .nil)),by simp [Bool.and_assoc]⟩
      have all := ((((w1.append three).append (checks_written e5)).append (renames_written e6)).append (sizes_written e7)).append (parts_written e8)
      simp only [contents] at all
      exact ⟨_,f8,v8,⟨times,hash,check,size,timed,eh,ec,es,rfl⟩,all,(ok_injective ran).symm⟩) run
  cases e
  rw [contents] at all
  exact ⟨lists,all,wrote⟩

#print axioms fields_written
end CommitFields
