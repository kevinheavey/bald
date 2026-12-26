import PlanRecords
import PlanSymbols
import PlanValues

/-! **All that a plan does for one input.** `build_sound` lists the parts that `build_patch_file` plans for an input. Here each covers its pieces of the new link, and
the pieces without a part have their new bytes in the old file already. No piece is left out.

`Section` is what is assumed of one section of the input: which piece it has in both links, if any, and what the record says of it. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanWhole (Pair Covers)
open PlanFits (image Rests)
namespace PlanInput
variable {σ : Type} [Foreign σ] [Calls σ]
variable {τ : Type} [bald_output_patch_validate.Foreign τ] [bald_output_patch_validate.Calls τ]

/-- **What is assumed of a section** with the step `s` of the plan. `y` is its piece in the old and in the new link, if the output has its bytes, and `l` are the
windows of its relocations. `pb` is the record of the last link. -/
structure Section (pb : PlanParts.Record) (bytes output : Slice Std.U8) (s : PlanLoop.Step) (y : Option Pair) (l : WindowGaps.Windows) : Prop where
  order : WindowGaps.Ordered s.sec.body.len.val 0 l
  recalls : ∀ x, y = some x → ∀ old, PlanStep.Recorded pb s.i s.check old → PlanMeant.Recalls pb bytes output s.i s.id s.sec s.windows old l x.1 x.2
  /-- A section with a place has a piece, and one without a place has none. -/
  placed : (∃ x, PlanStep.job pb s.id = ok (some x)) → y ≠ none
  unplaced : PlanStep.job pb s.id = ok none → y = none
  /-- The tables of relocations, symbols and unwind records are no copies. Unwind records and sizes have pieces of their own. -/
  table : ∀ k, s.defers k → y = none
  /-- A section with this flag takes space, but no bytes, as `.bss` does. -/
  empty : ∀ old, PlanStep.Recorded pb s.i s.check old → PlanVerdict.Flag old 128#u8 → y = none
  /-- An unused member of a group is not in the output. -/
  ignored : s.check = .Ignored → y = none
  /-- The sections that one hash covers are as they were, since `build_sound` says that this hash is the old one. -/
  aggregate : s.check = .Aggregate → ∀ x, y = some x → x.2 = x.1
  /-- Relocations write inside of the section. -/
  inside : ∀ x, y = some x → ∀ k, (x.1.field k).isSome → k < x.1.bytes.length
  /-- If the section is resized: its slot is the room of its piece, the targets of its relocations stay, and each byte that they write belongs to a planned move. -/
  resized : ∀ x, y = some x → ∀ part ∈ s.made, ∀ o new slot moves snap copy, part.output = some o → o.mode = .Resize new slot moves snap copy →
    x.2.start + slot.val = x.2.stop ∧ (∀ big, PlanSections.Order output big → ∀ t ∈ moves.val, PlanValues.Moves big x.1 x.2 t) ∧
    ∀ k, (x.2.field k).isSome → ∃ t ∈ moves.val, t.new_offset.val ≤ k ∧ k < t.new_offset.val + PlanValues.wide t.reloc

/-- The output parts of `made`, as the check of the plan sees them in `file`. -/
def outputs (file : PlanFiles.File (σ := τ)) (made : List PatchSec) : List (PlanFiles.File (σ := τ) × PlanSections.Section) :=
  (made.filterMap (·.output)).map fun o => (file,PlanFits.V.ofPart o)

omit [bald_output_patch_validate.Calls τ] in
theorem outputs_append (file : PlanFiles.File (σ := τ)) (a b : List PatchSec) : outputs file (a ++ b) = outputs file a ++ outputs file b := by simp [outputs]

/-- **The parts `made` serve the pieces `all`**: each output part covers its group of them, the others need nothing, and none is left out. -/
def Serves (file : PlanFiles.File (σ := τ)) (output : Slice Std.U8) (made : List PatchSec) (all : List Pair) : Prop :=
  ∃ groups rest, List.Forall₂ (Covers (image output) output) (outputs file made) groups ∧ (∀ y ∈ rest, Rests (image output) y) ∧ (groups.flatten ++ rest).Perm all

theorem Serves.nothing (file : PlanFiles.File (σ := τ)) (output : Slice Std.U8) {made : List PatchSec} (none_ : ∀ m ∈ made, m.output = none) : Serves file output made [] :=
  ⟨[],[],by
    have : made.filterMap (·.output) = [] := List.filterMap_eq_nil_iff.mpr none_
    simp [outputs,this],by simp,by simp⟩

theorem Serves.append {file : PlanFiles.File (σ := τ)} {output : Slice Std.U8} {a b x y} (h : Serves file output a x) (g : Serves file output b y) :
    Serves file output (a ++ b) (x ++ y) := by
  obtain ⟨g1,r1,c1,s1,p1⟩ := h
  obtain ⟨g2,r2,c2,s2,p2⟩ := g
  refine ⟨g1 ++ g2,r1 ++ r2,?_,fun y m => (List.mem_append.mp m).elim (s1 y) (s2 y),?_⟩
  · rw [outputs_append]; exact List.rel_append c1 c2
  · refine List.Perm.trans ?_ (p1.append p2)
    rw [List.flatten_append,List.append_assoc,List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc,← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

theorem Serves.one {file : PlanFiles.File (σ := τ)} {output : Slice Std.U8} {part : PatchSec} {o ys} (out : part.output = some o)
    (covers : Covers (image output) output (file,PlanFits.V.ofPart o) ys) : Serves file output [part] ys :=
  ⟨[ys],[],by simpa [outputs,out] using covers,by simp,by simp⟩

/-- A piece that did not change needs no part. -/
private theorem unchanged {output : Slice Std.U8} {x : Pair} (same : x.2 = x.1) (room : x.2.start + x.2.bytes.length ≤ x.2.stop)
    (file : ∀ k, k < x.1.bytes.length → output.val[x.1.start + k]? = (x.1.field k).or x.1.bytes[k]?) : Rests (image output) x := by
  refine ⟨room,fun k => (x.2.field k).isSome,⟨by rw [same],by rw [same],by rw [same],fun _ h => h,fun _ _ _ => by rw [same]⟩,fun k lt out => ?_⟩
  change output.val[x.2.start + k]? = _
  rw [same] at lt out ⊢
  rw [file k lt]
  cases h : x.1.field k with
  | none => rfl
  | some _ => simp [h] at out

/-- **One step serves the piece of its section.** -/
theorem step_serves {pb : PlanParts.Record} {fp : PlanBuild.Print} {bytes output : Slice Std.U8} {windows blob incremental k} {s : PlanLoop.Step} {y l}
    (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = bytes)
    (called : PlanFits.Called (σ := σ)) (sound : s.Sound pb fp bytes output windows blob incremental k) (known : Section pb bytes output s y l) :
    Serves file output s.made y.toList := by
  obtain ⟨old,seen,kind,was,asked,good⟩ := sound.good
  have none_ (e : y = none) (h : ∀ m ∈ s.made, m.output = none) : Serves file output s.made y.toList := by
    subst e; exact .nothing file output h
  have fits (x : Pair) (e : y = some x) := PlanFits.section_fits (map := output) file own called (known.recalls x e old was) known.order asked good
  have named : old.check = s.check := was.check
  cases p : s.planned with
  | Nothing =>
    rw [p] at good
    obtain ⟨made,alone⟩ := good
    rw [made]
    cases e : y with
    | none => exact .nothing file output (by simp)
    | some x =>
      have r := known.recalls x e old was
      have takes : ¬ PlanVerdict.Flag old 128#u8 := fun flag => by have := known.empty old was flag; rw [e] at this; cases this
      have : Rests (image output) x := by
        cases c : s.check with
        | Ignored => have := known.ignored c; rw [e] at this; cases this
        | Aggregate => exact unchanged (known.aggregate c x e) r.room r.file
        | Hashed => exact (fits x e).1 p takes (.inl (named.trans c))
        | Output => exact (fits x e).1 p takes (.inr (named.trans c))
      exact ⟨[],[x],by simp [outputs],by simpa using this,by simp⟩
  | Defer j =>
    rw [p] at good
    exact none_ (known.table j p) (by rw [good.1]; simp)
  | Unplaced =>
    rw [p] at good
    obtain ⟨part,made,out,job,_⟩ := good
    exact none_ (known.unplaced job) (by rw [made]; simpa using out)
  | Kept =>
    rw [p] at good
    have job : ∃ x, PlanStep.job pb s.id = ok (some x) := by obtain ⟨_,_,_,_,_,_,job,_⟩ := good; exact ⟨_,job⟩
    cases e : y with
    | none => exact absurd e (known.placed job)
    | some x =>
      obtain ⟨part,o,made,out,covers⟩ := (fits x e).2.1 p
      rw [made]; exact .one out covers
  | Grown tail routes =>
    rw [p] at good
    have job : ∃ x, PlanStep.job pb s.id = ok (some x) := by obtain ⟨_,_,_,_,_,job,_⟩ := good; exact ⟨_,job⟩
    cases e : y with
    | none => exact absurd e (known.placed job)
    | some x =>
      obtain ⟨part,o,new,slot,moves,snap,copy,made,out,mode,_,covers⟩ := PlanValues.resized_fits file own called (known.recalls x e old was) known.order asked good (known.inside x e)
      obtain ⟨room,moved,covered⟩ := known.resized x e part (by rw [made]; simp) o new slot moves snap copy out mode
      rw [made]; exact .one out (covers room moved covered)

/-- Lists of parts that serve their pieces do so together. -/
theorem Serves.flatten {file : PlanFiles.File (σ := τ)} {output : Slice Std.U8} (made : List (List PatchSec)) (all : Nat → List Pair) :
    (∀ (k : Nat) m, made[k]? = some m → Serves file output m (all k)) → Serves file output made.flatten ((List.range made.length).flatMap all) := by
  induction made generalizing all with
  | nil => intro _; exact .nothing file output (by simp)
  | cons m made ih =>
    intro each
    rw [List.flatten_cons,List.length_cons,List.range_succ_eq_map,List.flatMap_cons,List.flatMap_map]
    exact (each 0 m rfl).append (ih _ fun k n e => each (k + 1) n (by simpa using e))

/-- **What is assumed of the tables**: the piece `record k` of unwind record `k`, and the piece `size at_` of the size of a symbol at `at_`. -/
structure Tables (pb : PlanParts.Record) (fp : PlanBuild.Print) (bytes output : Slice Std.U8) (record : Nat → Pair) (size : Std.U64 → Pair) : Prop where
  records : ∀ s i eh sec relas, pb.eh_shndx = some s → bald_input_types.SectionId.index s = ok i → fp.eh = some eh →
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec → PlanFrames.Fields fp bytes sec relas →
    ∀ (k : Nat) new old place, eh.fdes.val[k]? = some new → pb.fdes.val[k]? = some old → old.out_off = some place →
      PlanRecords.Recalls bytes sec relas.val new.in_off new.len place (record k).1 (record k).2
  sizes : ∀ s i sec, pb.symtab_idx = some s → bald_input_types.SectionId.index s = ok i →
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice PlanParts.Fresh) fp.secs i = ok sec → PlanSymbols.Listed pb fp bytes output i sec size

/-- Relocated fields of unwind records have at most eight bytes. -/
private theorem narrow {fp : PlanBuild.Print} {bytes : Slice Std.U8} {sec relas} (fields : PlanFrames.Fields fp bytes sec relas) : ∀ r ∈ relas.val, r.2.val ≤ 8 := by
  unfold PlanFrames.Fields at fields
  cases e : sec.rela with
  | none => rw [e] at fields; simp only at fields; rw [fields]; simp
  | some rela =>
    rw [e] at fields
    obtain ⟨_,found,_,run,same⟩ := fields
    obtain ⟨rows,_,_,each⟩ := PlanFrames.frame_fields_sound run
    rw [same]
    intro r m
    obtain ⟨row,_,_,_,w,_⟩ : ∃ row ∈ rows.val, PlanFrames.Field fp.arch row r := by
      generalize rows.val = xs at each
      generalize found.val = ys at each m
      induction each with
      | nil => simp at m
      | cons h _ ih =>
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨_,List.mem_cons_self,h⟩
        · obtain ⟨x,mx,h⟩ := ih m; exact ⟨x,List.mem_cons_of_mem _ mx,h⟩
    unfold PlanFrames.width at w
    split at w <;> (try split at w) <;> (try split at w) <;> simp at w <;> omega

/-- The pieces of the sizes that the parts `made` write. -/
def sizesOf (size : Std.U64 → Pair) (made : List PatchSec) : List Pair := made.flatMap fun part => match part.output with
  | some o => match o.mode with
    | .FieldWrites writes => writes.val.map fun w => size w.output_offset
    | _ => []
  | none => []

/-- The pieces of the unwind records that the output has, if the plan has parts `made` for them. -/
def recordsOf (record : Nat → Pair) (pb : PlanParts.Record) (made : List PatchSec) : List Pair :=
  if made.isEmpty then [] else (List.range pb.fdes.val.length).flatMap fun k => if (pb.fdes.val[k]?.bind (·.out_off)).isSome then [record k] else []

/-- **Everything that `build_patch_file` plans for an input serves the input's pieces.** `piece k` is that of section `k`, if it has one. The others that are
served are those of symbols' sizes that are written and of unwind records. `file` is the planned file for the check: its input is `bytes`. -/
theorem input_serves {cached : CachedPatch} {c : PatchCandidate} {chash time data output} {f : PatchFile} {pb : PlanParts.Record} {fp : PlanBuild.Print}
    {bytes windows steps tables symbols frames} (built : PlanBuild.Built cached c chash time data output f pb fp bytes windows steps tables symbols frames)
    (host : UScalar.size .Usize = 2 ^ 64) (called : PlanFits.Called (σ := σ)) (file : PlanFiles.File (σ := τ))
    (own : ∀ d, bald_output_patch_validate.bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref file.data = ok d → d = bytes)
    {piece : Nat → Option Pair} {l : Nat → WindowGaps.Windows} {record : Nat → Pair} {size : Std.U64 → Pair}
    (known : ∀ (k : Nat) s, steps[k]? = some s → Section pb bytes output s (piece k) (l k)) (others : Tables pb fp bytes output record size) :
    Serves file output f.secs.val ((List.range steps.length).flatMap (fun k => (piece k).toList) ++ (sizesOf size symbols ++ recordsOf record pb frames)) := by
  have first : Serves file output (steps.flatMap (·.made)) ((List.range steps.length).flatMap fun k => (piece k).toList) := by
    have := Serves.flatten (file := file) (output := output) (steps.map (·.made)) (fun k => (piece k).toList) fun k m e => by
      obtain ⟨s,at_,rfl⟩ := List.getElem?_map .. ▸ e |> Option.map_eq_some_iff.mp
      exact step_serves file own called (built.sound k s at_) (known k s at_)
    rwa [List.length_map,← List.flatMap_def] at this
  have second := Serves.nothing file output (PlanTables.Refreshes.quiet built.tables.1)
  have third : Serves file output symbols (sizesOf size symbols) := by
    rcases built.symbols with ⟨_,patched,_,h⟩ | ⟨_,rfl⟩
    · obtain ⟨part,o,writes,rfl,out,mode,covers⟩ := PlanSymbols.sizes_fit file others.sizes h
      have : sizesOf size [part] = writes.val.map fun w => size w.output_offset := by simp [sizesOf,out,mode]
      rw [this]; exact .one out covers
    · exact .nothing file output (by simp)
  have fourth : Serves file output frames (recordsOf record pb frames) := by
    rcases built.frames with ⟨_,h⟩ | ⟨_,rfl⟩
    · obtain ⟨s,i,eh,sec,fields,_,_,relas,made,last,place,index,has,_,_,at_,_,_,_,relocated,rfl,none_,_,len,each⟩ := h.parts
      have : recordsOf record pb (made.flatten ++ [last]) = (List.range made.length).flatMap (fun k => if (pb.fdes.val[k]?.bind (·.out_off)).isSome then [record k] else []) ++ [] := by
        simp [recordsOf,len]
      rw [this]
      refine .append (.flatten made _ fun k m e => ?_) (.nothing file output (by simpa using none_))
      obtain ⟨new,old,en,eo,done⟩ := each k m e
      rcases PlanRecords.record_fits (map := output) (output := output) (p := (record k).1) (q := (record k).2) file own host (narrow relocated)
        (fun place' out => others.records s i eh sec relas place index has at_ relocated k new old place' en eo out) done with ⟨out,rfl⟩ | ⟨part,o,rfl,is,covers⟩
      · simp only [eo,Option.bind_some,out]
        exact .nothing file output (by simp)
      · have out : old.out_off ≠ none := by
          obtain ⟨_,_,done⟩ := done
          intro out; rw [out] at done; cases done
        simp only [eo,Option.bind_some,Option.isSome_iff_ne_none.mpr out,ite_true]
        exact .one is covers
    · exact .nothing file output (by simp)
  rw [built.parts]
  simpa [List.append_assoc] using ((first.append second).append third).append fourth

#print axioms step_serves
#print axioms input_serves

end PlanInput
