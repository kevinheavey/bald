import PartialLoop
import PlanStep

/-! **What a plan does for unwind records** (`frame_windows` and `frame_parts`, two loops of `build_patch_file`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh got)
namespace PlanFrames
variable {σ : Type} [Foreign σ]

abbrev Window := bald_input_patch_spans.PatchWindow

/-- `w` holds what the relocation `r` writes in the record of `len` bytes at `at_`. `r` has the offset and the width of the field.
Without overflow checks, a sum wraps. -/
def Holds (at_ len : Std.Usize) (r : Std.U64 × Std.U64) (w : Window) : Prop :=
  at_.val + w.start.val = r.1.val % UScalar.size .Usize ∧ w.start.val < len.val ∧
  w.end.val = (w.start.val + r.2.val % UScalar.size .Usize) % UScalar.size .Usize ∧ w.end.val ≤ len.val

/-- The relocation starts in the record. -/
def Within (at_ len : Std.Usize) (r : Std.U64 × Std.U64) : Prop :=
  at_.val ≤ r.1.val % UScalar.size .Usize ∧ r.1.val % UScalar.size .Usize < at_.val + len.val

/-- The windows of a record: the CIE pointer, and one for each relocation in it. -/
structure Windows (relas : List (Std.U64 × Std.U64)) (at_ len : Std.Usize) (ws : List Window) : Prop where
  pointer : (⟨4#usize,8#usize⟩ : Window) ∈ ws
  sole : ∀ w ∈ ws, w = ⟨4#usize,8#usize⟩ ∨ ∃ r ∈ relas, Holds at_ len r w
  every : ∀ r ∈ relas, Within at_ len r → ∃ w ∈ ws, Holds at_ len r w

private theorem cast_ (x : Std.U64) : (UScalar.cast .Usize x).val = x.val % UScalar.size .Usize := by
  rw [UScalar.cast_val_eq,UScalar.size]

omit [Foreign σ] in
theorem frame_windows_sound {relas : Slice (Std.U64 × Std.U64)} {at_ len : Std.Usize} {ws} (run : frame_windows relas at_ len = ok (some ws)) :
    Windows relas.val at_ len ws.val := by
  unfold frame_windows at run
  step_ run as y ey
  step_ run as it ei
  have y_ : (alloc.slice.Slice.into_vec y).val = [⟨4#usize,8#usize⟩] := by
    obtain rfl := ok_injective ey
    exact Slice.from_val _ _
  have starts : it.slice = relas ∧ it.i = 0 := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at ei
    simp at ei
    subst ei
    exact ⟨rfl,rfl⟩
  unfold frame_windows_loop at run
  refine PartialLoop.returns (fun x : core.slice.iter.Iter (Std.U64 × Std.U64) × alloc.vec.Vec Window =>
      x.1.slice = relas ∧ Windows (relas.val.take x.1.i) at_ len x.2.val) (fun r => ∀ ws, r = some ws → Windows relas.val at_ len ws.val) ?_
    ⟨starts.1,by rw [starts.2,y_]; exact ⟨by simp,by simp,by simp⟩⟩ run ws rfl
  rintro ⟨it,ws⟩ r ⟨slice,sound⟩ body
  dsimp only at slice sound
  unfold frame_windows_loop.body at body
  step_ body as ⟨found,it'⟩ ef
  have reads := PartialLoop.next_element _ ef
  cases found with
  | none =>
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
    have all := (reads.2.1 rfl).1
    rw [slice] at all
    rwa [List.take_of_length_le all] at sound
  | some row =>
    have there := (reads.2.2 _ rfl)
    rw [slice] at there
    have next : relas.val.take it'.i = relas.val.take it.i ++ [row] := by
      rw [there.2,List.take_add_one,there.1]; rfl
    -- The next relocation has no window.
    have passed (no : ¬ Within at_ len row) : it'.slice = relas ∧ Windows (relas.val.take it'.i) at_ len ws.val := by
      refine ⟨reads.1.trans slice,sound.pointer,fun w h => ?_,fun q h => ?_⟩
      · refine (sound.sole w h).imp id fun ⟨q,m,a⟩ => ⟨q,?_,a⟩
        rw [next]; exact List.mem_append_left _ m
      · rw [next] at h
        rcases List.mem_append.mp h with h | h
        · exact sound.every q h
        · obtain rfl := List.mem_singleton.mp h
          exact fun yes => absurd yes no
    step_ body as off eo
    obtain rfl := ok_injective eo
    step_ body as rel er
    have rel_ := Usize.checked_sub_bv_spec (UScalar.cast .Usize row.1) at_
    rw [ok_injective er] at rel_
    cases rel with
    | none =>
      obtain rfl := ok_injective body
      exact passed (by unfold Within; rw [← cast_]; dsimp only at rel_; omega)
    | some rel =>
      dsimp only at body rel_
      split at body
      · rename_i out
        obtain rfl := ok_injective body
        exact passed (by unfold Within; rw [← cast_]; have := rel_.2.1; scalar_tac)
      · rename_i lt
        step_ body as width ew
        obtain rfl := ok_injective ew
        step_ body as stop es
        split at body
        · obtain rfl := ok_injective body
          rintro _ ⟨⟩
        · rename_i fits
          step_ body as width ew
          obtain rfl := ok_injective ew
          step_ body as stop' es'
          obtain rfl : stop = stop' := ok_injective (es.symm.trans es')
          step_ body as ws' ep
          obtain rfl := ok_injective body
          have holds : Holds at_ len row ⟨rel,stop⟩ := by
            refine ⟨?_,by scalar_tac,?_,by scalar_tac⟩
            · rw [← cast_]; have := rel_.1; have := rel_.2.1; dsimp only; omega
            · rw [← cast_]; exact PlanParts.sum es (by simp)
          have more := PartialLoop.pushed _ ep
          refine ⟨reads.1.trans slice,by rw [more]; exact List.mem_append_left _ sound.pointer,fun w h => ?_,fun q h yes => ?_⟩
          · rw [more] at h
            rw [next]
            rcases List.mem_append.mp h with h | h
            · exact (sound.sole w h).imp id fun ⟨q,m,a⟩ => ⟨q,List.mem_append_left _ m,a⟩
            · obtain rfl := List.mem_singleton.mp h
              exact .inr ⟨row,by simp,holds⟩
          · rw [next] at h
            rw [more]
            rcases List.mem_append.mp h with h | h
            · obtain ⟨w,m,a⟩ := sound.every q h yes
              exact ⟨w,List.mem_append_left _ m,a⟩
            · obtain rfl := List.mem_singleton.mp h
              exact ⟨_,by simp,holds⟩

/-- The parts for the record `new`, which the last link recorded as `old`: one with the place of the old record and the new bytes, but for the
windows, or none if the output has no such record. -/
def Made (relas : List (Std.U64 × Std.U64)) (fields : bald_input_cache_fingerprint.PatchHashFieldOffsets) (blob : Std.Usize) (sec : Fresh) (hash_ windows_ : Std.U64)
    (new : bald_input_fingerprint.FdeRec) (old : bald_input_cache_fingerprint.FdeBlobRec) (made : List PatchSec) : Prop :=
  new.in_off = old.in_off ∧ new.len = old.len ∧ match old.out_off with
    | none => made = []
    | some place => ∃ part o ws, made = [part] ∧ part.output = some o ∧ PlanStep.Renews fields sec blob hash_ windows_ part ∧
        o.out_off = some place ∧ o.size.val = new.len.val ∧ o.src_off.val = (sec.body.offset.val + new.in_off.val) % UScalar.size .Usize ∧
        o.mode = .Window (.Explicit ws) 0#u64 ∧ ∃ at_ len, at_.val = new.in_off.val ∧ len.val = new.len.val ∧ Windows relas at_ len ws.val

theorem frame_parts_sound {pb : Record} {i : Std.Usize} {sec : Fresh} {records : Slice bald_input_fingerprint.FdeRec} {relas : Slice (Std.U64 × Std.U64)}
    {fields} {blob : Std.Usize} {parts all : alloc.vec.Vec PatchSec} {hash_ windows_ : Std.U64} (old : PlanStep.Hashed pb i hash_ windows_)
    (run : frame_parts pb (i,sec) records relas fields blob parts = ok (some (),all)) :
    ∃ made : List (List PatchSec), all.val = parts.val ++ made.flatten ∧ made.length = min records.val.length pb.fdes.val.length ∧
      ∀ (k : Nat) m, made[k]? = some m → ∃ new old, records.val[k]? = some new ∧ pb.fdes.val[k]? = some old ∧ Made relas.val fields blob sec hash_ windows_ new old m := by
  unfold frame_parts at run
  step_ run as it ei
  step_ run as zip ez
  have starts : zip.fst.slice = records ∧ zip.fst.i = 0 ∧ zip.snd.slice.val = pb.fdes.val ∧ zip.snd.i = 0 := by
    unfold core.slice.Slice.iter at ei
    obtain rfl := ok_injective ei
    unfold core.iter.traits.iterator.Iterator.zip.trait_default core.iter.traits.iterator.Iterator.zip.default at ez
    step_ ez as b eb
    obtain rfl := ok_injective ez
    simp [alloc.vec.IntoIteratorSharedVec.into_iter] at eb
    unfold core.slice.Slice.iter at eb
    obtain rfl := ok_injective eb
    exact ⟨rfl,rfl,Slice.from_val _ _,rfl⟩
  unfold frame_parts_loop at run
  have ends := PartialLoop.returns
    (fun x : core.iter.adapters.zip.Zip (core.slice.iter.Iter bald_input_fingerprint.FdeRec) (core.slice.iter.Iter bald_input_cache_fingerprint.FdeBlobRec) ×
        alloc.vec.Vec PatchSec => ∃ made : List (List PatchSec), x.1.fst.slice = records ∧ x.1.snd.slice.val = pb.fdes.val ∧
      x.1.fst.i = made.length ∧ x.1.snd.i = made.length ∧ made.length ≤ min records.val.length pb.fdes.val.length ∧ x.2.val = parts.val ++ made.flatten ∧
      ∀ (k : Nat) m, made[k]? = some m → ∃ new old, records.val[k]? = some new ∧ pb.fdes.val[k]? = some old ∧ Made relas.val fields blob sec hash_ windows_ new old m)
    (fun r => ∀ all, r = (some (),all) → ∃ made : List (List PatchSec), all.val = parts.val ++ made.flatten ∧
      made.length = min records.val.length pb.fdes.val.length ∧
      ∀ (k : Nat) m, made[k]? = some m → ∃ new old, records.val[k]? = some new ∧ pb.fdes.val[k]? = some old ∧ Made relas.val fields blob sec hash_ windows_ new old m)
    ?_ ⟨[],starts.1,starts.2.2.1,starts.2.1,starts.2.2.2,by simp,by simp,by simp⟩ run
  · exact ends all rfl
  rintro ⟨zip,all⟩ r ⟨made,s1,s2,i1,i2,le,sum,each⟩ body
  dsimp only at s1 s2 i1 i2 sum
  unfold frame_parts_loop.body core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next at body
  step_ body as ⟨found,zip'⟩ ef
  step_ ef as ⟨a,fst'⟩ ea
  have ra := PartialLoop.next_element _ ea
  rw [s1,i1] at ra
  cases a with
  | none =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
    have := (ra.2.1 rfl).1
    exact ⟨made,sum,by omega,each⟩
  | some new =>
    step_ ef as ⟨b,snd'⟩ eb
    have rb := PartialLoop.next_element _ eb
    rw [i2] at rb
    cases b with
    | none =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
      obtain rfl := ok_injective body
      rintro _ ⟨⟩
      have := (rb.2.1 rfl).1
      rw [s2] at this
      exact ⟨made,sum,by omega,each⟩
    | some old_ =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (ok_injective ef)
      have a_ := ra.2.2 _ rfl
      have b_ := rb.2.2 _ rfl
      rw [s2] at b_
      have la := (List.getElem?_eq_some_iff.mp a_.1).1
      have lb := (List.getElem?_eq_some_iff.mp b_.1).1
      -- The loop goes on with the parts `m` of this record.
      have on {m : List PatchSec} {v : alloc.vec.Vec PatchSec} (h : v.val = all.val ++ m) (is : Made relas.val fields blob sec hash_ windows_ new old_ m) :
          ∃ made : List (List PatchSec), fst'.slice = records ∧ snd'.slice.val = pb.fdes.val ∧
            fst'.i = made.length ∧ snd'.i = made.length ∧ made.length ≤ min records.val.length pb.fdes.val.length ∧ v.val = parts.val ++ made.flatten ∧
            ∀ (k : Nat) m, made[k]? = some m → ∃ new old, records.val[k]? = some new ∧ pb.fdes.val[k]? = some old ∧ Made relas.val fields blob sec hash_ windows_ new old m := by
        refine ⟨made ++ [m],ra.1,by rw [rb.1]; exact s2,by rw [a_.2]; simp,by rw [b_.2]; simp,by simp; omega,by rw [h,sum]; simp,fun k t at' => ?_⟩
        rcases Nat.lt_trichotomy k made.length with lt | rfl | gt
        · rw [List.getElem?_append_left lt] at at'
          exact each k t at'
        · simp at at'
          subst at'
          exact ⟨_,_,a_.1,b_.1,is⟩
        · rw [List.getElem?_eq_none (by simp; omega)] at at'
          cases at'
      change (if (new.in_off != old_.in_off) = true then _ else if (new.len != old_.len) = true then _ else _) = ok r at body
      split at body
      · obtain rfl := ok_injective body; rintro _ ⟨⟩
      rename_i same
      split at body
      · obtain rfl := ok_injective body; rintro _ ⟨⟩
      rename_i same'
      simp only [bne_iff_ne,ne_eq,Decidable.not_not] at same same'
      cases placed : old_.out_off with
      | none =>
        rw [placed] at body
        obtain rfl := ok_injective body
        exact on (m := []) (by simp) ⟨same,same',by rw [placed]⟩
      | some place =>
        rw [placed] at body
        dsimp only at body
        step_ body as at_ ew
        obtain rfl := ok_injective ew
        step_ body as len ew
        obtain rfl := ok_injective ew
        step_ body as ws ew
        rcases ws with _ | ws <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
        · step_ body as c ec
          obtain rfl := ok_injective ec
          obtain rfl := ok_injective body
          rintro _ ⟨⟩
        step_ body as ⟨h1,h2⟩ eh
        step_ body as size es
        obtain rfl := ok_injective es
        step_ body as src er
        step_ body as union eu
        obtain rfl := ok_injective eu
        step_ body as more ep
        obtain rfl := ok_injective body
        have wide (x : Std.U32) : (UScalar.cast .Usize x).val = x.val := by simp
        refine on (PartialLoop.pushed _ ep) ⟨same,same',?_⟩
        rw [placed]
        exact ⟨_,_,ws,rfl,rfl,PlanStep.hashes_sound old eh,rfl,by simp,by rw [← wide new.in_off]; exact PlanParts.sum er (by simp),rfl,
          _,_,wide _,wide _,frame_windows_sound ew⟩

/-- The width of the field that a relocation of an unwind record writes. -/
def width : bald_elf_types.Arch → Nat → Option Nat
  | .X86_64,t => if t ∈ [1,24] then some 8 else if t ∈ [2,4,10,11] then some 4 else none
  | .Aarch64,t => if t ∈ [257,260] then some 8 else if t ∈ [258,261] then some 4 else none
  | .Riscv64,t => if t = 2 then some 8 else if t ∈ [1,57] then some 4 else none
  | _,_ => none

variable [Calls σ]

/-- The field that a relocation record of 24 bytes writes: its offset and its width. -/
def Field (arch : bald_elf_types.Arch) (row : Std.Array Std.U8 24#usize) (f : Std.U64 × Std.U64) : Prop :=
  ∃ kind, bald_binary_read.read_u32_le row.to_slice 8#usize = ok (some kind) ∧ width arch kind.val = some f.2.val ∧
    bald_binary_read.read_u64_le row.to_slice 0#usize = ok (some f.1)

/-- What a round of `frame_fields` keeps up: the fields are those of the rows so far. -/
private def Kept (arch : bald_elf_types.Arch) (rows : Slice (Std.Array Std.U8 24#usize)) :
    ControlFlow (core.slice.iter.Iter (Std.Array Std.U8 24#usize) × alloc.vec.Vec (Std.U64 × Std.U64)) (Option (alloc.vec.Vec (Std.U64 × Std.U64))) → Prop
  | cont x => x.1.slice = rows ∧ List.Forall₂ (Field arch) (rows.val.take x.1.i) x.2.val
  | done r => ∀ f, r = some f → List.Forall₂ (Field arch) rows.val f.val

theorem frame_fields_sound {arch} {rela : Slice Std.U8} {fields} (run : frame_fields arch rela = ok (some fields)) :
    ∃ (rows : Slice (Std.Array Std.U8 24#usize)) (rest : Slice Std.U8), core.slice.Slice.as_chunks 24#usize rela = ok (rows,rest) ∧ List.Forall₂ (Field arch) rows.val fields.val := by
  unfold frame_fields at run
  step_ run as ⟨rows,rest⟩ er
  step_ run as it ei
  refine ⟨rows,rest,er,?_⟩
  have starts : it.slice = rows ∧ it.i = 0 := by
    unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at ei
    simp at ei
    subst ei
    exact ⟨rfl,rfl⟩
  unfold frame_fields_loop at run
  refine PartialLoop.returns (fun x : core.slice.iter.Iter (Std.Array Std.U8 24#usize) × alloc.vec.Vec (Std.U64 × Std.U64) =>
      x.1.slice = rows ∧ List.Forall₂ (Field arch) (rows.val.take x.1.i) x.2.val) (fun r => ∀ f, r = some f → List.Forall₂ (Field arch) rows.val f.val) ?_
    ⟨starts.1,by rw [starts.2]; exact .nil⟩ run fields rfl
  rintro ⟨it,fields⟩ r ⟨slice,sound⟩ body
  dsimp only at slice sound
  unfold frame_fields_loop.body at body
  step_ body as ⟨found,it'⟩ ef
  have reads := PartialLoop.next_element _ ef
  cases found with
  | none =>
    obtain rfl := ok_injective body
    rintro _ ⟨⟩
    have all := (reads.2.1 rfl).1
    rw [slice] at all
    rwa [List.take_of_length_le all] at sound
  | some row =>
    have there := (reads.2.2 _ rfl)
    rw [slice] at there
    have next : rows.val.take it'.i = rows.val.take it.i ++ [row] := by
      rw [there.2,List.take_add_one,there.1]; rfl
    step_ body as s es
    obtain rfl := ok_injective es
    step_ body as kind ek
    rcases kind with _ | kind <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
    · step_ body as c ec
      obtain rfl := ok_injective ec
      obtain rfl := ok_injective body
      rintro _ ⟨⟩
    -- What follows once the width `w` is known.
    have found {w : Std.U64}
        (wide : width arch kind.val = some w.val) (body : (do
          let s1 ← lift (Std.Array.to_slice row)
          let o2 ← bald_binary_read.read_u64_le s1 0#usize
          let cf1 ← core.option.Try.branch o2
          match cf1 with
          | core.ops.control_flow.ControlFlow.Continue val1 =>
            let fields1 ← alloc.vec.Vec.push fields (val1,w)
            ok (cont (it',fields1))
          | core.ops.control_flow.ControlFlow.Break residual =>
            let o3 ← core.option.FromResidual.from_residual (alloc.vec.Vec (Std.U64 × Std.U64)) residual
            ok (done o3)) = ok r) : Kept arch rows r := by
      step_ body as s es
      obtain rfl := ok_injective es
      step_ body as off eo
      rcases off with _ | off <;> (step_ body as c ec; have ec := ok_injective ec; subst ec; dsimp only at body)
      · step_ body as c ec
        obtain rfl := ok_injective ec
        obtain rfl := ok_injective body
        rintro _ ⟨⟩
      step_ body as more ep
      obtain rfl := ok_injective body
      refine ⟨reads.1.trans slice,?_⟩
      dsimp only
      rw [next,PartialLoop.pushed _ ep]
      exact List.rel_append sound (.cons ⟨kind,ek,wide,eo⟩ .nil)
    suffices h : Kept arch rows r by cases r <;> exact h
    cases arch <;> dsimp only at body <;> (try split at body) <;>
      first
        | exact found (by decide) body
        | (obtain rfl := ok_injective body; rintro _ ⟨⟩)

/-- The input's relocations of the unwind section write these fields. -/
def Fields (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (sec : Fresh) (relas : Slice (Std.U64 × Std.U64)) : Prop :=
  match sec.rela with
  | none => relas.val = []
  | some rela => ∃ bytes fields, bald_input_fingerprint.RelaRecords.bytes rela data = ok (some bytes) ∧ frame_fields fp.arch bytes = ok (some fields) ∧
      relas.val = fields.val

/-- The first relocation table of section `i`, as `unwind_parts` looks for it. -/
def table (fp : bald_input_fingerprint.Fingerprint) (i : Std.Usize) := core.iter.traits.iterator.Iterator.find.default
  (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize) unwind_parts.closure.Insts.CoreOpsFunctionFnMutTupleShared8UsizeBool
  { start := 0#usize, «end» := alloc.vec.Vec.len fp.secs } (fp,i)

/-- What the unwind section `s` adds to a plan: the parts of its records, and one that renews its hashes. -/
structure Unwound (pb : Record) (fp : bald_input_fingerprint.Fingerprint) (data : Slice Std.U8) (blob : Std.Usize) (made : List PatchSec) : Prop where
  shifts : deletes_code pb = ok false
  slack : pb.incremental = true
  parts : ∃ s i eh sec fields hash_ windows_ relas records last, pb.eh_shndx = some s ∧ bald_input_types.SectionId.index s = ok i ∧ fp.eh = some eh ∧
    eh.struct_hash = pb.eh_struct_hash ∧ eh.fdes.val.length = pb.fdes.val.length ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs i = ok sec ∧
    bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s = ok (some fields) ∧ PlanStep.Hashed pb i hash_ windows_ ∧
    (∃ found rest, table fp i = ok (found,rest) ∧ ∀ j, found = some j → ∃ t, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs j = ok t ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash j = ok t.sechash) ∧
    Fields fp data sec relas ∧ made = List.flatten records ++ [last] ∧ last.output = none ∧ PlanStep.Renews fields sec blob hash_ windows_ last ∧
    records.length = pb.fdes.val.length ∧
    ∀ (k : Nat) m, records[k]? = some m → ∃ new old, eh.fdes.val[k]? = some new ∧ pb.fdes.val[k]? = some old ∧
      Made relas.val fields blob sec hash_ windows_ new old m

open PlanStep in
theorem unwind_parts_sound {pb : Record} {fp : bald_input_fingerprint.Fingerprint} {data output : Slice Std.U8} {blob : Std.Usize}
    {parts all : alloc.vec.Vec PatchSec} (run : unwind_parts (pb,fp,data,output) blob parts = ok (some (),all)) :
    ∃ made, all.val = parts.val ++ made ∧ Unwound pb fp data blob made := by
  unfold unwind_parts at run
  step_ run as shifts es
  cases shifts with
  | true => simp at run
  | false =>
  rw [ite_eq_right (by simp)] at run
  rcases place : pb.eh_shndx with _ | s <;> rw [place] at run <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · step_ run as c ec
    obtain rfl := ok_injective ec
    exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  step_ run as i ei
  wanted run as fields ef
  step_ run as eh' ee
  have eh_ : fp.eh = eh' := by simpa [core.option.Option.as_ref] using ee
  rcases eh' with _ | eh <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · step_ run as c ec
    obtain rfl := ok_injective ec
    exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  split at run
  case isFalse => exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  rename_i slack
  step_ run as _ _a
  split at run
  · exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  split at run
  · exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  rename_i shape
  split at run
  · exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  rename_i count
  simp only [bne_iff_ne,ne_eq,Decidable.not_not] at shape count
  have count : eh.fdes.val.length = pb.fdes.val.length := by have := congrArg UScalar.val count; simpa using this
  step_ run as sec e_
  step_ run as ⟨found,rest⟩ et
  -- Both ways to have no other table, and the fields of the relocations, lead to the same end.
  have ends {relas : Slice (Std.U64 × Std.U64)} {bs : Slice bald_input_fingerprint.FdeRec} {parts1 parts2 : alloc.vec.Vec PatchSec} {h1 h2}
      (same : ∀ j, found = some j → ∃ t, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs j = ok t ∧
        alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash j = ok t.sechash)
      (written : Fields fp data sec relas) (is : bs.val = eh.fdes.val) (made : frame_parts pb (i,sec) bs relas fields blob parts = ok (some (),parts1))
      (eh2 : new_hashes pb i sec fields blob = ok (h1,h2)) (last : alloc.vec.Vec.push parts1 ⟨none,h1,h2⟩ = ok parts2) :
      ∃ made, parts2.val = parts.val ++ made ∧ Unwound pb fp data blob made := by
    obtain ⟨hash_,windows_,was⟩ := PlanStep.hashed pb i
    obtain ⟨records,sum,len,each⟩ := frame_parts_sound was made
    rw [is] at len each
    refine ⟨records.flatten ++ [⟨none,h1,h2⟩],by rw [PartialLoop.pushed _ last,sum,List.append_assoc],es,slack,
      s,i,eh,sec,fields,hash_,windows_,relas,records,_,place,ei,eh_,shape,count,e_,ef,was,⟨found,rest,et,same⟩,written,rfl,rfl,hashes_sound was eh2,by omega,each⟩
  have deref {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := Slice.from_val _ _
  have first : ∀ j, found = some j → ∃ t, alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs j = ok t ∧
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) pb.sechash j = ok t.sechash := by
    rintro j rfl
    step_ run as t e1
    step_ run as v e2
    split at run
    · exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
    · rename_i eq
      simp only [bne_iff_ne,ne_eq,Decidable.not_not] at eq
      exact ⟨t,e1,eq ▸ e2⟩
  rcases found with _ | j
  on_goal 2 =>
    step_ run as _ _a
    step_ run as _ _a
    split at run
    · exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
  all_goals
    rcases rela : sec.rela with _ | table_ <;> rw [rela] at run
    on_goal 2 =>
      wanted run as bytes eb
      wanted run as relas er
    all_goals
      step_ run as _ _a
      step_ run as _ _a
      step_ run as _ _a
      step_ run as _ _a
      wanted run as _u _a
      step_ run as ⟨u,parts1⟩ ep
      rcases u with _ | u <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
      · step_ run as c ec
        obtain rfl := ok_injective ec
        exact absurd (Prod.mk.inj (ok_injective run)).1 (by simp)
      step_ run as ⟨h1,h2⟩ eh2
      step_ run as parts2 last
      obtain rfl := (Prod.mk.inj (ok_injective run)).2
      refine ends first ?_ (deref _) ep eh2 last
      unfold Fields
      rw [rela]
      first
        | exact ⟨_,_,eb,er,deref _⟩
        | exact deref _

#print axioms frame_fields_sound
#print axioms unwind_parts_sound
#print axioms frame_windows_sound
#print axioms frame_parts_sound

end PlanFrames
