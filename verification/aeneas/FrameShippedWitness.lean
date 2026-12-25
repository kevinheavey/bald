import FrameServedWitness
import FrameShipped

/-! The hypotheses about `write_eh_frame` can hold together: a stage that runs it on the link of `FrameServedWitness`. -/
open Aeneas Aeneas.Std Result
open bald_output_apply_eh BaldStage LinkReference LinkReference.Frames
open FrameSections (Image bytes place)
namespace FrameShippedWitness

/-- The crates that `bald-output-apply-eh` calls. What no hypothesis is about fails. -/
inductive Modeled

instance : Foreign Modeled := ⟨Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit,Unit⟩

/-- The number that the sort gets for an item. -/
noncomputable def weight {T F : Type} (inst : core.ops.function.Fn F T Std.U64) (f : F) (x : T) : Nat :=
  open Classical in if h : ∃ k, inst.call f x = ok k then h.choose.val else 0

theorem weight_is {T F : Type} {inst : core.ops.function.Fn F T Std.U64} {f : F} {x : T} {k : Std.U64} (h : inst.call f x = ok k) : weight inst f x = k.val := by
  have some_ : ∃ k, inst.call f x = ok k := ⟨k,h⟩
  unfold weight
  rw [dite_eq_left some_]
  have := some_.choose_spec.symm.trans h
  simp only [ok.injEq] at this
  rw [this]

theorem bound {α β : Type} {m : Result α} {k : α → Result β} {r : β} : (do let x ← m; k x) = ok r ↔ ∃ x, m = ok x ∧ k x = ok r := by
  constructor
  · intro h; obtain ⟨x,is,h⟩ := FrameSections.unbind h; exact ⟨x,is,h⟩
  · rintro ⟨x,rfl,h⟩; simpa using h

def far : _root_.bald_eh_frame_hdr.Far → bald_output_apply_eh.bald_eh_frame_hdr.Far
  | .Frames => .Frames
  | .Code a => .Code a
  | .Record => .Record

theorem ok_same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- `write_records` and the header are the shipped ones, as `Same` asks. -/
noncomputable instance : Calls Modeled where
  function0 _ _ inst _ rows f := ok (.from (rows.val.mergeSort fun x y => weight inst f x ≤ weight inst f y) (by rw [List.length_mergeSort]; exact rows.property))
  function1 W B par out base frames table count := do
    let (r,out') ← _root_.bald_eh_frame_hdr.write W B par out base frames table count
    ok ((match r with | .Ok x => .Ok x | .Err e => .Err (far e)),out')
  function2 _ := ok ()
  function3 _ := ok ()
  function4 _ _ _ := fail .panic
  function5 _ := ok false
  function6 par _ header preserve out := do
    let (r,out') ← _root_.bald_output_eh_record.runs.write_records (σ := FrameWrittenWitness.Modeled) par FrameWrittenWitness.context header preserve out
    ok ((match r with | .Ok (rows,_) => .Ok (rows,.new _) | .Err _ => .Err ()),out')
  function7 _ _ _ _ _ _ := fail .panic
  function8 rows := open Classical in if (rows.val.map (·.1.val)).Nodup then ok rows else fail .panic

def names : bald_output_apply_eh.bald_resolve_types.Resolution :=
  { lld_symbol_ranks := .new _, lazy_definitions := .new _, lazy_default_versions := .new _, name_hash_keys := (), globals := .new _, values := (),
    file_globals := .new _, shards := ⟨.new _,none⟩, start_stop_defined := .new _, start_stop_renamed := .new _, linker_aliases := .new _, defsym_aliases := .new _,
    has_common := false, mixed_tls := false, undefined := .new _, undefined_tail := 0#usize, positional_history := .new _, strong_dynamic_references := .new _,
    absolute_assigned := .new _, fixed_assigned := .new _, moving_absolute_assigned := .new _, script_symbols := .new _, dso_name_globals := .new _,
    rejected_symbols := (), active_script_provides := .Resolved, script_locals := ⟨[]⟩, inherited_version_nodes := none, original_script_defs := ⟨[]⟩,
    discarded_dynamic_sizes := ⟨[]⟩, excluded_visibility := none, gc_parents := none, gc_dead_globals := .new _, undefined_assigned := .new _,
    script_sections := none, cross_ref_sections := none, debug_unwraps := .new _ }

/-- `.eh_frame` at 0x2000, and `.eh_frame_hdr` after it in the file. -/
def osec : bald_output_apply_eh.bald_layout_merge_types.OutputSection :=
  { «name» := .from [] (by simp), flags := 2#u64, sh_type := 1#u32, script_command := none, align := 8#u64, size := 52#u64, entsize := 0#u64, addr := 0x2000#u64, lma := 0x2000#u64,
    offset := 0x100#u64, rank := 0#u16, mbind_node := 0#u16, inputs := (), script_name_primary := false, backend_metadata := (), script_input_policy := () }
def hdr : bald_output_apply_eh.bald_layout_merge_types.OutputSection := { osec with size := 20#u64, addr := 0x2040#u64, offset := 0x140#u64 }

def frames : bald_output_apply_eh.bald_layout_script_types.EhFrames :=
  ⟨0#u32,3#u8,(.new _ : alloc.vec.Vec _),52#u64,1#usize,0#u64,.new _,false,.All,none,none,.Gnu,false,false⟩

def layout : bald_output_apply_eh.bald_output_eh_record.EhLayout :=
  { arch := .X86_64, lld := false, outsecs := .from [osec,hdr] (by scalar_tac), sections := some ⟨0#u32,some 1#u32⟩, eh := frames, deletions := (),
    values := .from [] (by simp), symbol_flags := .from [] (by simp),
    placements := .from [] (by simp), merge := .from [] (by simp), global_flags := .from [] (by simp), resolution := names, got := (), got_addr := 0#u64, pic := false }

theorem same (par : bald_par.Par) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) :
    FrameStored.Same (σ := Modeled) par { files, layout, osec, recording := false } FrameWrittenWitness.context := by
  refine ⟨fun {header preserve old body rows} => ?_,fun {out r base f table count} => ?_,rfl,rfl,rfl⟩
  · constructor
    · rintro ⟨slots,h⟩
      obtain ⟨⟨r,out'⟩,ran,h⟩ := bound.mp h
      cases r with
      | Err e => cases congrArg Prod.fst (ok_same h)
      | Ok x =>
        obtain ⟨x,slots'⟩ := x
        have h := ok_same h
        simp only [Prod.mk.injEq,core.result.Result.Ok.injEq] at h
        obtain ⟨⟨rfl,_⟩,rfl⟩ := h
        exact ⟨slots',ran⟩
    · rintro ⟨slots,h⟩
      exact ⟨_,bound.mpr ⟨_,h,rfl⟩⟩
  · constructor
    · intro h
      obtain ⟨⟨r,out'⟩,ran,h⟩ := bound.mp h
      cases r with
      | Err e => cases congrArg Prod.fst (ok_same h)
      | Ok x =>
        obtain rfl := congrArg Prod.snd (ok_same h)
        exact ran
    · intro h
      exact bound.mpr ⟨_,h,rfl⟩

theorem sorts (par : bald_par.Par) : FrameStored.Sorts (σ := Modeled) par := by
  refine ⟨fun rows _ => ⟨_,rfl,?_,?_⟩⟩
  · rw [alloc.vec.Vec.from_val]; exact List.mergeSort_perm _ _
  · rw [alloc.vec.Vec.from_val]
    refine (List.pairwise_mergeSort (fun a b c h h' => ?_) (fun a b => ?_) _).imp fun {x y} h => ?_
    · simp only [decide_eq_true_eq] at h h' ⊢; omega
    · simp only [Bool.or_eq_true,decide_eq_true_eq]; omega
    · have h := of_decide_eq_true h
      rwa [weight_is (k := x.1) rfl,weight_is (k := y.1) rfl] at h

theorem settled (par : bald_par.Par) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) (out : Image) (room : 340 ≤ (bytes out).length) :
    FrameStored.Settled (σ := Modeled) par () out files layout osec hdr FrameWrittenWitness.context where
  room := by
    refine ⟨⟨0#u32,1#u32,rfl,?_,?_⟩,by decide,by decide,by decide,?_,by simp only [osec]; scalar_tac,rfl,rfl,.inl rfl,rfl⟩
    · simp [SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index,bald_layout_merge_types.OutputSectionId.index,layout,Slice.index_usize]
    · simp [SliceOutputSection.Insts.CoreOpsIndexIndexOutputSectionIdOutputSection.index,bald_layout_merge_types.OutputSectionId.index,layout,Slice.index_usize]
    · exact ⟨by change 0x100+52 ≤ _; omega,by change 0x140+(12+8*1) ≤ _; omega⟩
  alone := ⟨(),rfl,rfl⟩
  same := same par files
  sorts := sorts par
  linked := FrameWrittenWitness.linked.toLinked
  shared := FrameWrittenWitness.shared
  fixed := FrameWrittenWitness.static
  whole := fun _ h => by cases h
  wants := rfl
  first := rfl
  short := by decide
  apart := .inl (by decide)

/-- The writer gets the file as a slice. -/
def image (b : ByteArray) (few : b.size ≤ Std.Usize.max) : Image :=
  { bytes := { ptr := .from (b.data.toList.map fun x => ⟨x.toBitVec⟩) (by rw [List.length_map,Array.length_toList]; exact few), len := 0#usize, borrow := () } }

theorem image_bytes (b : ByteArray) (few : b.size ≤ Std.Usize.max) : bytes (image b few) = b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8) := Slice.from_val _ _

theorem image_is (b : ByteArray) (few : b.size ≤ Std.Usize.max) : FrameShipped.Is b (bytes (image b few)) := by
  have all := image_bytes b few
  refine ⟨by rw [all,List.length_map,Array.length_toList]; rfl,fun k x at_ => ?_⟩
  rw [all,List.getElem?_map] at at_
  obtain ⟨y,here,rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp here
  have lt' : k < b.size := by rw [Array.length_toList] at lt; exact lt
  unfold Relr.Elf.bytes
  rw [dite_eq_left lt',← is]
  rfl

theorem file_is (l : List Std.U8) : FrameShipped.Is (LinkBytes.bytes l) l := by
  refine ⟨by simp [LinkBytes.bytes],fun k x at_ => ?_⟩
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [FrameCollected.byte l k lt,is]

/-- Stage 88 for this link: it runs `write_eh_frame` on a file that a slice can hold, and gives back what that leaves. -/
noncomputable def rewrite (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) (old : ByteArray) : Option ByteArray :=
  open Classical in if h : ∃ few after, write_eh_frame (σ := Modeled) par () preserve (image old few) files layout = ok (.Ok (),after) then
    some (LinkBytes.bytes (bytes h.choose_spec.choose)) else none

theorem rewrites {par : bald_par.Par} {preserve : Bool} {files : Slice bald_output_apply_eh.bald_input_types.ObjectFile} {old new : ByteArray} :
    rewrite par preserve files old = some new ↔
      ∃ few after, write_eh_frame (σ := Modeled) par () preserve (image old few) files layout = ok (.Ok (),after) ∧ new = LinkBytes.bytes (bytes after) := by
  unfold rewrite
  constructor
  · intro h
    split at h
    · rename_i is
      exact ⟨is.choose,is.choose_spec.choose,is.choose_spec.choose_spec,(Option.some.inj h).symm⟩
    · cases h
  · rintro ⟨few,after,ran,rfl⟩
    have is : ∃ few after, write_eh_frame (σ := Modeled) par () preserve (image old few) files layout = ok (.Ok (),after) := ⟨few,after,ran⟩
    rw [dite_eq_left is]
    have := is.choose_spec.choose_spec.symm.trans ran
    simp only [ok.injEq,Prod.mk.injEq,true_and] at this
    rw [this]

variable {ρ : Type} [_root_.bald_output_apply_types.Foreign ρ]
local notation "Out" => _root_.bald_output_apply_types.bald_layout_merge_types.OutputSection

theorem calls {s : Stages ρ} {p : BaldStage.Program ρ} {o : Sections} {a : Addresses} {par : bald_par.Par} {preserve : Bool} {files : Slice bald_output_apply_eh.bald_input_types.ObjectFile}
    (runs : s.rewrite p o a = rewrite par preserve files) (fits : a.finish ≤ Std.Usize.max) : FrameShipped.Calls_ (σ := Modeled) s p o a par () preserve files layout := by
  refine ⟨fits,fun {old new} ran => ?_,fun old _ few => ⟨image old few,image_is old few,fun new ran => ?_,fun ⟨after,ran⟩ => ?_⟩⟩
  · rw [runs] at ran
    exact (rewrites.mp ran).1
  · rw [runs] at ran
    obtain ⟨_,after,done_,rfl⟩ := rewrites.mp ran
    exact ⟨after,done_,file_is _⟩
  · rw [runs,rewrites.mpr ⟨few,after,ran,rfl⟩]
    rfl

/-- **All of `Shipped` holds for such a stage**, whatever its other parts do, if layout has both sections where `write_eh_frame` gets them. -/
theorem shipped {s : Stages ρ} {p : BaldStage.Program ρ} {o : Sections} {a : Addresses} {par : bald_par.Par} {preserve : Bool} {files : Slice bald_output_apply_eh.bald_input_types.ObjectFile}
    (runs : s.rewrite p o a = rewrite par preserve files) (finish : 340 ≤ a.finish) (fits : a.finish ≤ Std.Usize.max) {fr hd : Out}
    (records : fr.addr = osec.addr ∧ fr.offset.val = place osec ∧ fr.size = osec.size)
    (index : hd.addr = hdr.addr ∧ hd.offset.val = place hdr ∧ hd.size.val = 20) :
    FrameShipped.Shipped (σ := Modeled) s p o a fr hd par () preserve files layout osec hdr FrameWrittenWitness.context :=
  ⟨records,index,fun out big => settled par files out (Nat.le_trans finish big),calls runs fits⟩

/-- **The stage writes the function's record and its index into a file of 340 zeros.** -/
theorem delivers (par : bald_par.Par) (preserve : Bool) (files : Slice bald_output_apply_eh.bald_input_types.ObjectFile) {fr hd : Out}
    (records : fr.addr = osec.addr ∧ fr.offset.val = place osec) (index : hd.addr = hdr.addr ∧ hd.offset.val = place hdr ∧ hd.size.val = 20) :
    ∃ new, rewrite par preserve files ⟨Array.replicate 340 0⟩ = some new ∧
      FrameClaims.Stored fr hd (FrameRecords.pieces FrameObject.places [FrameObject.record]) new := by
  have few : (⟨Array.replicate 340 0⟩ : ByteArray).size ≤ Std.Usize.max := by simp [ByteArray.size]; scalar_tac
  have long_ := (image_is _ few).1
  have link : FrameStored.Link (σ := Modeled) par () (image _ few) files layout osec hdr FrameWrittenWitness.context (FrameRecords.pieces FrameObject.places [FrameObject.record]) := by
    obtain ⟨places,sources⟩ := FrameServedWitness.sourced
    exact ⟨settled par files _ (by rw [← long_]; simp [ByteArray.size]),⟨places,sources,by decide,by decide⟩⟩
  have spread : FrameStored.Spread osec.addr.val hdr.addr.val (FrameRecords.pieces FrameObject.places [FrameObject.record]) := ⟨by decide,by decide⟩
  have fits_ : ∀ r ∈ FrameClaims.needed osec.addr.val hdr.addr.val (FrameRecords.pieces FrameObject.places [FrameObject.record]), r.Fits := by
    have all : ((FrameClaims.needed osec.addr.val hdr.addr.val (FrameRecords.pieces FrameObject.places [FrameObject.record])).all fun r =>
        match Frames.relative r.dest r.base with | .ok _ => true | .error _ => false) = true := by decide
    intro r m
    have := List.all_eq_true.mp all r m
    unfold FrameClaims.Distance.Fits
    cases h : Frames.relative r.dest r.base with
    | ok w => exact ⟨w,rfl⟩
    | error _ => simp [h] at this
  obtain ⟨after,ran⟩ := FrameStored.completed (preserve := preserve) link spread fits_
  refine ⟨LinkBytes.bytes (bytes after),rewrites.mpr ⟨few,after,ran,rfl⟩,?_⟩
  refine (FrameStored.stored link spread records index (fun i lt => ?_) ran (file_is _).2).1
  have small : i < 52 := lt
  rw [image_bytes]
  change (List.map _ (Array.replicate 340 (0 : UInt8)).toList)[0x100+i]? = _
  rw [Array.toList_replicate,List.map_replicate,List.getElem?_replicate,ite_eq_left (by omega)]
  rfl

#print axioms shipped
#print axioms delivers
end FrameShippedWitness
