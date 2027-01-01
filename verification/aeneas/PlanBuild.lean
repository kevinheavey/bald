import PlanFrames
import PlanLoop
import PlanSizes
import PlanTables

/-! **The plan for one changed input** (`build_patch_file`). It joins what `PlanLoop`, `PlanTables`, `PlanSizes` and `PlanFrames` say about its parts. -/
open Aeneas Aeneas.Std Result bald_input_cache_patch_plan bald_input_cache_patch
open PlanParts (Record Id Fresh got)
namespace PlanBuild
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Print := bald_input_fingerprint.Fingerprint

/-- The part for the symbols whose sizes changed with their sections. -/
structure Symbols (pb : Record) (fp : Print) (data output : Slice Std.U8) (patched : Slice Bool) (blob : Std.Usize) (made : List PatchSec) : Prop where
  slack : pb.incremental = true
  shape : fp.masked_symtab_hash = pb.masked_symtab_hash ∧ fp.sym_sizes.val.length = pb.sym_sizes.val.length
  part : ∃ s i sec fields hash_ windows_ part writes each, pb.symtab_idx = some s ∧ bald_input_types.SectionId.index s = ok i ∧
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Fresh) fp.secs i = ok sec ∧
    bald_input_cache_fingerprint.PatchBlobView.hash_field_offsets pb s = ok (some fields) ∧ PlanStep.Hashed pb i hash_ windows_ ∧
    made = [part] ∧ part.output = some ⟨none,0#u64,0#usize,.FieldWrites writes⟩ ∧ PlanStep.Renews fields sec blob hash_ windows_ part ∧
    writes.val = List.flatten each ∧ each.length = fp.sym_sizes.val.length ∧
    ∀ (k : Std.Usize) m, each[k.val]? = some m → PlanSizes.Resized pb fp data i sec patched output k m

open PlanStep in
theorem symbol_part_sound {pb : Record} {fp : Print} {data output : Slice Std.U8} {patched : Slice Bool} {blob : Std.Usize} {parts all commits}
    (run : symbol_part (pb,fp,data,output) patched blob parts = ok (some commits,all)) :
    ∃ made, all.val = parts.val ++ made ∧ Symbols pb fp data output patched blob made ∧ secs_symsize_commits blob pb fp = ok (some commits) := by
  have no {α β : Type} {x y : α} {z : β} (h : ok (none,x) = ok (some z,y)) : False := absurd (Prod.mk.inj (ok_injective h)).1 (by simp)
  unfold symbol_part at run
  step_ run as c ec
  rcases place : pb.symtab_idx with _ | s <;> (rw [place] at ec; have ec := ok_injective ec; subst ec; dsimp only at run)
  · step_ run as c ec
    obtain rfl := ok_injective ec
    exact (no run).elim
  step_ run as i ei
  split at run
  case isFalse => exact (no run).elim
  rename_i slack
  split at run
  · exact (no run).elim
  rename_i masked
  split at run
  · exact (no run).elim
  rename_i count
  simp only [bne_iff_ne,ne_eq,Decidable.not_not] at masked count
  have count : fp.sym_sizes.val.length = pb.sym_sizes.val.length := by have := congrArg UScalar.val count; simpa using this
  wanted run as writes ew
  wanted run as commits' ec'
  wanted run as fields ef
  step_ run as sec e_
  step_ run as ⟨h1,h2⟩ eh
  step_ run as all' ep
  obtain ⟨same,rfl⟩ := Prod.mk.inj (ok_injective run)
  obtain rfl := Option.some.inj same
  obtain ⟨hash_,windows_,was⟩ := hashed pb i
  obtain ⟨sec',each,e',sum,len,sized⟩ := PlanSizes.size_writes_sound ew
  obtain rfl := ok_injective (e_.symm.trans e')
  exact ⟨_,PartialLoop.pushed _ ep,⟨slack,⟨masked,count⟩,s,i,sec,fields,hash_,windows_,_,writes,each,place,ei,e_,ef,was,rfl,rfl,hashes_sound was eh,sum,len,sized⟩,ec'⟩

/-- How the last link asked to check section `i`. -/
def check (pb : Record) (i : Std.Usize) := do
  let s ← bald_input_types.SectionId.from_usize_unchecked i
  bald_input_cache_fingerprint.PatchBlobView.check pb s

private theorem check_same (a b : bald_input_fingerprint.SectionCheck) :
    bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq a b = ok true ↔ a = b := by
  cases a <;> cases b <;>
    simp [bald_input_fingerprint.SectionCheck.Insts.CoreCmpPartialEqSectionCheck.eq,Discriminant.read_discriminant,bald_input_fingerprint.SectionCheck.read_discriminant]

/-- The fingerprint keeps the windows of the sections that are compared with the output. -/
theorem compared_exact {pb : Record} {i : Std.Usize} {c} (asked : check pb i = ok c) :
    build_patch_file.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call pb i = ok true ↔ c = .Output := by
  obtain ⟨s,e1,e2⟩ := got asked
  unfold build_patch_file.closure.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  simp only [e1,e2,bind_ok]
  exact check_same _ _

/-- One hash covers the sections that no patch may change. -/
theorem aggregate_exact {pb : Record} {i : Std.Usize} {c} (asked : check pb i = ok c) :
    build_patch_file.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call pb i = ok true ↔ c = .Aggregate := by
  obtain ⟨s,e1,e2⟩ := got asked
  unfold build_patch_file.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool.call
  simp only [e1,e2,bind_ok]
  exact check_same _ _

/-- **What a plan holds.** `pb` is the record of the last link, `fp` the fingerprint of the new input, and `steps` say what happens to each section. -/
structure Built (cached : CachedPatch) (c : PatchCandidate) (chash : Std.U64) (time : Option bald_input_name.NoteTime) (data : bald_input_patch_bytes.InputBytes) (output : Slice Std.U8) (file : PatchFile) (pb : Record) (fp : Print)
    (bytes : Slice Std.U8) (windows : alloc.vec.Vec bald_input_patch_spans.union.WindowUnion) (steps : List PlanLoop.Step) (tables symbols frames : List PatchSec) : Prop where
  recorded : cached.patch.val ≠ []
  record : bald_input_cache_fingerprint.decode_patch_blob cached.patch = ok (some pb)
  read : bald_input_patch_bytes.InputBytes.Insts.CoreOpsDerefDerefSliceU8.deref data = ok bytes
  fingerprint : bald_input_fingerprint.fingerprint_for_patch_reusing bytes
    (Dyn.mk (Trait := (fun _dyn => core.ops.function.Fn _dyn Std.Usize Bool)) _ build_patch_file.closure.Insts.CoreOpsFunctionFnTupleUsizeBool pb)
    pb.window_proofs = ok (some {fp with patch_windows := some windows})
  -- The headers, the names of the sections and the sections that share a hash are as before.
  count : fp.secs.val.length = pb.sechash.val.length
  arch : fp.arch = pb.arch
  -- Under `--incremental`, the input has no code that runs off the end of its section.
  runs : cached.incremental = true → bald_elf64_view.runs_on.any bytes = ok false
  headers : fp.shdr_hash = pb.shdr_hash ∧ fp.strtab_hash = pb.strtab_hash
  aggregate : bald_input_fingerprint.aggregate_hash build_patch_file.closure_1.Insts.CoreOpsFunctionFnTupleUsizeBool fp.secs.deref pb = ok pb.aggregate_hash
  data : file.data = data
  size : file.input_size.val = bytes.val.length
  branches : file.branches_changed = (fp.branch_hash != pb.branch_hash)
  -- Slot slack with other bytes than fill.
  tails : file.protected_tails.val = steps.flatMap (·.tails)
  -- The new sizes for the cache: those of the resized sections, then those of symbols.
  sizes : ∃ first more, bald_input_cache_fingerprint.PatchBlobView.section_sizes_offset pb = ok first ∧
    PlanLoop.Placed (cached.patch_file_off.val + first.val) steps ∧
    file.symsize_commits.val = ((steps.filter (·.resized)).map fun s => ⟨s.field,UScalar.cast .U32 s.sec.body.len⟩) ++ more ∧
    ((∃ s ∈ steps, s.defers .Symbols) ∧ (∃ v, secs_symsize_commits cached.patch_file_off pb fp = ok (some v) ∧ v.val = more) ∨
      (∀ s ∈ steps, ¬ s.defers .Symbols) ∧ more = [])
  note : file.note = c.fields ∧ file.entry_mtime_off = cached.entry_mtime_off ∧ file.new_chash = chash ∧ file.verified_time = time ∧ file.member_drifts = none ∧
    file.key_renames.val = []
  -- The plan's parts, in order.
  parts : file.secs.val = steps.flatMap (·.made) ++ tables ++ symbols ++ frames
  each : steps.length = fp.secs.val.length
  sound : ∀ (k : Nat) s, steps[k]? = some s → s.Sound pb fp bytes output windows.val cached.patch_file_off cached.incremental k
  tables : List.Forall₂ (PlanTables.Refreshes pb fp cached.patch_file_off) ((steps.filter fun s => s.defers .Relocations).map (·.i)) tables ∧ ∃ resized : Slice Bool, resized.val = steps.map (·.resized) ∧
    -- The words that go into the cache for relocations that name another symbol.
    ∃ words, PlanRoutes.seen file.additional_checks.val = words.flatten ∧
      List.Forall₂ (PlanTables.Settled pb fp bytes cached.patch_file_off resized cached.incremental) ((steps.filter fun s => s.defers .Relocations).map (·.i)) words
  symbols : ((∃ s ∈ steps, s.defers .Symbols) ∧ ∃ patched : Slice Bool, patched.val = steps.map (·.patched) ∧
      Symbols pb fp bytes output patched cached.patch_file_off symbols) ∨ (∀ s ∈ steps, ¬ s.defers .Symbols) ∧ symbols = []
  frames : ((∃ s ∈ steps, s.defers .Frames) ∧ PlanFrames.Unwound pb fp bytes cached.patch_file_off frames) ∨
    (∀ s ∈ steps, ¬ s.defers .Frames) ∧ frames = []

omit [Foreign σ] [Calls σ] in
private theorem arch_same {a b : bald_elf_types.Arch} (h : core.cmp.PartialEq.ne.trait_default bald_elf_types.Arch.Insts.CoreCmpPartialEqArch a b = ok false) : a = b := by
  cases a <;> cases b <;> first
    | rfl
    | simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,bald_elf_types.Arch.Insts.CoreCmpPartialEqArch.eq,
        Discriminant.read_discriminant,bald_elf_types.Arch.read_discriminant] at h

theorem build_sound {cached : CachedPatch} {c : PatchCandidate} {data : bald_input_patch_bytes.InputBytes} {chash : Std.U64} {time : Option bald_input_name.NoteTime}
    {output : Slice Std.U8} {file : PatchFile} (run : build_patch_file cached c data chash time output = ok (some file)) :
    ∃ pb fp bytes windows steps tables symbols frames, Built cached c chash time data output file pb fp bytes windows steps tables symbols frames := by
  unfold build_patch_file at run
  step_ run as empty ee
  obtain ⟨some_,run⟩ := PlanParts.otherwise run
  have recorded : cached.patch.val ≠ [] := fun h => some_ (by simpa [core.slice.Slice.is_empty,h] using ee.symm)
  asked run as pb ep
  step_ run as bytes eb
  asked run as fp ef
  step_ run as arch ea
  obtain ⟨no,run⟩ := PlanParts.otherwise run
  have arch : fp.arch = pb.arch := arch_same (by rw [ea,Bool.eq_false_iff.mpr no])
  obtain ⟨count,run⟩ := PlanParts.otherwise run
  obtain ⟨shdr,run⟩ := PlanParts.otherwise run
  obtain ⟨strtab,run⟩ := PlanParts.otherwise run
  simp only [bne_iff_ne,ne_eq,Decidable.not_not] at shdr strtab
  have count : fp.secs.val.length = pb.sechash.val.length := by
    simp only [bne_iff_ne,ne_eq,Decidable.not_not] at count
    have := congrArg UScalar.val count; simpa using this
  split at run
  on_goal 1 =>
    step_ run as own eo
    obtain ⟨no,run⟩ := PlanParts.otherwise run
    have runs : cached.incremental = true → bald_elf64_view.runs_on.any bytes = ok false := fun _ => by rw [eo,Bool.eq_false_iff.mpr no]
  on_goal 2 =>
    rename_i no
    have runs : cached.incremental = true → bald_elf64_view.runs_on.any bytes = ok false := fun h => absurd h no
  all_goals
    step_ run as sum es
    obtain ⟨aggregate,run⟩ := PlanParts.otherwise run
    simp only [bne_iff_ne,ne_eq,Decidable.not_not] at aggregate
    rcases there : fp.patch_windows with _ | windows <;> rw [there] at run <;> dsimp only [core.option.Option.take] at run <;>
      (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
    · simp [core.option.FromResidual.from_residual] at run
    asked run as plan epl
    step_ run as ⟨u,c1,c2,d,secs⟩ et
    step_ run as o eo
    rcases u with u | _ <;> (have eo := ok_injective eo; subst eo; step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
    on_goal 2 => simp [core.option.FromResidual.from_residual] at run
    -- The end, for each way to have symbols and unwind records.
    obtain ⟨steps,len,sums,⟨first,e1st,placed⟩,sound⟩ := PlanLoop.sections_sound epl
    obtain ⟨⟨tables,more,renewed⟩,words,said,settled⟩ := PlanTables.relocation_parts_sound et
    have deref {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := Slice.from_val _ _
    have ends {symbols frames : List PatchSec} {more_ : List SymbolSizeCommit} (parts : file.secs.val = secs.val ++ symbols ++ frames) 
        (same : file.data = data ∧ file.input_size = UScalar.cast .U64 bytes.len ∧ file.branches_changed = (fp.branch_hash != pb.branch_hash) ∧
          file.protected_tails = plan.protected_tails ∧ file.note = c.fields ∧ file.entry_mtime_off = cached.entry_mtime_off ∧ file.new_chash = chash ∧
          file.verified_time = time ∧ file.member_drifts = none ∧ file.key_renames.val = [])
        (checks : file.additional_checks = c1)
        (sizes : file.symsize_commits.val = plan.sizes.val ++ more_ ∧
          (plan.symbols = true ∧ (∃ v, secs_symsize_commits cached.patch_file_off pb {fp with patch_windows := none} = ok (some v) ∧ v.val = more_) ∨
            ¬ plan.symbols = true ∧ more_ = []))
        (one : (plan.symbols = true ∧ Symbols pb {fp with patch_windows := none} bytes output plan.patched.deref cached.patch_file_off symbols) ∨
          ¬ plan.symbols = true ∧ symbols = [])
        (two : (plan.frames = true ∧ PlanFrames.Unwound pb {fp with patch_windows := none} bytes cached.patch_file_off frames) ∨ ¬ plan.frames = true ∧ frames = []) :
        ∃ pb fp bytes windows steps tables symbols frames, Built cached c chash time data output file pb fp bytes windows steps tables symbols frames := by
      refine ⟨pb,{fp with patch_windows := none},bytes,windows,steps,tables,symbols,frames,recorded,ep,eb,?_,count,arch,runs,⟨shdr,strtab⟩,aggregate ▸ es,same.1,
        by rw [same.2.1]; simp,same.2.2.1,by rw [same.2.2.2.1]; exact sums.tails,
        ⟨first,more_,e1st,placed,by rw [sizes.1,sums.sizes],
          sizes.2.imp (fun h => ⟨sums.symbols.mp h.1,h.2⟩) (fun h => ⟨fun s m d => h.1 (sums.symbols.mpr ⟨s,m,d⟩),h.2⟩)⟩,same.2.2.2.2,?_,len,sound,
        ⟨sums.relocations ▸ renewed,plan.resized.deref,?_,words,by rw [checks,said]; simp [PlanRoutes.seen],sums.relocations ▸ settled⟩,?_,?_⟩
      · rw [ef]; cases fp; dsimp only at there; rw [there]
      · rw [parts,more,sums.parts]
      · rw [deref,sums.resized]; simp
      · refine one.imp (fun h => ⟨sums.symbols.mp h.1,_,by rw [deref,sums.patched]; simp,h.2⟩) (fun h => ⟨fun s m d => h.1 (sums.symbols.mpr ⟨s,m,d⟩),h.2⟩)
      · refine two.imp (fun h => ⟨sums.frames.mp h.1,h.2⟩) (fun h => ⟨fun s m d => h.1 (sums.frames.mpr ⟨s,m,d⟩),h.2⟩)
    split at run
    on_goal 1 =>
      step_ run as ⟨w,secs1⟩ e1
      rcases w with _ | commits <;> (step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
      · simp [core.option.FromResidual.from_residual] at run
      obtain ⟨made,sum1,is,wrote⟩ := symbol_part_sound e1
      step_ run as _ _a
      step_ run as commits' ex
      have ex := PlanLoop.extended rfl (.ofVec commits) ex
    all_goals
      split at run
      on_goal 1 =>
        rename_i frames_
        step_ run as ⟨w,secs2⟩ e2
        step_ run as o eo
        rcases w with u' | _ <;> (have eo := ok_injective eo; subst eo; step_ run as c ec; have ec := ok_injective ec; subst ec; dsimp only at run)
        on_goal 2 => simp [core.option.FromResidual.from_residual] at run
        obtain ⟨made',sum2,is'⟩ := PlanFrames.unwind_parts_sound e2
        step_ run as _ _a
        step_ run as size ez
        obtain rfl := ok_injective ez
        obtain rfl := Option.some.inj (ok_injective run)
      on_goal 2 =>
        rename_i frames_
        step_ run as _ _a
        step_ run as size ez
        obtain rfl := ok_injective ez
        obtain rfl := Option.some.inj (ok_injective run)
      all_goals
        first
          | exact ends (by rw [sum2,sum1]) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨ex,.inl ⟨by assumption,_,wrote,rfl⟩⟩ (.inl ⟨by assumption,is⟩) (.inl ⟨frames_,is'⟩)
          | exact ends (symbols := []) (by rw [sum2]; simp) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨(List.append_nil _).symm,.inr ⟨by assumption,rfl⟩⟩ (.inr ⟨by assumption,rfl⟩) (.inl ⟨frames_,is'⟩)
          | exact ends (frames := []) (by rw [sum1]; simp) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨ex,.inl ⟨by assumption,_,wrote,rfl⟩⟩ (.inl ⟨by assumption,is⟩) (.inr ⟨frames_,rfl⟩)
          | exact ends (symbols := []) (frames := []) (by simp) ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ rfl ⟨(List.append_nil _).symm,.inr ⟨by assumption,rfl⟩⟩ (.inr ⟨by assumption,rfl⟩) (.inr ⟨frames_,rfl⟩)

#print axioms symbol_part_sound
#print axioms compared_exact
#print axioms aggregate_exact
#print axioms build_sound

end PlanBuild
