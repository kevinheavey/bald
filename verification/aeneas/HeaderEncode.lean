import HeaderParts
import HeaderRest

/-! What the numbers in a PE header say if all of them fit their fields. The checks come before the first byte is written. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderParts
namespace HeaderEncode
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- A run that succeeds has steps that do. -/
theorem got {α β : Type} {m : Result α} {f : α → Result β} {z : β} (h : (do let x ← m; f x) = ok z) : ∃ x, m = ok x ∧ f x = ok z := by
  change Aeneas.Std.bind m f = ok z at h
  cases m with
  | ret a => exact ⟨a,rfl,by simpa only [bind_ok] using h⟩
  | vis => simp at h
  | div => simp at h

/-- Changing an error does not make a value. -/
theorem kept {T E F O : Type} {c : core.ops.function.FnOnce O E F} {x : core.result.Result T E} {f : O} {v : T}
    (h : core.result.Result.map_err c x f = ok (.Ok v)) : x = .Ok v := by
  cases x with
  | Ok a => simpa [core.result.Result.map_err] using h
  | Err e =>
    unfold core.result.Result.map_err at h
    obtain ⟨y,_,h⟩ := got h
    simp at h

theorem fitted {v : Std.U64} {x : Std.U32} (h : core.convert.num.TryFromU32U64.try_from v = ok (.Ok x)) : x.val = v.val := by
  obtain ⟨r,run,⟨y,rfl,is⟩ | ⟨⟨e,rfl⟩,_⟩⟩ := narrowed v
  · rw [run] at h; simp at h; rw [← h]; exact is
  · rw [run] at h; simp at h

theorem field {v : Std.U64} {n : Str} {x : Std.U32} (h : u32_field v n = ok (.Ok x)) : x.val = v.val := by
  unfold u32_field at h
  obtain ⟨r,run,h⟩ := got h
  rw [kept h] at run
  exact fitted run

/-- The words of a wide directory. -/
def word (a : Std.Array Std.U64 2#usize) (i : Nat) : Nat := (a.val.getD i 0#u64).val

private theorem reads {n : Std.Usize} (a : Std.Array Std.U64 n) (i : Std.Usize) (x : Std.U64) (lt : i.val < n.val) (h : Array.index_usize a i = ok x) :
    x = a.val.getD i.val 0#u64 := by
  have len : a.val.length = n.val := by simp
  obtain ⟨y,run,is⟩ := Straight.result (Array.index_usize_spec a i (by simpa using lt))
  rw [run] at h
  simp at h
  subst h
  rw [is]; simp [List.getD,len,lt]

/-- An empty directory has address zero, whatever the plan says. -/
def Says (b : Std.Array Std.U32 2#usize) (r s : Nat) : Prop := (size b).val = s ∧ (rva b).val = if s = 0 then 0 else r

theorem directory_says {a : Std.Array Std.U64 2#usize} {n : Str} {b : Std.Array Std.U32 2#usize} (h : encoded_directory a n = ok (.Ok b)) :
    Says b (word a 0) (word a 1) := by
  unfold encoded_directory at h
  obtain ⟨r,hr,h⟩ := got h
  obtain ⟨s,hs,h⟩ := got h
  have hr := reads a 0#usize r (by simp) hr
  have hs := reads a 1#usize s (by simp) hs
  have r0 : word a 0 = r.val := by unfold word; rw [hr]; rfl
  have s0 : word a 1 = s.val := by unfold word; rw [hs]; rfl
  rw [r0,s0]
  by_cases z : s = 0#u64
  · rw [ite_eq_left z] at h
    simp at h
    subst h; subst z
    exact ⟨by simp [size,Array.repeat],by simp [rva,Array.repeat]⟩
  · rw [ite_eq_right z] at h
    obtain ⟨t1,e1,h⟩ := got h
    obtain ⟨t2,e2,h⟩ := got h
    cases t2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
    | Ok x =>
      rw [kept e2] at e1
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨t3,e3,h⟩ := got h
      obtain ⟨t4,e4,h⟩ := got h
      cases t4 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
      | Ok y =>
        rw [kept e4] at e3
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        simp at h
        subst h
        have z' : s.val ≠ 0 := fun e => z (UScalar.eq_of_val_eq e)
        exact ⟨by simpa [size,Array.make] using fitted e3,by rw [ite_eq_right z']; simpa [rva,Array.make] using fitted e1⟩

/-- What the header says of a section of the plan. In the file it takes up whole blocks of `block` bytes. -/
structure Told (os : bald_pe_write_plan.OutSec) (e : EncodedSection) : Prop where
  size : e.virtual_size.val = os.size.val
  rva : e.rva.val = os.rva.val
  /-- Where the plan says, if the file has anything of it. -/
  raw : ∃ raw : Std.U64, bald_pe_write_plan.OutSec.raw_size os = ok raw ∧ (raw.val = 0 → e.raw_size.val = 0) ∧
    (raw.val ≠ 0 → raw.val ≤ e.raw_size.val ∧ e.file_offset.val = os.file_off.val)

/-- Each section header is about the section that the order names at its place. -/
def Tells (outsecs : Slice bald_pe_write_plan.OutSec) (order : Slice bald_pe_write_types.OutputSectionId) (sections : List EncodedSection) : Prop :=
  ∀ (k : Nat) e, sections[k]? = some e → order.val[k]? = some e.output_index ∧ ∃ os, outsecs.val[e.output_index.val]? = some os ∧ Told os e

/-- Every section of the header is one of the output, in the order that is asked for. -/
def Listed (inputs : HeaderInputs) (c : Content) : Prop :=
  c.sections.val.length = inputs.section_order.val.length ∧ (∀ e ∈ c.sections.val, e.output_index.val < inputs.output_sections.val.length) ∧
    Tells inputs.output_sections inputs.section_order c.sections.val

/-- Whole blocks have room for what is in them. -/
theorem blocks {v a r : Std.U64} (h : align_section v a = ok (.Ok r)) : v.val ≤ r.val := by
  unfold align_section at h
  by_cases z : a = 0#u64
  · rw [ite_eq_left z] at h
    obtain ⟨_,_,h⟩ := got h
    simp at h
  rw [ite_eq_right z] at h
  obtain ⟨o,ho,h⟩ := got h
  have some_ : o = some r := by
    cases o with
    | none =>
      unfold core.option.Option.ok_or_else at h
      obtain ⟨_,_,h⟩ := got h
      simp at h
    | some x => simpa [core.option.Option.ok_or_else] using h
  subst some_
  unfold bald_arithmetic.checked_align_up at ho
  rw [ite_eq_right z] at ho
  obtain ⟨m,_,ho⟩ := got ho
  split at ho
  · simp at ho; rw [ho]
  · obtain ⟨i,_,ho⟩ := got ho
    have added := U64.checked_add_bv_spec v i
    simp at ho
    rw [ho] at added
    dsimp only at added
    omega

theorem section_told {i : bald_pe_write_types.OutputSectionId} {os : bald_pe_write_plan.OutSec} {a raw : Std.U64} {d : Bool} {e : EncodedSection}
    (size_ : bald_pe_write_plan.OutSec.raw_size os = ok raw) (room : raw.val ≤ a.val) (h : encode_section i os a d = ok (.Ok e)) : e.output_index = i ∧ Told os e := by
  unfold encode_section at h
  simp only [size_,bind_ok] at h
  obtain ⟨t1,rt1,h⟩ := got h
  cases t1 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
  | Ok t1 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨t2,rt2,h⟩ := got h
    cases t2 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
    | Ok t2 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨a',ha,h⟩ := got h
      obtain ⟨t3,rt3,h⟩ := got h
      cases t3 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
      | Ok t3 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        obtain ⟨o,ho,h⟩ := got h
        obtain ⟨t4,rt4,h⟩ := got h
        cases t4 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
        | Ok t4 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          simp at h
          rw [← h]
          refine ⟨rfl,field rt1,field rt2,raw,size_,fun z => ?_,fun nz => ?_⟩
          · have : raw = 0#u64 := UScalar.eq_of_val_eq z
            simp [this] at ha
            dsimp only
            rw [field rt3,← ha]; rfl
          · have : (raw != 0#u64) = true := by simpa using fun e : raw = 0#u64 => nz (by rw [e]; rfl)
            rw [ite_eq_left this] at ha ho
            simp at ha ho
            dsimp only
            rw [field rt3,field rt4,← ha,← ho]
            exact ⟨room,rfl⟩

private theorem sections_loop (inputs : HeaderInputs) (b : Bool) (i i1 : Std.U32) (b1 b2 : Bool) (o : Option (Slice Std.U8)) (o1 : Option bald_pe_write_types.OutputSectionId)
    (i2 i3 i4 i5 i6 : Std.U64) (a : Std.Array Std.U64 4#usize) (a1 a2 a3 a4 a5 a6 a7 : Std.Array Std.U64 2#usize) (outsecs : Slice bald_pe_write_plan.OutSec)
    (al : Std.U64) (dm : Bool) (order : Slice bald_pe_write_types.OutputSectionId) (c : Content) (n : Nat) :
    ∀ (k : Nat) (sections : alloc.vec.Vec EncodedSection) (t : Totals), order.val.length - k = n → k ≤ order.val.length → sections.val.length = k →
      (∀ e ∈ sections.val, e.output_index.val < outsecs.val.length) → Tells outsecs order sections.val →
      encode_sections_loop inputs ⟨order,k⟩ b i i1 b1 b2 o o1 i2 i3 i4 i5 i6 a a1 a2 a3 a4 a5 a6 a7 outsecs al dm sections t = ok (.Ok c) →
      c.sections.val.length = order.val.length ∧ (∀ e ∈ c.sections.val, e.output_index.val < outsecs.val.length) ∧ Tells outsecs order c.sections.val := by
  induction n with
  | zero =>
    intro k sections t left le count known told h
    unfold encode_sections_loop at h
    rw [loop.eq_def] at h
    obtain ⟨flow,step,h⟩ := got h
    have stop : core.slice.iter.IteratorSliceIter.next ⟨order,k⟩ = ok (none,⟨order,k⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,show ¬ k < order.val.length by omega]
    simp only [encode_sections_loop.body,stop,bind_ok,bind_tc_ok,uncurry] at step
    obtain ⟨u1,ru1,step⟩ := got step
    cases u1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
      rw [← step] at h; simp at h
    | Ok u1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
      obtain ⟨u2,ru2,step⟩ := got step
      cases u2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
        rw [← step] at h; simp at h
      | Ok u2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
        obtain ⟨u3,ru3,step⟩ := got step
        cases u3 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
          rw [← step] at h; simp at h
        | Ok u3 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
          obtain ⟨u4,ru4,step⟩ := got step
          cases u4 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
            rw [← step] at h; simp at h
          | Ok u4 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
            simp at step
            rw [← step] at h
            simp at h
            rw [← h]
            exact ⟨by dsimp only; omega,known,told⟩
  | succ n ih =>
    intro k sections t left le count known told h
    have lt : k < order.val.length := by omega
    unfold encode_sections_loop at h
    rw [loop.eq_def] at h
    obtain ⟨flow,step,h⟩ := got h
    have next : core.slice.iter.IteratorSliceIter.next ⟨order,k⟩ = ok (some order.val[k],⟨order,k+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,lt]
      rfl
    simp only [encode_sections_loop.body,next,bind_ok,bind_tc_ok,uncurry,bald_pe_write_types.OutputSectionId.index] at step
    obtain ⟨os,get,step⟩ := got step
    obtain ⟨w1,rw1,step⟩ := got step
    cases w1 with
    | Err e =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
      rw [← step] at h; simp at h
    | Ok w1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
      obtain ⟨raw,hraw,step⟩ := got step
      obtain ⟨w2,rw2,step⟩ := got step
      cases w2 with
      | Err e =>
        simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
        rw [← step] at h; simp at h
      | Ok w2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
        obtain ⟨⟨w3,t'⟩,_,step⟩ := got step
        cases w3 with
        | Err e =>
          simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
          rw [← step] at h; simp at h
        | Ok w3 =>
          simp only [uncurry,uncurry_apply_pair,core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
          obtain ⟨w4,rw4,step⟩ := got step
          cases w4 with
          | Err e =>
            simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at step
            rw [← step] at h; simp at h
          | Ok w4 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at step
            obtain ⟨sections',push,step⟩ := got step
            simp at step
            rw [← step] at h
            have room : sections.val.length < Std.Usize.max := by have := order.property; omega
            obtain ⟨v,run,are⟩ := Straight.result (alloc.vec.Vec.push_spec sections w4 room)
            have same : v = sections' := by rw [run] at push; simpa using push
            subst same
            obtain ⟨mine,told4⟩ := section_told hraw (blocks rw2) rw4
            have there : outsecs.val[order.val[k].val]? = some w1 := by
              have some_ : os = some w1 := by
                cases os with
                | none =>
                  unfold core.option.Option.ok_or_else at rw1
                  obtain ⟨_,_,rw1⟩ := got rw1
                  simp at rw1
                | some x => simpa [core.option.Option.ok_or_else] using rw1
              rw [some_] at get
              simpa [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq] using get
            have inside : order.val[k].val < outsecs.val.length := (List.getElem?_eq_some_iff.mp there).1
            refine ih (k+1) v t' (by omega) (by omega) (by rw [are]; simp; omega) ?_ ?_ h
            · intro e m
              rw [are] at m
              rcases List.mem_append.mp m with m | m
              · exact known e m
              · obtain rfl := List.mem_singleton.mp m
                rw [mine]; exact inside
            · intro j e is
              rw [are] at is
              by_cases old : j < sections.val.length
              · exact told j e (by rwa [List.getElem?_append_left old] at is)
              · rw [List.getElem?_append_right (by omega)] at is
                obtain ⟨z,is⟩ := List.getElem?_eq_some_iff.mp is
                have z : j = k := by simp at z; omega
                subst z
                have is : w4 = e := by simpa using is
                subst is
                exact ⟨by rw [mine]; exact List.getElem?_eq_getElem lt,w1,by rw [mine]; exact there,told4⟩

/-- Where the PE header is: after the DOS program, which a user's takes up to a multiple of eight. -/
def offset (stub : Option (Slice Std.U8)) (gnu : Bool) : Nat :=
  match stub with
  | none => if gnu then 128 else 120
  | some s => UScalar.roundUp s.val.length 8

/-- A user's DOS program has room for its own header, and leaves some in memory. -/
def Program (stub : Option (Slice Std.U8)) : Prop := ∀ s, stub = some s → 64 ≤ s.val.length ∧ s.val.length + 400 ≤ Std.Usize.max

theorem offset_run {stub : Option (Slice Std.U8)} {gnu : Bool} {p : Std.Usize} (h : pe_offset_for stub gnu = ok p) : p.val = offset stub gnu := by
  unfold pe_offset_for at h
  obtain ⟨i,hi,h⟩ := got h
  have iv : i.val = if gnu then 64 else 56 := by
    cases gnu <;> simp [lift] at hi <;> rw [← hi] <;> simp [Array.to_slice]
  obtain ⟨z,add,wadd,v⟩ := Straight.plusSize 64#usize i (by simp only [UScalar.ofNatCore_val_eq]; rw [iv]; split <;> scalar_tac)
  simp only [UScalar.ofNatCore_val_eq] at v
  simp only [add,wadd,lift,bind_ok,bind_tc_ok] at h
  cases stub with
  | none =>
    simp only [core.option.Option.map_or] at h
    have same : z = p := by simpa using h
    rw [← same,v,iv]
    unfold offset
    split <;> rfl
  | some s =>
    simp only [core.option.Option.map_or,pe_offset_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Usize,
      pe_offset_for.closure.Insts.CoreOpsFunctionFnOnceTupleShared1SliceU8Usize.call_once,core.num.Usize.next_multiple_of,UScalar.next_multiple_of] at h
    have spec := UScalar.checked_next_multiple_of_spec (Slice.len s) 8#usize
    cases o : UScalar.checked_next_multiple_of (Slice.len s) 8#usize with
    | none => rw [o] at h; simp at h
    | some n =>
      rw [o] at h spec
      have : n = p := by simpa using h
      rw [← this]
      exact spec.2

theorem offset_past {stub : Option (Slice Std.U8)} (gnu : Bool) (ok_ : Program stub) :
    64 ≤ offset stub gnu ∧ offset stub gnu + 264 ≤ Std.Usize.max ∧ HeaderRest.Before stub gnu (offset stub gnu) := by
  unfold offset HeaderRest.Before
  cases stub with
  | none => dsimp only; refine ⟨by split <;> omega,by split <;> scalar_tac,rfl⟩
  | some s =>
    obtain ⟨lo,hi⟩ := ok_ s rfl
    dsimp only
    have : s.val.length ≤ UScalar.roundUp s.val.length 8 ∧ UScalar.roundUp s.val.length 8 < s.val.length + 8 := by unfold UScalar.roundUp; omega
    omega

/-- All that the header says of the plan. -/
structure Encodes (inputs : HeaderInputs) (e : Encoded) (length : Nat) : Prop where
  place : e.pe_offset.val = offset inputs.dos_stub inputs.options.gnu_ld
  count : e.section_count.val = inputs.section_order.val.length
  room : offset inputs.dos_stub inputs.options.gnu_ld + 264 + 40 * inputs.section_order.val.length ≤ length
  entry : e.entry_rva.val = inputs.entry_rva.val
  image : e.image_end.val = inputs.image_end.val
  headers : e.headers_size.val = inputs.headers_size.val
  reloc : Says e.reloc inputs.reloc_rva.val inputs.reloc_size.val
  imports : Says e.import (inputs.import_dirs.val.getD 0 0#u64).val (inputs.import_dirs.val.getD 1 0#u64).val
  iat : Says e.iat (inputs.import_dirs.val.getD 2 0#u64).val (if (inputs.import_dirs.val.getD 1 0#u64).val = 0 then 0 else (inputs.import_dirs.val.getD 3 0#u64).val)
  exception : Says e.exception (word inputs.exception_dir 0) (word inputs.exception_dir 1)
  exports : Says e.export (word inputs.export_dir 0) (word inputs.export_dir 1)
  tls : Says e.tls (word inputs.tls_dir 0) (word inputs.tls_dir 1)
  debug : Says e.debug (word inputs.debug_dir 0) (word inputs.debug_dir 1)
  resource : Says e.resource (word inputs.resource_dir 0) (word inputs.resource_dir 1)
  load_config : Says e.load_config (word inputs.load_config_dir 0) (word inputs.load_config_dir 1)
  delay : Says e.delay (word inputs.delay_dir 0) (word inputs.delay_dir 1)
  sections : Listed inputs e.content

private theorem sections_listed {inputs : HeaderInputs} {c : Content} (h : encode_sections inputs = ok (.Ok c)) : Listed inputs c := by
  unfold encode_sections at h
  simp only [lift,bind_ok,bind_tc_ok] at h
  obtain ⟨dm,_,h⟩ := got h
  simp only [SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,core.slice.Slice.iter,bind_ok,bind_tc_ok] at h
  exact sections_loop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ c _ 0 _ _ rfl (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity]) (by simp [alloc.vec.Vec.with_capacity]) (by simp [Tells,alloc.vec.Vec.with_capacity]) h

set_option maxHeartbeats 2000000 in
theorem encode_says {len : Std.Usize} {inputs : HeaderInputs} {e : Encoded} (program : Program inputs.dos_stub) (h : encode len inputs = ok (.Ok e)) :
    Encodes inputs e len.val := by
  unfold encode at h
  obtain ⟨p,rp,h⟩ := got h
  have pv := offset_run rp
  obtain ⟨past,fits,_⟩ := offset_past inputs.options.gnu_ld program
  obtain ⟨n1,q1,h⟩ := got h
  obtain ⟨v0,rv0,h⟩ := got h
  cases v0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
  | Ok v0 =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
    obtain ⟨n2,q2,h⟩ := got h
    obtain ⟨v1,rv1,h⟩ := got h
    cases v1 with
    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
    | Ok v1 =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
      obtain ⟨i1,add,wadd,iv⟩ := Straight.plusSize p 24#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
      simp only [UScalar.ofNatCore_val_eq] at iv
      simp only [add,wadd,lift,bind_ok,bind_tc_ok] at h
      obtain ⟨o1,ro1,h⟩ := got h
      obtain ⟨v2,rv2,h⟩ := got h
      cases v2 with
      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
      | Ok v2 =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
        have need : v2.val = i1.val + 240 + 40 * inputs.section_order.val.length := by
          have some_ : o1 = some v2 := by
            cases o1 with
            | none =>
              unfold core.option.Option.ok_or_else at rv2
              obtain ⟨_,_,rv2⟩ := got rv2
              simp at rv2
            | some x => simpa [core.option.Option.ok_or_else] using rv2
          rw [some_] at ro1
          cases a : Std.Usize.checked_add i1 240#usize with
          | none => rw [a] at ro1; simp [core.option.Option.and_then] at ro1
          | some x =>
            have spec := Std.Usize.checked_add_bv_spec i1 240#usize
            rw [a] at spec ro1
            have xv : x.val = i1.val + 240 := spec.2.1
            simp only [core.option.Option.and_then,encode.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
              encode.closure_2.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,lift,bind_ok,bind_tc_ok] at ro1
            cases m : Std.Usize.checked_mul (Slice.len inputs.section_order) 40#usize with
            | none => rw [m] at ro1; simp at ro1
            | some y =>
              have spec := Std.Usize.checked_mul_bv_spec (Slice.len inputs.section_order) 40#usize
              rw [m] at spec ro1
              have yv : y.val = inputs.section_order.val.length * 40 := spec.2.1
              simp only [encode.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize,
                encode.closure_2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once] at ro1
              have sum : Std.Usize.checked_add x y = some v2 := by simpa using ro1
              have spec := Std.Usize.checked_add_bv_spec x y
              rw [sum] at spec
              have := spec.2.1
              omega
        by_cases short : len < v2
        · rw [ite_eq_left short] at h
          obtain ⟨_,_,h⟩ := got h
          obtain ⟨_,_,h⟩ := got h
          obtain ⟨_,_,h⟩ := got h
          obtain ⟨_,_,h⟩ := got h
          obtain ⟨_,_,h⟩ := got h
          obtain ⟨_,_,h⟩ := got h
          simp at h
        rw [ite_eq_right short] at h
        have short : ¬ len.val < v2.val := short
        obtain ⟨n3,q3,h⟩ := got h
        obtain ⟨v3,rv3,h⟩ := got h
        cases v3 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
        | Ok v3 =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
          obtain ⟨v4,rv4,h⟩ := got h
          cases v4 with
          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
          | Ok v4 =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
            obtain ⟨v5,rv5,h⟩ := got h
            cases v5 with
            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
            | Ok v5 =>
              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
              obtain ⟨v6,rv6,h⟩ := got h
              cases v6 with
              | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
              | Ok v6 =>
                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                obtain ⟨m0,g0,h⟩ := got h
                obtain ⟨m1,g1,h⟩ := got h
                have g0 := reads inputs.import_dirs 0#usize m0 (by simp) g0
                have g1 := reads inputs.import_dirs 1#usize m1 (by simp) g1
                obtain ⟨v7,rv7,h⟩ := got h
                cases v7 with
                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                | Ok v7 =>
                  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                  obtain ⟨m2,g2,h⟩ := got h
                  have g2 := reads inputs.import_dirs 2#usize m2 (by simp) g2
                  obtain ⟨m3,g3,h⟩ := got h
                  have g3 : m3.val = if m1.val = 0 then 0 else (inputs.import_dirs.val.getD 3 0#u64).val := by
                    by_cases z : m1 = 0#u64
                    · rw [ite_eq_left z] at g3
                      simp at g3
                      rw [← g3,z]; rfl
                    · rw [ite_eq_right z] at g3
                      rw [ite_eq_right (show ¬ m1.val = 0 from fun e => z (UScalar.eq_of_val_eq e)),reads inputs.import_dirs 3#usize m3 (by simp) g3]; rfl
                  obtain ⟨v8,rv8,h⟩ := got h
                  cases v8 with
                  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                  | Ok v8 =>
                    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                    obtain ⟨v9,rv9,h⟩ := got h
                    cases v9 with
                    | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                    | Ok v9 =>
                      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                      obtain ⟨v10,rv10,h⟩ := got h
                      cases v10 with
                      | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                      | Ok v10 =>
                        simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                        obtain ⟨v11,rv11,h⟩ := got h
                        cases v11 with
                        | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                        | Ok v11 =>
                          simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                          obtain ⟨v12,rv12,h⟩ := got h
                          cases v12 with
                          | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                          | Ok v12 =>
                            simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                            obtain ⟨v13,rv13,h⟩ := got h
                            cases v13 with
                            | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                            | Ok v13 =>
                              simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                              obtain ⟨v14,rv14,h⟩ := got h
                              cases v14 with
                              | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                              | Ok v14 =>
                                simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                                obtain ⟨v15,rv15,h⟩ := got h
                                cases v15 with
                                | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                                | Ok v15 =>
                                  simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                                  obtain ⟨v16,rv16,h⟩ := got h
                                  cases v16 with
                                  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at h
                                  | Ok v16 =>
                                    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at h
                                    simp at h
                                    rw [← h]
                                    refine ⟨?_,?_,by omega,(fitted (by rw [← kept rv3]; exact q3)),field rv4,field rv5,directory_says rv6,?_,?_,directory_says rv9,directory_says rv10,directory_says rv11,
                                      directory_says rv12,directory_says rv13,directory_says rv14,directory_says rv15,sections_listed rv16⟩
                                    · rw [← pv]
                                      obtain ⟨t,run,small,wide⟩ := Straight.result (core.convert.num.ptr_try_from_impls.TryFromU32Usize.try_from.step_spec p)
                                      have := kept rv0
                                      rw [run] at q1
                                      have same : t = .Ok v0 := by rw [← this]; simpa using q1
                                      by_cases b : p.val ≤ Std.U32.max
                                      · obtain ⟨x,is,xv⟩ := small b
                                        rw [same] at is; simp at is; rw [is]; exact xv
                                      · rw [wide (by omega)] at same; simp at same
                                    · have := kept rv1
                                      rw [this] at q2
                                      unfold U16.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar at q2
                                      split at q2 <;> rename_i b
                                      · simp at q2
                                        rw [← q2]
                                        have b : inputs.section_order.val.length ≤ 65535 := by
                                          have b : inputs.section_order.val.length ≤ Std.U16.max := by simpa [UScalar.max] using b
                                          scalar_tac
                                        simp [UScalar.cast_val_eq]; omega
                                      · simp at q2
                                    · have := directory_says rv7; rw [g0,g1] at this; exact this
                                    · have := directory_says rv8
                                      have a0 : word (Array.make 2#usize [m2,m3]) 0 = (inputs.import_dirs.val.getD 2 0#u64).val := by rw [show word (Array.make 2#usize [m2,m3]) 0 = m2.val by simp [word,Array.make],g2]; rfl
                                      have a1 : word (Array.make 2#usize [m2,m3]) 1 = m3.val := by simp [word,Array.make]
                                      rw [a0,a1,g3,g1] at this
                                      exact this

#print axioms offset_run
#print axioms encode_says

end HeaderEncode
