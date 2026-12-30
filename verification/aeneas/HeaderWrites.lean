import HeaderEncode
import EditedBytes
import IteratorStream

/-! The PE header as a whole. If the writer reports success, a loader finds every field of the options, and every data directory, where the
format puts it. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_write_headers
open HeaderStore HeaderFields HeaderParts HeaderRest HeaderEncode
namespace HeaderWrites
set_option linter.unusedSimpArgs false

private theorem equal_run (v : alloc.vec.Vec Std.U8) (a : Std.Array Std.U8 5#usize) :
    ∃ b, alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Array.eq alloc.alloc.Global core.cmp.PartialEqU8 v a = ok b := by
  have all : ∀ l : List (Std.U8 × Std.U8), ∃ b, List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) l = ok b := by
    intro l
    induction l with
    | nil => exact ⟨true,rfl⟩
    | cons p l ih =>
      obtain ⟨b,h⟩ := ih
      cases c : core.cmp.impls.PartialEqU8.eq p.1 p.2 with
      | true => exact ⟨b,by rw [List.allM]; simp only [liftFun2,c,bind_ok,bind_tc_ok]; exact h⟩
      | false => exact ⟨false,by rw [List.allM]; simp [liftFun2,c]; rfl⟩
  simp only [alloc.vec.Vec.Insts.CoreCmpPartialEqShared0Array.eq,alloc.vec.partial_eq.PartialEqVec.eq]
  split
  · exact all _
  · exact ⟨false,rfl⟩

private theorem data_run (inputs : HeaderInputs) (pe32 : Bool) (sections : Slice EncodedSection) (known : ∀ e ∈ sections.val, e.output_index.val < inputs.output_sections.val.length) :
    ∃ d, base_of_data inputs pe32 sections = ok d := by
  unfold base_of_data
  cases pe32 with
  | false => exact ⟨_,rfl⟩
  | true =>
    simp only [ite_true]
    by_cases gnu : inputs.options.gnu_ld = true
    swap
    · rw [ite_eq_right gnu]; exact ⟨_,rfl⟩
    rw [ite_eq_left gnu]
    have each : ∀ e ∈ sections.val, ∃ b, base_of_data.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared3EncodedSectionBool.call_mut inputs.output_sections e = ok (b,inputs.output_sections) := by
      intro e m
      have number : (UScalar.cast .Usize e.output_index : Std.Usize).val = e.output_index.val := by simp
      obtain ⟨os,get,_⟩ := Straight.result (Slice.index_usize_spec inputs.output_sections (UScalar.cast .Usize e.output_index) (by rw [number]; exact known e m))
      obtain ⟨b,eq⟩ := equal_run os.name (Array.make 5#usize [46#u8,100#u8,97#u8,116#u8,97#u8])
      exact ⟨b,by simp only [base_of_data.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared3EncodedSectionBool.call_mut,
        bald_pe_write_types.OutputSectionId.index,bind_ok,bind_tc_ok,get,eq]⟩
    classical
    let key : EncodedSection → Bool := fun e => if h : ∃ b, base_of_data.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared3EncodedSectionBool.call_mut inputs.output_sections e = ok (b,inputs.output_sections) then h.choose else false
    obtain ⟨j,find⟩ := IteratorStream.findOn (core.iter.traits.iterator.IteratorSliceIter EncodedSection)
      base_of_data.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared3EncodedSectionBool inputs.output_sections key (IteratorStream.slice sections) (by
        intro e m
        have h := each e m
        simp only [key,dite_eq_left h]
        exact h.choose_spec)
    have find : core.slice.iter.IteratorSliceIter.find base_of_data.closure.Insts.CoreOpsFunctionFnMutTupleShared5Shared3EncodedSectionBool ⟨sections,0⟩ inputs.output_sections =
        ok (sections.val.find? key,j) := find
    simp only [core.slice.Slice.iter,bind_ok,bind_tc_ok,find,uncurry]
    cases sections.val.find? key with
    | none => exact ⟨_,rfl⟩
    | some e => exact ⟨_,rfl⟩

/-- A machine number that means a 32-bit image. -/
def narrow_image (i : Image) : Bool := decide (i.machine.val = 0x14c)

/-- The optional header up to its last two words. -/
def optional_header (inputs : HeaderInputs) (e : Encoded) (data : Nat) : List Field :=
  sizes inputs.options.gnu_ld e ++ base (narrow_image inputs.options.image) inputs.options.image.base.val data ++ options inputs.options ++
    memory (narrow_image inputs.options.image) inputs.options.image

/-- Where the last two words and the data directories are in the optional header. -/
def tail (inputs : HeaderInputs) : Nat := if narrow_image inputs.options.image then 88 else 104

private theorem optional_header_ends (inputs : HeaderInputs) (e : Encoded) (data : Nat) : ∀ f ∈ optional_header inputs e data, f.1 + f.2.1 ≤ tail inputs := by
  unfold optional_header tail
  cases narrow_image inputs.options.image <;> simp [sizes,base,options,memory]

private theorem directories_end (e : Encoded) : ∀ f ∈ directories e, f.1 + f.2.1 ≤ 136 := by
  have one : ∀ i a, i ≤ 15 → ∀ f ∈ directory i a, f.1 + f.2.1 ≤ 136 := by
    intro i a le f m
    simp only [directory,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl <;> dsimp only <;> omega
  have maybe : ∀ i a, i ≤ 15 → ∀ f ∈ HeaderParts.optional i a, f.1 + f.2.1 ≤ 136 := by
    intro i a le f m
    unfold HeaderParts.optional at m
    split at m
    · simp at m
    · exact one i a le f m
  intro f m
  simp only [directories,List.mem_append] at m
  rcases m with (((((((( m | m) | m | m) | m) | m) | m) | m) | m) | m) | m
  · simp at m; rcases m with rfl | rfl <;> simp
  · exact maybe 5 _ (by decide) f m
  · exact maybe 1 _ (by decide) f m
  · split at m
    · simp at m
    · exact one 12 _ (by decide) f m
  · exact maybe 3 _ (by decide) f m
  · exact maybe 0 _ (by decide) f m
  · exact maybe 9 _ (by decide) f m
  · exact maybe 6 _ (by decide) f m
  · exact one 2 _ (by decide) f m
  · exact one 10 _ (by decide) f m
  · exact one 13 _ (by decide) f m

/-- The header holds these fields, `at_` bytes into the file. -/
def Holds (file : Slice Std.U8) (at_ : Nat) (fields : List Field) : Prop := ∀ f ∈ fields, num file.val (at_ + f.1) f.2.1 = f.2.2

/-- Each row of the section table gives the memory of a section of the plan the access that the plan does. -/
def Rows (file : Slice Std.U8) (at_ : Nat) (outsecs : Slice bald_pe_write_plan.OutSec) (count : Nat) : Prop :=
  ∀ k < count, ∃ os ∈ outsecs.val, HeaderRest.SameAccess (num file.val (at_ + 40*k + 36) 4) os.chars.val

/-- The part for the data directories has nothing new but these fields. -/
def Left (old new : Slice Std.U8) (at_ : Nat) (fields : List Field) : Prop :=
  ∀ i, at_ ≤ i → i < at_ + 136 → (∀ f ∈ fields, i < at_ + f.1 ∨ at_ + f.1 + f.2.1 ≤ i) → new.val[i]? = old.val[i]?

/-- Each row of the section table has the numbers of the section header that the plan gives in its place. -/
def Table (file : Slice Std.U8) (at_ : Nat) (e : Encoded) : Prop :=
  ∀ (k : Nat) s, e.content.sections.val[k]? = some s → HeaderRest.Numbers file.val (at_ + 40*k) s

private theorem encoded_run (file : Slice Std.U8) (inputs : HeaderInputs) (e : Encoded) (program : Program inputs.dos_stub) (plan : Encodes inputs e file.val.length) :
    ∃ a r, write_encoded file inputs e = ok (a,r) ∧ (a = .Ok () → r.val.length = file.val.length ∧
      num r.val 0x3c 4 = offset inputs.dos_stub inputs.options.gnu_ld ∧
      Holds r (offset inputs.dos_stub inputs.options.gnu_ld) (coff inputs.options (narrow_image inputs.options.image) inputs.section_order.val.length) ∧
      (∃ data, Holds r (offset inputs.dos_stub inputs.options.gnu_ld + 24) (optional_header inputs e data)) ∧
      Holds r (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs) (directories e) ∧
      Rows r (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs + 136) inputs.output_sections inputs.section_order.val.length ∧
      Left file r (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs) (directories e) ∧
      Table r (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs + 136) e ∧
      ∀ i, offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs + 136 + 40*inputs.section_order.val.length ≤ i → r.val[i]? = file.val[i]?) := by
  have top : file.val.length ≤ Std.Usize.max := file.property
  obtain ⟨past,_,before⟩ := offset_past inputs.options.gnu_ld program
  obtain ⟨count,known,_⟩ := plan.sections
  have room := plan.room
  have place := plan.place
  generalize offset inputs.dos_stub inputs.options.gnu_ld = pe at *
  let p : Std.Usize := UScalar.cast .Usize e.pe_offset
  have pv : p.val = pe := by simp only [p]; rw [← place]; simp
  let narrow_ := narrow_image inputs.options.image
  have machine : inputs.options.image.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 ↔ narrow_ = true := by
    have v : bald_coff_types.IMAGE_FILE_MACHINE_I386.val = 0x14c := by simp [bald_coff_types.IMAGE_FILE_MACHINE_I386]
    simp only [narrow_,narrow_image,decide_eq_true_eq]
    exact ⟨fun h => by rw [h,v],fun h => UScalar.eq_of_val_eq (h.trans v.symm)⟩
  have flag_ : decide (inputs.options.image.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386) = narrow_ := by
    cases h : narrow_ with
    | true => exact decide_eq_true (machine.mpr h)
    | false => exact decide_eq_false (fun m => by rw [machine.mp m] at h; exact absurd h (by decide))
  obtain ⟨opt,ao,wo,ov⟩ := Straight.plusSize p 24#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at ov
  let dirs : Std.Usize := if narrow_ then 96#usize else 112#usize
  have dv : dirs.val = 8 + tail inputs := by simp only [dirs,tail]; change _ = 8 + if narrow_ = true then 88 else 104; split <;> rfl
  have pickd : (if inputs.options.image.machine = bald_coff_types.IMAGE_FILE_MACHINE_I386 then ok 96#usize else ok 112#usize : Result Std.Usize) = ok dirs := by
    simp only [dirs,machine]; split <;> rfl
  have small : tail inputs ≤ 104 := by unfold tail; split <;> omega
  obtain ⟨f1,r1,l1,d1⟩ := dos_run file inputs.dos_stub inputs.options.gnu_ld p (by rw [pv]; exact before) (by omega)
  obtain ⟨f2,r2,s2⟩ := put32_at f1 60#usize e.pe_offset 0 60 (by simp) (by simp only [UScalar.ofNatCore_val_eq]; omega)
  have l2 := s2.length
  obtain ⟨f3,r3,s3⟩ := coff_run f2 p inputs.options narrow_ e.section_count (by omega)
  have l3 := s3.length
  obtain ⟨f4,r4,s4⟩ := sizes_run f3 opt inputs.options.gnu_ld e (by omega)
  have l4 := s4.length
  have deref : (alloc.vec.Vec.deref e.content.sections).val = e.content.sections.val := by simp [alloc.vec.Vec.deref]
  obtain ⟨d,rd⟩ := data_run inputs narrow_ (alloc.vec.Vec.deref e.content.sections) (by rw [deref]; exact known)
  obtain ⟨a5,f5,r5,l5,s5⟩ := base_run f4 opt inputs.options.image.base narrow_ d (by omega)
  cases a5 with
  | Err x =>
    refine ⟨.Err x,f5,?_,nofun⟩
    simp only [write_encoded,lift,bind_ok,bind_tc_ok,uncurry,flag_,pickd,p,ao,wo,r1,r2,r3,r4,rd,r5,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
  | Ok u =>
  have s5 := s5 rfl
  obtain ⟨f6,r6,s6⟩ := options_run f5 opt inputs.options (by omega)
  have l6 := s6.length
  obtain ⟨a7,f7,r7,l7,s7⟩ := memory_run f6 opt inputs.options.image narrow_ (by omega)
  cases a7 with
  | Err x =>
    refine ⟨.Err x,f7,?_,nofun⟩
    simp only [write_encoded,lift,bind_ok,bind_tc_ok,uncurry,flag_,pickd,p,ao,wo,r1,r2,r3,r4,rd,r5,r6,r7,core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame,core.convert.FromSame.from]
  | Ok u' =>
  have s7 := s7 rfl
  obtain ⟨dd,ad,wd,ddv⟩ := Straight.plusSize opt dirs (by omega)
  obtain ⟨f8,r8,s8⟩ := directories_run f7 dd e (opt.val + tail inputs) (by omega) (by omega)
  have l8 := s8.length
  obtain ⟨sh,ash,ws,shv⟩ := Straight.plusSize dd 128#usize (by simp only [UScalar.ofNatCore_val_eq]; omega)
  simp only [UScalar.ofNatCore_val_eq] at shv
  obtain ⟨f9,r9,l9,keep,rows⟩ := sections_run inputs.output_sections (alloc.vec.Vec.deref e.content.sections) (by rw [deref]; exact known) f8 sh (by rw [deref]; omega)
  -- Later parts write nothing before the optional header.
  have late : ∀ i, i < opt.val → f9.val[i]? = f3.val[i]? := fun i lt => by
    rw [keep i (by omega),s8.rest i (fun _ _ => .inl (by omega)),s7.rest i (fun _ _ => .inl (by omega)),s6.rest i (fun _ _ => .inl (by omega)),
      s5.rest i (fun _ _ => .inl (by omega)),s4.rest i (fun _ _ => .inl (by omega))]
  refine ⟨.Ok (),f9,?_,fun _ => ⟨by omega,?_,?_,⟨d.val,?_⟩,?_,?_,?_,?_,?_⟩⟩
  · simp only [write_encoded,lift,bind_ok,bind_tc_ok,uncurry,flag_,pickd,p,ao,wo,r1,r2,r3,r4,rd,r5,r6,r7,ad,wd,r8,ash,ws,r9,core.result.Result.Insts.CoreOpsTry.branch]
  · rw [num_same (l := f2.val) fun i lo hi => by rw [late i (by omega),s3.rest i (fun _ _ => .inl (by omega))]]
    have := s2.has _ (List.mem_singleton_self _)
    dsimp only at this
    rw [Nat.zero_add] at this
    rw [this,place]
  · intro f m
    have ends : f.1 + f.2.1 ≤ 24 := by
      revert f; unfold coff; simp
    rw [plan.count] at s3
    have := s3.has f m
    rw [pv] at this
    rw [← this]
    exact num_same fun i lo hi => late i (by omega)
  · intro f m
    have ends := optional_header_ends inputs e d.val f m
    have all := ((s4.trans s5 (by cases narrow_ <;> simp [Apart,sizes,base])).trans s6 (by cases narrow_ <;> simp [Apart,sizes,base,options])).trans s7
      (by cases narrow_ <;> simp [Apart,sizes,base,options,memory])
    have := all.has f m
    rw [show pe + 24 = opt.val by omega,← this]
    exact num_same fun i lo hi => by rw [keep i (by omega),s8.rest i (fun _ _ => .inl (by omega))]
  · intro f m
    have ends := directories_end e f m
    rw [show pe + 24 + tail inputs = opt.val + tail inputs by omega,← s8.has f m]
    exact num_same fun i lo hi => keep i (by omega)
  · intro k lt
    rw [← count,← deref] at lt
    obtain ⟨os,at_,same,_⟩ := rows k _ (List.getElem?_eq_getElem lt)
    exact ⟨os,List.mem_of_getElem? at_,by rwa [show pe + 24 + tail inputs + 136 + 40*k + 36 = sh.val + 40*k + 36 by omega]⟩
  · intro i lo hi out
    have coffs : ∀ f ∈ coff inputs.options narrow_ inputs.section_order.val.length, f.1 + f.2.1 ≤ 24 := by unfold coff; simp
    rw [plan.count] at s3
    have fields := fun f m => optional_header_ends inputs e d.val f m
    simp only [optional_header,List.mem_append] at fields
    rw [keep i (by omega),s8.rest i (fun f m => by have := out f m; omega),s7.rest i (fun f m => .inr (by have := fields f (.inr m); omega)),
      s6.rest i (fun f m => .inr (by have := fields f (.inl (.inr m)); omega)),s5.rest i (fun f m => .inr (by have := fields f (.inl (.inl (.inr m))); omega)),
      s4.rest i (fun f m => .inr (by have := fields f (.inl (.inl (.inl m))); omega)),s3.rest i (fun f m => .inr (by have := coffs f m; omega)),
      s2.rest i (fun f m => .inr (by obtain rfl := List.mem_singleton.mp m; dsimp only; omega)),d1 i (by omega)]
  · intro k s is
    obtain ⟨_,_,_,numbers⟩ := rows k s (by rw [deref]; exact is)
    rwa [show pe + 24 + tail inputs + 136 + 40*k = sh.val + 40*k by omega]
  · intro i past_
    have coffs : ∀ f ∈ coff inputs.options narrow_ inputs.section_order.val.length, f.1 + f.2.1 ≤ 24 := by unfold coff; simp
    rw [plan.count] at s3
    have fields := fun f m => optional_header_ends inputs e d.val f m
    simp only [optional_header,List.mem_append] at fields
    rw [keep i (by rw [deref,count]; omega),s8.rest i (fun f m => .inr (by have := directories_end e f m; omega)),s7.rest i (fun f m => .inr (by have := fields f (.inr m); omega)),
      s6.rest i (fun f m => .inr (by have := fields f (.inl (.inr m)); omega)),s5.rest i (fun f m => .inr (by have := fields f (.inl (.inl (.inr m))); omega)),
      s4.rest i (fun f m => .inr (by have := fields f (.inl (.inl (.inl m))); omega)),s3.rest i (fun f m => .inr (by have := coffs f m; omega)),
      s2.rest i (fun f m => .inr (by obtain rfl := List.mem_singleton.mp m; dsimp only; omega)),d1 i (by omega)]

/-- What a loader reads after the writer succeeds, for any image. The DOS program may be the user's. -/
theorem headers_exact (file file' : Slice Std.U8) (inputs : HeaderInputs) (program : Program inputs.dos_stub)
    (run : write_headers_inner file inputs = ok (.Ok (),file')) :
    let pe := offset inputs.dos_stub inputs.options.gnu_ld
    file'.val.length = file.val.length ∧ num file'.val 0x3c 4 = pe ∧
      Holds file' pe (coff inputs.options (narrow_image inputs.options.image) inputs.section_order.val.length) ∧
      ∃ e data, Encodes inputs e file.val.length ∧ Holds file' (pe + 24) (optional_header inputs e data) ∧ Holds file' (pe + 24 + tail inputs) (directories e) ∧
        Rows file' (pe + 24 + tail inputs + 136) inputs.output_sections inputs.section_order.val.length := by
  unfold write_headers_inner at run
  obtain ⟨r,enc,run⟩ := got run
  cases r with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    have plan := encode_says program enc
    obtain ⟨a,r,go,are⟩ := encoded_run file inputs e program plan
    rw [go] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨len,place,c,⟨d,o⟩,t,rows,_,_⟩ := are rfl
    exact ⟨len,place,c,e,d,plan,o,t,rows⟩

/-- **The writer only touches the headers,** which end with the section table. -/
theorem headers_alone (file file' : Slice Std.U8) (inputs : HeaderInputs) (program : Program inputs.dos_stub)
    (run : write_headers_inner file inputs = ok (.Ok (),file')) :
    PeLink.Meaning.Edited (LinkBytes.bytes file.val) (LinkBytes.bytes file'.val)
      [(0,offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs + 136 + 40*inputs.section_order.val.length)] := by
  unfold write_headers_inner at run
  obtain ⟨r,enc,run⟩ := got run
  cases r with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    obtain ⟨a,r,go,are⟩ := encoded_run file inputs e program (encode_says program enc)
    rw [go] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨len,_,_,_,_,_,_,_,rest⟩ := are rfl
    refine EditedBytes.edited len fun i free => rest i ?_
    have := free _ (.head _)
    dsimp only at this
    omega

/-- The data directories, and that a directory which isn't written keeps the bytes that the file had. -/
theorem directories_exact (file file' : Slice Std.U8) (inputs : HeaderInputs) (program : Program inputs.dos_stub)
    (run : write_headers_inner file inputs = ok (.Ok (),file')) :
    ∃ e, Encodes inputs e file.val.length ∧ Holds file' (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs) (directories e) ∧
      Left file file' (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs) (directories e) := by
  unfold write_headers_inner at run
  obtain ⟨r,enc,run⟩ := got run
  cases r with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    have plan := encode_says program enc
    obtain ⟨a,r,go,are⟩ := encoded_run file inputs e program plan
    rw [go] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨_,_,_,_,t,_,left_,_,_⟩ := are rfl
    exact ⟨e,plan,t,left_⟩

/-- Each row of the section table has the address, size and place in the file of the section of the plan that the order names there. -/
theorem sections_exact (file file' : Slice Std.U8) (inputs : HeaderInputs) (program : Program inputs.dos_stub)
    (run : write_headers_inner file inputs = ok (.Ok (),file')) :
    ∀ (k : Nat) id, inputs.section_order.val[k]? = some id → ∃ os s, inputs.output_sections.val[id.val]? = some os ∧ Told os s ∧
      HeaderRest.Numbers file'.val (offset inputs.dos_stub inputs.options.gnu_ld + 24 + tail inputs + 136 + 40*k) s := by
  unfold write_headers_inner at run
  obtain ⟨r,enc,run⟩ := got run
  cases r with
  | Err x => simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame.from] at run
  | Ok e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok] at run
    have plan := encode_says program enc
    obtain ⟨a,r,go,are⟩ := encoded_run file inputs e program plan
    rw [go] at run
    simp at run
    obtain ⟨rfl,rfl⟩ := run
    obtain ⟨_,_,_,_,_,_,_,table,_⟩ := are rfl
    obtain ⟨count,_,tells⟩ := plan.sections
    intro k id is
    have lt : k < e.content.sections.val.length := by rw [count]; exact (List.getElem?_eq_some_iff.mp is).1
    have at_ := List.getElem?_eq_getElem lt
    obtain ⟨named,os,there,told⟩ := tells k _ at_
    rw [is] at named
    exact ⟨os,_,by rw [Option.some.inj named]; exact there,told,table k _ at_⟩

#print axioms sections_exact
#print axioms headers_exact
#print axioms headers_alone
#print axioms directories_exact

end HeaderWrites
