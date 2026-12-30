import MachoSlotMerge

/-! What `plan` passes to the two encodings. -/
open Aeneas Aeneas.Std Result ControlFlow bald_macho_finish_dyld
open PartialLoop ParFold MachoSlotRows MachoSlotNamed MachoSlotMerge
namespace MachoSlotPlan
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

/-- The libraries of the imports. A name without one is looked for everywhere. -/
def librariesOf (input : DyldInput) : Result (bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) := do
  let names ← bald_macho_name_map.NameSet.iter input.fixups.imports.names
  let each ← core.iter.traits.iterator.Iterator.map.default bald_macho_name_map.SetIter.Insts.CoreIterTraitsIteratorIteratorNameId
    plan.closure.Insts.CoreOpsFunctionFnMutTupleNameIdPairNameIdDylibOrdinal names input.context.import_ordinals
  core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorMap
    bald_macho_name_map.SetIter.Insts.CoreIterTraitsIteratorIteratorNameId plan.closure.Insts.CoreOpsFunctionFnMutTupleNameIdPairNameIdDylibOrdinal)
    (bald_macho_name_map.NameMap.Insts.CoreIterTraitsCollectFromIteratorPairNameIdV bald_macho_ids.DylibOrdinal) each

/-- The slots as `plan` sees them, once it knows the libraries of the imports. -/
def slotsFor (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) (signed : std.collections.hash.set.HashSet Std.U64)
    (imports : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) : Slots :=
  { segments := { data := alloc.vec.Vec.deref input.image.layout.data_segs, text, base := input.image.base }
    signed, names := input.context.names, weak_imports := input.context.weak_imports, imports }

/-- What it asks about the pointers of the inputs. -/
def pointersFor (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) (imports : bald_macho_name_map.NameMap bald_macho_ids.DylibOrdinal) :
    bald_macho_link_util.PointerInputs where
  names := input.context.names
  weak_imports := input.context.weak_imports
  out_sections := input.image.sections
  placements := input.context.placements
  objects := input.context.objects
  globals := input.context.globals
  object_names := input.context.object_names
  imports := imports
  text_segment_index := text
  data_segments := alloc.vec.Vec.deref input.image.layout.data_segs
  image_base := input.image.base
  text_vmsize := input.image.layout.text_vmsize
  weak_defs := input.context.weak_defs
  no_pie := input.mode.no_pie

/-- All requests, before they get one of the two forms: `p` has those of the inputs, and `q` also those of the slots for definitions of this image. -/
structure Merged (par : bald_par.Par) (input : DyldInput) (slots : Slots) (size : Std.U64) (p q : bald_macho_link_util.DataPointers)
    (binds : List bald_macho_opcodes.Bind) : Prop where
  collected : bald_macho_link_util.collect_pointers par (pointersFor input slots.segments.text slots.imports) = ok (.Ok p)
  own : Locals slots input.fixups.imports input.context.weak_defs input.fixups.local_got_rebases.val input.fixups.tlvp_rebases.val input.mode.no_pie p q
  others : ∃ gots threads, binds = gots++threads++p.direct_binds.val.map (·.bind) ∧
    List.Forall₂ (fun (n : bald_macho_names.NameId × Nat) r => Binds slots (input.fixups.got_addr.val+n.2*size.val) n.1 r) input.fixups.got_names.val.zipIdx gots ∧
    List.Forall₂ (fun p r => Binds slots (input.fixups.tlvp_addr.val+p.1.val*8) p.2 r) input.fixups.tlvp_imports.val threads

/-- What Bald knows of the weak definitions of other images. -/
def coalesced (input : DyldInput) : Coalesced := { names := input.context.names, imports := input.context.imported_weak_defs }

/-- What layout says of the slots. -/
structure Rooms (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) (size : Std.U64) : Prop where
  few : text.val+1+input.image.layout.data_segs.val.length < 256
  ends : ∀ d ∈ input.image.layout.data_segs.val, d.vmaddr.val+d.vmsize.val < 2^64
  gots : input.fixups.got_addr.val+input.fixups.got_names.val.length*size.val < 2^64
  threads : ∀ p ∈ input.fixups.tlvp_imports.val, input.fixups.tlvp_addr.val+p.1.val*8 < 2^64 ∧ p.1.val*8 ≤ Std.Usize.max
  sized : input.context.weak_defs.len = 0#usize → ∀ n, among input.context.weak_defs n = false

/-- What chains get for the requests by name. -/
def ChainedRows (input : DyldInput) (q : bald_macho_link_util.DataPointers) (binds v : List bald_macho_opcodes.Bind) : Prop :=
  v = binds.map (fun r => if decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) r.name then { r with dylib_ordinal := everywhere } else r)++
    q.weak_binds.val.map (asBind everywhere)

/-- What the three older tables get. -/
def ClassicRows (input : DyldInput) (q : bald_macho_link_util.DataPointers) (binds : List bald_macho_opcodes.Bind) (rs : List bald_macho_opcodes.Rebase)
    (bs : List bald_macho_opcodes.Bind) (ws : List bald_macho_opcodes.WeakBind) : Prop :=
  rs = q.rebases.val++(if input.mode.no_pie then [] else q.weak_binds.val.map asRebase) ∧ bs = binds ∧
    ws = q.weak_binds.val++(binds.filter fun r => decide (input.context.imported_weak_defs.len ≠ 0#usize) && has (coalesced input) r.name).map asWeak

/-- What reaches the encodings. -/
def Encoded (par : bald_par.Par) (input : DyldInput) (text : bald_macho_ids.OutputSegmentId) (q : bald_macho_link_util.DataPointers)
    (binds : List bald_macho_opcodes.Bind) : FixupBlobs (core.result.Result ChainedInput anyhow.Error) → Prop
  | .Chained r => input.image.layout.chained.isSome = true ∧ ∃ v planned, plan_chained par v q.rebases input.image.layout text input.image.base = ok planned ∧
      (∀ x, r = .Ok x → planned = .Ok x.planned ∧ x.layout = input.image.layout ∧ x.text_segment = text ∧ x.base = input.image.base ∧ x.page = input.image.page) ∧
      ChainedRows input q binds v.val
  | .Classic r b w => input.image.layout.chained.isSome = false ∧ ∃ rs bs ws width,
      ClassicRows input q binds rs.val bs.val ws.val ∧
      (bald_macho_core.Arch.is_64 input.mode.arch = ok true → width = .Bits64) ∧
      bald_macho_finish_dyld.bald_macho_dyld.encode_rebase_for_width rs width = ok (.Ok r) ∧ bald_macho_finish_dyld.bald_macho_dyld.encode_bind bs = ok (.Ok b) ∧
      bald_macho_finish_dyld.bald_macho_dyld.encode_weak_bind ws input.context.strong_overrides = ok (.Ok w)

/-- An error leaves the function. -/
macro "stops" h:ident : tactic => `(tactic| (obtain ⟨_,_,$h⟩ := bound $h; cases same $h))

/-- The number of `__TEXT` among the segments. A program with an address of its own has `__PAGEZERO` before it. -/
def textNumber (input : DyldInput) : Nat := match input.mode.output with
  | .Dylib | .Bundle => 0
  | _ => if input.image.base = 0#u64 then 0 else 1

/-- **Each request reaches the encoding once, and no other does.** -/
theorem plan_is {par : bald_par.Par} {input : DyldInput} {out : DyldPlan} (run : plan par input = ok (.Ok out))
    (dyld : bald_macho_core.OutputMode.has_dyld input.mode.output = ok true) (flat : input.context.interposable.len = 0#usize)
    (rooms : ∀ text size, text.val = textNumber input → bald_macho_core.Arch.ptr_size input.mode.arch = ok size → Rooms input text size) :
    ∃ text signed imports size p q binds, text.val = textNumber input ∧ (input.image.layout.arm64e = false → signed.keys = []) ∧ librariesOf input = ok imports ∧ bald_macho_core.Arch.ptr_size input.mode.arch = ok size ∧
      Merged par input (slotsFor input text signed imports) size p q binds ∧ Encoded par input text q binds out.fixups := by
  unfold plan at run
  obtain ⟨signed,signs,run⟩ := bound run
  have signs : input.image.layout.arm64e = false → signed.keys = [] := fun h => by
    rw [h] at signs; cases same signs; rfl
  obtain ⟨dylib,mode,run⟩ := bound run
  obtain ⟨i,first_,run⟩ := bound run
  obtain ⟨text,text_,run⟩ := bound run
  obtain ⟨names_,l1,run⟩ := bound run
  obtain ⟨each_,l2,run⟩ := bound run
  obtain ⟨imports,l3,run⟩ := bound run
  have libraries : librariesOf input = ok imports := by unfold librariesOf; rw [l1,bind_ok,l2,bind_ok,l3]
  obtain ⟨starts,_,run⟩ := bound run
  obtain ⟨used,_,run⟩ := bound run
  obtain ⟨b,h,run⟩ := bound run
  cases same (h.symm.trans dyld)
  have low : text.val = textNumber input := by
    have is : i.val = textNumber input := by
      unfold bald_macho_core.OutputMode.is_dylib_like at mode
      unfold textNumber
      split at mode <;> cases same mode <;> simp only [Bool.false_eq_true,ite_false,ite_true] at first_ <;> rename_i kind <;> rw [kind]
      all_goals first
        | (cases same first_; rfl)
        | (split at first_ <;> rename_i e <;> cases same first_ <;> simp [e])
    have small : i.val ≤ 1 := by rw [is]; unfold textNumber; split <;> try split
                                 all_goals decide
    unfold bald_macho_ids.OutputSegmentId.from_usize_unchecked at text_
    simp only [lift,bind_ok] at text_
    have done (h : (UScalar.cast .U8 i : Std.U8) = text) : text.val = textNumber input := by
      rw [← h,UScalar.cast_val_eq,← is]; exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt small (by decide))
    first
      | exact done (same text_)
      | (obtain ⟨_,_,h⟩ := bound text_; exact done (same h))
  refine ⟨text,signed,imports,?_⟩
  simp only [ite_true] at run
  obtain ⟨p,collected,run⟩ := bound run
  replace run := tried run
  rcases run with ⟨p,rfl,run⟩ | ⟨e,rfl,run⟩
  swap; · stops run
  obtain ⟨⟨_,q⟩,own,run⟩ := bound run
  replace run := tried run
  rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
  swap; · stops run
  obtain ⟨size,size_,run⟩ := bound run
  obtain ⟨⟨_,used1,binds1⟩,globals,run⟩ := bound run
  replace run := tried run
  rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
  swap; · stops run
  obtain ⟨⟨_,used2,binds2⟩,threads,run⟩ := bound run
  replace run := tried run
  rcases run with ⟨_,rfl,run⟩ | ⟨e,rfl,run⟩
  swap; · stops run
  obtain ⟨⟨used3,binds⟩,direct,run⟩ := bound run
  obtain ⟨b,h,run⟩ := bound run
  have h := empty h
  rw [flat] at h
  obtain rfl : b = true := by simpa using h
  obtain ⟨⟨binds',weak⟩,h,run⟩ := bound run
  cases same h
  have rooms := rooms text size low size_
  have laid : Laid (slotsFor input text signed imports).segments := ⟨by simpa [slotsFor,viewed] using rooms.few,by simpa [slotsFor,viewed] using rooms.ends⟩
  obtain ⟨gs,g1,g2⟩ := globals_is laid rooms.gots globals
  obtain ⟨ts,t1,t2⟩ := threads_is laid rooms.threads threads
  have d := used_is direct
  have own_ := local_is laid rooms.sized own
  refine ⟨size,p,q,binds.val,low,signs,libraries,size_,⟨collected,own_,gs,ts,?_,g2,t2⟩,?_⟩
  · have named : q.direct_binds = p.direct_binds := by obtain ⟨n,_,_⟩ := own_; exact n
    rw [d,t1,g1,← named]; simp [alloc.vec.Vec.new]
  obtain ⟨_,_,run⟩ := bound run
  obtain ⟨weakly,_,run⟩ := bound run
  cases chained : input.image.layout.chained.isSome with
  | true =>
    simp only [show core.option.Option.is_some input.image.layout.chained = true from chained,ite_true] at run
    obtain ⟨v,chain,run⟩ := bound run
    obtain ⟨planned,plans,run⟩ := bound run
    obtain ⟨r,maps,run⟩ := bound run
    cases same run
    refine ⟨chained,v,planned,plans,?_,chain_is chain⟩
    rintro x rfl
    cases planned with
    | Err e => cases same maps
    | Ok w =>
      obtain ⟨_,one,maps⟩ := bound maps
      cases same maps
      obtain ⟨_,_,one⟩ := bound one
      cases same one
      exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | false =>
    simp only [show core.option.Option.is_some input.image.layout.chained = false from chained,Bool.false_eq_true,ite_false] at run
    obtain ⟨⟨rs,ws⟩,repeats,run⟩ := bound run
    obtain ⟨wide,is64,run⟩ := bound run
    obtain ⟨width,which,run⟩ := bound run
    obtain ⟨_,e1,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨r,rfl,run⟩ | ⟨e,rfl,run⟩
    swap; · stops run
    obtain ⟨_,e2,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨b,rfl,run⟩ | ⟨e,rfl,run⟩
    swap; · stops run
    obtain ⟨_,e3,run⟩ := bound run
    replace run := tried run
    rcases run with ⟨w,rfl,run⟩ | ⟨e,rfl,run⟩
    swap; · stops run
    cases same run
    obtain ⟨m1,m2⟩ := repeat_is repeats
    exact ⟨chained,rs,_,ws,width,⟨m1,viewed _,by rw [m2,viewed]; rfl⟩,fun h => by
      cases same (is64.symm.trans h)
      exact (same which).symm,e1,e2,e3⟩
#print axioms plan_is
end MachoSlotPlan
