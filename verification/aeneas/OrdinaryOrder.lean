import LayoutAssignSectionOrder
import LoopRun

/-! Which x86-64 links get their sections in the order of `bald_layout_default_order`, and with which rules for the ranks. -/
open Aeneas Aeneas.Std Result bald_layout_assign_section_order
namespace OrdinaryOrder
variable {σ : Type} [Foreign σ]

/-- `--rosegment` asks for one segment of read-only data. It only counts if code gets pages of its own. -/
def joins (c : bald_layout_control.LayoutControl) : Prop :=
  c.gnu_rosegment = true ∧ (c.separate_code = some .Loadable ∨ c.separate_code = some .Code ∨ c.separate_code = none ∧ c.ld_lld = false)

/-- GNU mode without a linker script, an address for a section or for large data, a list with an order of the sections, or `--rosegment`.
The headers are in the image. -/
structure Plain (o : OrderOptions (σ := σ)) : Prop where
  gnu : o.lld = false
  script : o.script = none
  starts : o.section_start.val = []
  order : o.control.section_order.val = []
  ldata : o.control.ldata_segment = none
  rodata : ¬ joins o.control
  headers : o.headerless = false

private theorem family : bald_elf_types.Arch.is_x86_family .X86_64 = ok true := by
  simp [bald_elf_types.Arch.is_x86_family,bald_elf_types.Arch.is_x86_64]
private theorem power : bald_elf_types.Arch.is_ppc64 .X86_64 = ok false := by simp [bald_elf_types.Arch.is_ppc64]

/-- **The links that this order is for.** -/
theorem order_route (o : OrderOptions (σ := σ)) (arch : o.arch = .X86_64) :
    ∃ b, ordinary.applies o = ok b ∧ (b = true ↔ Plain o) := by
  have none_ {α : Type} (x : Option α) : core.option.Option.is_none x = decide (x = none) := by cases x <;> simp
  have empty : core.slice.Slice.is_empty o.section_start = ok (decide (o.section_start.val = [])) := by
    unfold core.slice.Slice.is_empty; cases h : o.section_start.val <;> simp [h]
  have empty' : alloc.vec.Vec.is_empty o.control.section_order = ok (decide (o.control.section_order.val = [])) := by
    unfold alloc.vec.Vec.is_empty; cases h : o.control.section_order.val <;> simp [h]
  have apart : ∃ s, bald_layout_control.LayoutControl.script_separate_code o.control .X86_64 = ok s ∧
      (joins o.control ↔ o.control.gnu_rosegment = true ∧ s = true) := by
    unfold bald_layout_control.LayoutControl.script_separate_code joins
    rcases h : o.control.separate_code with _ | (_ | _ | _) <;> cases l : o.control.ld_lld <;> simp [family]
  obtain ⟨s,separate,joins_⟩ := apart
  have plain : Plain o ↔ o.lld = false ∧ o.script = none ∧ o.section_start.val = [] ∧ o.control.section_order.val = [] ∧
      o.control.ldata_segment = none ∧ ¬ (o.control.gnu_rosegment = true ∧ s = true) ∧ o.headerless = false := by
    rw [← joins_]
    exact ⟨fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩,fun ⟨a,b,c,d,e,f,g⟩ => ⟨a,b,c,d,e,f,g⟩⟩
  rw [plain]
  unfold ordinary.applies
  simp only [none_,empty,empty',bind_ok,arch,separate,power]
  by_cases b : o.script = none <;> by_cases c : o.section_start.val = [] <;> by_cases d : o.control.section_order.val = [] <;>
    by_cases e : o.control.ldata_segment = none <;> cases o.lld <;> cases o.control.gnu_rosegment <;> cases s <;> cases o.headerless <;>
    simp [b,c,d,e]

/-- **The rules** are those of an x86-64 link without a script. -/
theorem rules_route (o : OrderOptions (σ := σ)) (arch : o.arch = .X86_64) (plain : Plain o) :
    ordinary.rules o = ok { lld := false, now := o.now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false } := by
  simp [ordinary.rules,arch,power,plain.gnu,plain.script,bald_elf_types.Arch.is_aarch64]

variable [Calls σ]
abbrev Section (σ : Type) [Foreign σ] := bald_layout_merge_types.OutputSection (σ := σ)

/-- What the sections are when they get their order. A zero-filled `.data.rel.ro` may be stored as bytes from now on. -/
def Stored (outs outs' : List (Section σ)) : Prop :=
  outs' = outs ∨ ∃ (k : Nat) (s : Section σ), outs[k]? = some s ∧ s.sh_type = 8#u32 ∧
    s.name.val = [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8] ∧
    outs' = outs.set k { s with sh_type := 1#u32 }

private theorem byte (s : Slice Std.U8) {n : Std.Usize} (a : Std.Array Std.U8 n) (size : Slice.len s = n) (f : Std.I32 → Result Bool)
    (go : ∀ i, ∃ b, f i = ok b) :
    ∃ b, (do let x ← lift a.to_slice; let i ← core.intrinsics.slice_prefix_mismatch s x n; f i) = ok b := by
  have : s.length = n.val := by rw [← size]; simp
  obtain ⟨i,run,-⟩ := Straight.result (core.intrinsics.slice_prefix_mismatch.spec s a.to_slice n (by omega) (by simp))
  rw [lift,bind_ok,run,bind_ok]
  exact go i

omit [Calls σ] in
/-- Whether a section makes the zeros of RELRO take part in the file, for any section. -/
private theorem follows (s : Section σ) :
    ∃ b, store_relro_zeros.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool.call_mut () s = ok (b,()) := by
  suffices h : ∃ b, store_relro_zeros.closure_1.Insts.CoreOpsFunctionFnTupleShared1OutputSectionBool.call () s = ok b by
    obtain ⟨b,h⟩ := h
    exact ⟨b,by unfold store_relro_zeros.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool.call_mut; rw [h,bind_ok]⟩
  unfold store_relro_zeros.closure_1.Insts.CoreOpsFunctionFnTupleShared1OutputSectionBool.call bald_layout_merge_types.OutputSection.is_nobits
  simp only [bind_ok,alloc.boxed.AsRefBox.as_ref]
  repeat' first
    | exact ⟨_,rfl⟩
    | refine byte _ _ (by assumption) _ fun i => ?_
    | split

private theorem any_total {T P : Type} (pred : core.ops.function.FnMut P T Bool) (p : P) (total : ∀ x, ∃ b, pred.call_mut p x = ok (b,p))
    (s : Slice T) : ∃ r, core.slice.iter.IteratorSliceIter.any pred ⟨s,0⟩ p = ok r := by
  unfold core.slice.iter.IteratorSliceIter.any core.iter.traits.iterator.Iterator.any.default core.iter.traits.iterator.Iterator.find.default
  suffices h : ∃ r : Option T × core.slice.iter.Iter T, loop _ ((⟨s,0⟩ : core.slice.iter.Iter T),p) = ok r ∧ True by
    obtain ⟨r,h,-⟩ := h
    exact ⟨(r.1.isSome,r.2),by rw [h]; cases r; simp⟩
  refine LoopRun.run _ s.val.length (fun (k : Nat) (a : core.slice.iter.Iter T × P) => a = (⟨s,k⟩,p) ∧ k ≤ s.val.length)
    (fun _ => True) ?_ 0 _ ⟨rfl,Nat.zero_le _⟩
  rintro k _ ⟨rfl,le⟩
  by_cases more : k < s.val.length
  · have next : core.slice.iter.IteratorSliceIter.next (⟨s,k⟩ : core.slice.iter.Iter T) = ok (some s.val[k],⟨s,k+1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,more]; rfl
    obtain ⟨b,h⟩ := total s.val[k]
    cases b with
    | true => right; exact ⟨(some s.val[k],⟨s,k+1⟩),by simp [next,h],trivial⟩
    | false => left; exact ⟨_,by simp [next,h],more,rfl,more⟩
  · right
    exact ⟨(none,⟨s,k⟩),by simp [core.slice.iter.IteratorSliceIter.next,more],trivial⟩

private theorem all_ : ∀ {l m : List Std.U8}, l.length = m.length →
    List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (l.zip m) = ok (decide (l = m))
  | [],[],_ => rfl
  | x :: l,y :: m,h => by
    have t := all_ (l := l) (m := m) (by simpa using h)
    by_cases e : x = y <;> simp [List.zip_cons_cons,e,t]
    rfl

omit [Calls σ] in
theorem stored (outs : Slice (Section σ)) : ∃ outs', store_relro_zeros outs = ok outs' ∧ Stored outs.val outs'.val := by
  let key : Section σ → Bool := fun s => decide (s.sh_type = 8#u32) &&
    decide (s.name.val = [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8])
  have pure : ∀ s : Section σ, store_relro_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool.call_mut () s = ok (key s,()) := by
    intro s
    have named : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 s.name
        (Array.make 12#usize [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8]) =
        ok (decide (s.name.val = [46#u8,100#u8,97#u8,116#u8,97#u8,46#u8,114#u8,101#u8,108#u8,46#u8,114#u8,111#u8])) := by
      unfold core.array.equality.SliceArray.eq
      split
      · exact all_ ‹_›
      · rename_i h
        rw [decide_eq_false fun e => h (by rw [e]; rfl)]
    unfold store_relro_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool.call_mut
      store_relro_zeros.closure.Insts.CoreOpsFunctionFnTupleShared1OutputSectionBool.call bald_layout_merge_types.OutputSection.is_nobits
    simp only [alloc.boxed.AsRefBox.as_ref,bind_ok,named,key]
    by_cases h : s.sh_type = 8#u32 <;> simp [h,bald_elf_types.SHT_NOBITS]
  have at_ := core.slice.iter.IteratorSliceIter.position_eq store_relro_zeros.closure.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool
    () key pure outs
  obtain ⟨r,any_⟩ := any_total store_relro_zeros.closure_1.Insts.CoreOpsFunctionFnMutTupleShared1OutputSectionBool () follows outs
  have iter : core.slice.Slice.iter outs = ok ⟨outs,0⟩ := rfl
  unfold store_relro_zeros
  simp only [iter,bind_ok]
  by_cases h : outs.val.findIdx key < outs.val.length
  swap
  · rw [dite_eq_right h] at at_
    rw [at_]
    simp only [bind_ok]
    exact ⟨outs,rfl,.inl rfl⟩
  rw [dite_eq_left h] at at_
  rw [at_]
  generalize number : Usize.ofNatCore (outs.val.findIdx key) _ = i
  have number : i.val = outs.val.findIdx key := by rw [← number]; rfl
  simp only [bind_ok,any_]
  obtain ⟨b,it⟩ := r
  cases b with
  | false => exact ⟨outs,rfl,.inl rfl⟩
  | true =>
    have holds := List.findIdx_getElem (w := h)
    simp only [key,Bool.and_eq_true,decide_eq_true_eq] at holds
    have f : outs.val[i.val]? = some outs.val[outs.val.findIdx key] := by rw [number]; exact List.getElem?_eq_getElem h
    exact ⟨outs.set i _,(Straight.pass (LoopRun.slot f) _).trans rfl,.inr ⟨_,_,f,holds.1,holds.2,by simp [bald_elf_types.SHT_PROGBITS]⟩⟩

/-- **An ordinary link has the order of `arrange`.** It gets the sections as `Stored` says, and the link keeps what it returns. -/
theorem sections_route (d : _) (outs : Slice (Section σ)) (placements : _) (merge : _) (o : OrderOptions (σ := σ)) (types : _) (writable : _)
    (arch : o.arch = .X86_64) (plain : Plain o) :
    ∃ outs', Stored outs.val outs'.val ∧ ∀ order after,
      bald_layout_default_order.arrange (σ := σ) ordinary.order.closure.Insts.CoreOpsFunctionFnOnceTupleVecUsize outs'
        { lld := false, now := o.now, scripted := false, ppc64 := false, ppc32 := false, aarch64 := false } 62#u16 o.shared
        (Slice.len outs',placements,merge) = ok (order,after) →
      order_sections d outs placements merge o types writable = ok (.Ok (order,alloc.vec.Vec.new Std.I64,none),after) := by
  obtain ⟨outs',run,is⟩ := stored outs
  refine ⟨outs',is,fun order after h => ?_⟩
  obtain ⟨b,applies,yes⟩ := order_route o arch
  obtain rfl := yes.mpr plain
  unfold order_sections ordinary.order
  simp [applies,run,rules_route o arch plain,arch,bald_elf_types.Arch.e_machine,bald_elf_types.EM_X86_64,h]

#print axioms sections_route
#print axioms order_route
#print axioms rules_route
end OrdinaryOrder
