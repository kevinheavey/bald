import MachoRelocPairs
import MachoPointerStage

/-! Which relocations of a section Bald takes for pointers, and that these are the Lean linker's. See clanker-docs/macho-link-claim.md. -/
open Aeneas Aeneas.Std Result bald_macho_link_util
open bald_macho_read.pairs (PairedRelocation Pairing)
open MachoPointerFound
open MachoPointerNeeds (record)
open MachoRelocPairs (Says row second)
open MachoLink (Fixup)
open MachoLink.Reloc (Numbering fold)
namespace MachoPointerPairs
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

abbrev Info := bald_macho_types.RelocationInfo

theorem second_is (x : PairedRelocation) : bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq x.pairing .Minuend = ok (second x) := by
  obtain ⟨_,_,_,p⟩ := x
  cases p <;> simp [bald_macho_read.pairs.Pairing.Insts.CoreCmpPartialEqPairing.eq,Aeneas.Std.Discriminant.read_discriminant,SharedTypes.bald_macho_read.pairs.Pairing.read_discriminant,second]

theorem type_is (r : Info) : ∃ k, bald_macho_types.RelocationInfo.r_type r = ok k ∧ k.val = (record r).code := by
  refine ⟨_,by straight [bald_macho_types.RelocationInfo.r_type],?_⟩
  change (((r.r_info.bv >>> 28) &&& 15#32).setWidth 8).toNat = r.r_info.bv.toNat / 2^28
  have small : r.r_info.bv.toNat < 2^32 := r.r_info.bv.isLt
  rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    show (15#32).toNat = 2^4 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega
theorem power (k : Std.U8) (small : k.val < 4) : ∃ w, (1#usize <<< k : Result Std.Usize) = ok w ∧ Std.Usize.wrapping_shl 1#usize (UScalar.cast .U32 k) = w ∧ w.val = 2^k.val := by
  have bits : 32 ≤ UScalarTy.Usize.numBits := by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits,h]
  refine ⟨⟨(1#usize : Std.Usize).bv <<< k.val⟩,?_,?_,?_⟩
  · change UScalar.shiftLeft_UScalar 1#usize k = _
    simp only [UScalar.shiftLeft_UScalar,UScalar.shiftLeft,show k.val < UScalarTy.Usize.numBits by omega,ite_true]
    rfl
  · apply (UScalar.eq_equiv_bv_eq _ _).mpr
    have c : (UScalar.cast .U32 k : Std.U32).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))
    change (1#usize : Std.Usize).bv.shiftLeft _ = _
    exact congrArg _ ((congrArg (·%_) c).trans (Nat.mod_eq_of_lt (by omega)))
  · change ((1#usize : Std.Usize).bv <<< k.val).toNat = _
    have one : (1#usize : Std.Usize).bv.toNat = 1 := rfl
    rw [BitVec.toNat_shiftLeft,one,Nat.shiftLeft_eq,Nat.one_mul]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem width_is (r : Info) : ∃ w, bald_macho_types.RelocationInfo.field_width r = ok w ∧ w.val = 2^(record r).length := by
  obtain ⟨k,length,vk⟩ : ∃ k, bald_macho_types.RelocationInfo.length r = ok k ∧ k.val = (record r).length := by
    refine ⟨_,by straight [bald_macho_types.RelocationInfo.length],?_⟩
    change (((r.r_info.bv >>> 25) &&& 3#32).setWidth 8).toNat = r.r_info.bv.toNat/2^25 % 4
    rw [BitVec.toNat_setWidth,BitVec.toNat_and,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,show (3#32).toNat = 2^2-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    omega
  obtain ⟨w,a,b,vw⟩ := power k (by rw [vk]; exact Nat.mod_lt _ (by decide))
  refine ⟨w,?_,by rw [vw,vk]⟩
  unfold bald_macho_types.RelocationInfo.field_width bald_macho_types.RelocationInfo.width
  simp only [length,bind_ok,a,b,lift,bald_macho_types.FieldWidth.bytes]

variable {input : PointerInputs} {o k : Std.Usize} {obj : bald_macho_input.MachoObject} {sec : bald_macho_input.MachoSection} {x : PairedRelocation}

/-- Whether a relocation is for an address of eight bytes. -/
theorem data_pointer (arch : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM) (r : Info) :
    is_data_pointer obj r = ok (decide (((record r).code = 0 ∨ (record r).code = 11) ∧ (record r).length = 3)) := by
  obtain ⟨c,type,vc⟩ := type_is r
  obtain ⟨w,width,vw⟩ := width_is r
  have wide : w = 8#usize ↔ (record r).length = 3 := by
    rw [UScalar.eq_equiv,vw]
    constructor
    · intro h; exact Nat.pow_right_injective (Nat.le_refl 2) (h : 2^_ = 2^3)
    · intro h; rw [h]; rfl
  unfold is_data_pointer
  simp only [arch,ite_false,type,width,bind_ok]
  by_cases zero : c = 0#u8
  · subst zero
    have : (record r).code = 0 := by rw [← vc]; rfl
    refine (Straight.pass (x := true) rfl _).trans ?_
    simp [this,wide]
  · by_cases eleven : c = 11#u8
    · subst eleven
      have : (record r).code = 11 := by rw [← vc]; rfl
      refine (Straight.pass (x := true) rfl _).trans ?_
      simp [this,wide]
    · have a : (record r).code ≠ 0 := fun h => zero (UScalar.eq_of_val_eq (vc.trans h))
      have b : (record r).code ≠ 11 := fun h => eleven (UScalar.eq_of_val_eq (vc.trans h))
      refine (Straight.pass (x := false) ?_ _).trans ?_
      · split
        · exact absurd rfl zero
        · exact absurd rfl eleven
        · rfl
      · simp [a,b]

/-- **What Bald takes for a pointer**, unless the field has only four bytes, which it refuses later. -/
theorem takes (object : input.objects.val[o.val]? = some obj) (part : obj.sections.val[k.val]? = some sec) (arch : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM)
    (narrow : is_narrow obj sec x.reloc = ok false) :
    is_pointer input o k x = ok (.Ok true) ↔ second x = false ∧ ((record x.reloc).code = 0 ∨ (record x.reloc).code = 11) ∧ (record x.reloc).length = 3 := by
  have a : Slice.index_usize input.objects o = ok obj := by simp [Slice.index_usize,object]
  have b : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_input.MachoSection) obj.sections k = ok sec := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
    rw [show obj.sections.slice[k]? = some sec from part]
  unfold is_pointer
  simp only [second_is,bind_ok]
  cases e : second x with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true,ite_false,a,b,bind_ok,arch,data_pointer arch,narrow]
    split <;> rename_i h <;> simp at h ⊢ <;> tauto

/-! ## In a section -/

/-- Both translations of the iterator are the same. -/
theorem next_same : pairs.next = MachoRelocPairs.next := by with_unfolding_all rfl
theorem start_same (r : Slice Info) (cpu : Std.I32) : bald_macho_link_util.bald_macho_read.pairs.paired_relocations r cpu =
    bald_macho_reloc.bald_macho_read.pairs.paired_relocations r cpu := by with_unfolding_all rfl

theorem yields {s} {ps : List PairedRelocation} (h : IteratorStream.Reads MachoRelocPairs.next s ps) : Reads s ps := by
  induction h with
  | nil stop => exact .nil (by rw [next_same]; exact stop)
  | cons step _ ih => exact .cons (by rw [next_same]; exact step) ih

/-- **The iterator gives the Lean linker's fixups**, for relocations that both accept. -/
theorem reads_fixups {relocs : Slice Info} {arch : MachoLink.Arch} {n : Numbering} {size : Nat} {fs : List Fixup}
    (h : fold arch n size .nothing (relocs.val.map row) = .ok fs) {s} (start : bald_macho_link_util.bald_macho_read.pairs.paired_relocations relocs (MachoRelocPairs.cputype arch) = ok s) :
    ∃ ps, Reads s ps ∧ List.Forall₂ (Says n relocs) (ps.filter fun x => !second x) fs := by
  obtain ⟨s',ps,run,reads,all⟩ := MachoRelocPairs.pairs_exact relocs arch n size fs h
  cases ParFold.same ((start_same _ _ ▸ start).symm.trans run)
  exact ⟨ps,yields reads,all⟩

/-- Only a difference has a second half, and its first record isn't an address. -/
def Halved (p : PairedRelocation) : Prop := ∀ m, p.pairing = .Subtrahend m → (record p.reloc).code ≠ 0 ∧ (record p.reloc).code ≠ 11

private theorem half {c : Std.U8} (h : (match c with | 2#uscalar => ok true | 3#uscalar => ok true | 8#uscalar => ok true | 9#uscalar => ok true | _ => ok false : Result Bool) = ok true) :
    c.val ≠ 0 ∧ c.val ≠ 11 := by
  constructor <;> intro is
  · obtain rfl : c = 0#u8 := UScalar.eq_of_val_eq is
    cases ParFold.same h
  · obtain rfl : c = 11#u8 := UScalar.eq_of_val_eq is
    cases ParFold.same h

private theorem kinds {d : bald_macho_read.pairs.Dialect} {c : Std.U8} (first : (match d with
        | .Arm64 => ok (decide (c = bald_macho_types.ARM64_RELOC_SUBTRACTOR))
        | .Arm => (match c with | 2#uscalar => ok true | 3#uscalar => ok true | 8#uscalar => ok true | 9#uscalar => ok true | _ => ok false)
        | .X86_64 => ok (decide (c = bald_macho_types.X86_64_RELOC_SUBTRACTOR))
        | .Other => ok (decide (c = bald_macho_types.ARM64_RELOC_SUBTRACTOR)) : Result Bool) = ok true) : c.val ≠ 0 ∧ c.val ≠ 11 := by
  have one : bald_macho_types.ARM64_RELOC_SUBTRACTOR.val = 1 := by simp [bald_macho_types.ARM64_RELOC_SUBTRACTOR]
  have five : bald_macho_types.X86_64_RELOC_SUBTRACTOR.val = 5 := by simp [bald_macho_types.X86_64_RELOC_SUBTRACTOR]
  cases d with
  | Arm64 => rw [of_decide_eq_true (ParFold.same first),one]; decide
  | Arm => exact half first
  | X86_64 => rw [of_decide_eq_true (ParFold.same first),five]; decide
  | Other => rw [of_decide_eq_true (ParFold.same first),one]; decide

/-- The last steps of a round. -/
private theorem ends {relocs : Slice Info} {arm : Bool} {index i : Std.Usize} {val : Info} {e} {r} {fh b1 b2 : Bool} (first : fh = true → (record val).code ≠ 0 ∧ (record val).code ≠ 11)
    (h : (if b1 then ok (.done (some ⟨index,val,e,.Minuend⟩,i,b2)) else if fh then do
        let o1 ← bald_macho_link_util.bald_macho_read.pairs.minuend relocs i arm
        ok (.done (some ⟨index,val,e,.Subtrahend o1⟩,i,true)) else ok (.done (some ⟨index,val,e,.Single⟩,i,b2)) :
      Result (ControlFlow (Std.Usize × Option bald_macho_read.pairs.ExplicitAddend) (Option PairedRelocation × Std.Usize × Bool))) = ok r) :
    ∀ y, r = .done y → ∀ p, y.1 = some p → Halved p := by
  split at h
  · cases ParFold.same h; rintro _ ⟨⟩ p ⟨⟩ m eq; cases eq
  · split at h
    · rename_i f
      obtain ⟨_,_,h⟩ := PartialLoop.bound h
      cases ParFold.same h; rintro _ ⟨⟩ p ⟨⟩ _ _; exact first f
    · cases ParFold.same h; rintro _ ⟨⟩ p ⟨⟩ m eq; cases eq

open PartialLoop (bound returns) in
theorem halved_next {s s'} {p : PairedRelocation} (run : pairs.next s = ok (some p,s')) : Halved p := by
  replace run : bald_macho_link_util.bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next s = ok (some p,s') := run
  unfold bald_macho_link_util.bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next at run
  obtain ⟨arm,_,run⟩ := bound run
  obtain ⟨⟨o,i,b⟩,loops,run⟩ := bound run
  cases ParFold.same run
  unfold bald_macho_link_util.bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop at loops
  refine returns (fun _ => True) (fun r => ∀ p, r.1 = some p → Halved p) ?_ trivial loops p rfl
  rintro ⟨index,e⟩ r _ h
  unfold bald_macho_link_util.bald_macho_read.pairs.PairedRelocations.Insts.CoreIterTraitsIteratorIteratorPairedRelocation.next_loop.body at h
  obtain ⟨o,_,h⟩ := bound h
  cases o with
  | none =>
    obtain ⟨cf,b,h⟩ := bound h
    cases ParFold.same b
    obtain ⟨o,b,h⟩ := bound h
    cases ParFold.same b
    cases ParFold.same h
    rintro p ⟨⟩
  | some val =>
    obtain ⟨cf,b,h⟩ := bound h
    cases ParFold.same b
    obtain ⟨i,_,h⟩ := bound h
    obtain ⟨c,type,vc⟩ := type_is val
    split at h
    · rw [type,bind_ok] at h
      split at h
      · obtain ⟨_,_,h⟩ := bound h
        cases ParFold.same h; trivial
      · obtain ⟨fh,first,h⟩ := bound h
        obtain ⟨⟨b1,b2⟩,_,h⟩ := bound h
        have := ends (fun t => by rw [← vc]; exact kinds (d := s.dialect) (by rw [t] at first; exact first)) h
        match r, this with
        | .cont _, _ => trivial
        | .done y, this => exact this y rfl
    · obtain ⟨fh,first,h⟩ := bound h
      obtain ⟨⟨b1,b2⟩,_,h⟩ := bound h
      simp only [type,bind_ok] at first
      have := ends (fun t => by rw [← vc]; exact kinds (d := s.dialect) (by rw [t] at first; exact first)) h
      match r, this with
      | .cont _, _ => trivial
      | .done y, this => exact this y rfl

theorem halved {s} {ps : List PairedRelocation} (h : Reads s ps) : ∀ p ∈ ps, Halved p := by
  induction h with
  | nil => intro p m; cases m
  | cons step _ ih =>
    intro p m
    rcases List.mem_cons.mp m with rfl | m
    · exact halved_next step
    · exact ih p m

/-- A section of an object that Bald looks for pointers in, and the Lean linker's fixups there. -/
structure Source (input : PointerInputs) (arch : MachoLink.Arch) (n : Numbering) (size : Nat) (o k : Std.Usize) (obj : bald_macho_input.MachoObject) (sec : bald_macho_input.MachoSection)
    (start : Std.U64) (fs : List Fixup) : Prop where
  object : input.objects.val[o.val]? = some obj
  part : obj.sections.val[k.val]? = some sec
  cpu : obj.cputype = MachoRelocPairs.cputype arch
  reads : fold arch n size .nothing (sec.relocs.val.map row) = .ok fs
  /-- It is in the image, and the relocations are marked as having pointers. -/
  there : ∃ s, pointer_section input o k = ok (some (start,s))
  owned : owns_fixups input.out_sections input.placements o k = ok true

namespace Pick
theorem left {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {y} (m : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨x,m,r⟩ := ih m; exact ⟨x,List.mem_cons_of_mem _ m,r⟩
theorem right {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {x} (m : x ∈ xs) : ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases m
  | cons one _ ih =>
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨_,List.mem_cons_self,one⟩
    · obtain ⟨y,m,r⟩ := ih m; exact ⟨y,List.mem_cons_of_mem _ m,r⟩
end Pick

/-- A fixup that can be a pointer. -/
def Whole (f : Fixup) : Prop := (f.kind.code = 0 ∨ f.kind.code = 11) ∧ f.kind.width = 8 ∧ f.kind.minus = none

variable {arch : MachoLink.Arch} {n : Numbering} {size : Nat} {start : Std.U64} {fs : List Fixup}

theorem not_arm (arch : MachoLink.Arch) : MachoRelocPairs.cputype arch ≠ bald_macho_types.CPU_TYPE_ARM := by
  unfold bald_macho_types.CPU_TYPE_ARM; cases arch <;> decide

/-- Only fields of four bytes are narrow. -/
theorem narrow_is (obj : bald_macho_input.MachoObject) (sec : bald_macho_input.MachoSection) (r : Info) (whole : (record r).length = 3) : is_narrow obj sec r = ok false := by
  obtain ⟨c,type,_⟩ := type_is r
  obtain ⟨w,width,vw⟩ := width_is r
  have wide : ¬ w = 4#usize := by
    intro h
    rw [h,whole] at vw
    exact absurd vw (by decide)
  have pc : ∃ b, bald_macho_types.RelocationInfo.pcrel r = ok b := ⟨_,by straight [bald_macho_types.RelocationInfo.pcrel]⟩
  obtain ⟨b,pc⟩ := pc
  obtain ⟨d,holds⟩ : ∃ d, holds_descriptors sec = ok d := ⟨_,(Straight.pass rfl _).trans rfl⟩
  unfold is_narrow
  simp only [holds,bind_ok,type,pc,width,wide,decide_false]
  repeat' split
  all_goals rfl

theorem state_is (src : Source input arch n size o k obj sec start fs) {start' s} (run : pointer_section input o k = ok (some (start',s))) :
    start' = start ∧ bald_macho_link_util.bald_macho_read.pairs.paired_relocations (alloc.vec.Vec.deref sec.relocs) (MachoRelocPairs.cputype arch) = ok s := by
  obtain ⟨s',there⟩ := src.there
  cases ParFold.same (there.symm.trans run)
  refine ⟨rfl,?_⟩
  have a : Slice.index_usize input.objects o = ok obj := by simp [Slice.index_usize,src.object]
  have b : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice bald_macho_input.MachoSection) obj.sections k = ok sec := by
    simp only [alloc.vec.Vec.index,core.slice.index.Usize.index,core.slice.index.SliceIndexUsizeSlice,Slice.index_usize]
    rw [show obj.sections.slice[k]? = some sec from src.part]
  unfold pointer_section at run
  rw [a,bind_ok,b,bind_ok] at run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  split at run
  · cases ParFold.same run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  obtain ⟨_,_,run⟩ := PartialLoop.bound run
  split at run
  swap; · cases ParFold.same run
  obtain ⟨z,_,run⟩ := PartialLoop.bound run
  cases z with
  | none =>
    obtain ⟨cf,e,run⟩ := PartialLoop.bound run
    cases ParFold.same e
    cases ParFold.same run
  | some z =>
    obtain ⟨cf,e,run⟩ := PartialLoop.bound run
    cases ParFold.same e
    obtain ⟨pr,made,run⟩ := PartialLoop.bound run
    cases ParFold.same run
    rw [src.cpu] at made; exact made

/-- The relocations of the section, in order. -/
theorem listed (src : Source input arch n size o k obj sec start fs) : ∃ s ps, pointer_section input o k = ok (some (start,s)) ∧ Reads s ps ∧
    List.Forall₂ (Says n (alloc.vec.Vec.deref sec.relocs)) (ps.filter fun x => !second x) fs := by
  obtain ⟨s,there⟩ := src.there
  obtain ⟨_,run⟩ := state_is src there
  have reads := src.reads
  rw [show sec.relocs.val = (alloc.vec.Vec.deref sec.relocs).val by simp [alloc.vec.Vec.deref]] at reads
  obtain ⟨ps,items,all⟩ := reads_fixups reads run
  exact ⟨s,ps,there,items,all⟩

/-- **Bald finds each pointer that the Lean linker does.** -/
theorem finds (src : Source input arch n size o k obj sec start fs) {f : Fixup} (m : f ∈ fs) (whole : Whole f) :
    ∃ j p, Place input o k j obj sec start p ∧ second p = false ∧ Says n (alloc.vec.Vec.deref sec.relocs) p f := by
  obtain ⟨s,ps,there,items,all⟩ := listed src
  obtain ⟨p,mp,told⟩ := Pick.left all m
  obtain ⟨mp,first⟩ := List.mem_filter.mp mp
  have first : second p = false := by simpa using first
  obtain ⟨j,at_⟩ := List.mem_iff_getElem?.mp mp
  have arch_ : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM := by rw [src.cpu]; exact not_arm arch
  obtain ⟨kind,width,minus⟩ := whole
  have shape : ((record p.reloc).code = 0 ∨ (record p.reloc).code = 11) ∧ (record p.reloc).length = 3 := by
    obtain ⟨_,t,_,is⟩ := told
    split at is
    · subst is; exact ⟨kind,Nat.pow_right_injective (Nat.le_refl 2) (width : 2^_ = 2^3)⟩
    · obtain ⟨_,_,rfl⟩ := is; cases minus
    · cases is
  exact ⟨j,p,⟨src.object,src.part,⟨s,ps,there,items,at_⟩,(takes src.object src.part arch_ (narrow_is obj sec p.reloc shape.2)).mpr ⟨first,shape⟩,src.owned⟩,first,told⟩

/-- **And takes nothing else for one.** -/
theorem others (src : Source input arch n size o k obj sec start fs) {j p} (place : Place input o k j obj sec start p) (narrow : is_narrow obj sec p.reloc = ok false) :
    second p = false ∧ ∃ f ∈ fs, Whole f ∧ Says n (alloc.vec.Vec.deref sec.relocs) p f := by
  obtain ⟨s,ps,there,items,all⟩ := listed src
  obtain ⟨object,part,⟨s',ps',there',items',at_⟩,pointer,_⟩ := place
  cases ParFold.same (there.symm.trans there')
  obtain rfl := items.unique items'
  have arch_ : obj.cputype ≠ bald_macho_types.CPU_TYPE_ARM := by rw [src.cpu]; exact not_arm arch
  obtain ⟨first,kind,width⟩ := (takes src.object src.part arch_ narrow).mp pointer
  have mp := List.mem_of_getElem? at_
  obtain ⟨f,mf,told⟩ := Pick.right all (List.mem_filter.mpr ⟨mp,by simp [first]⟩)
  refine ⟨first,f,mf,?_,told⟩
  obtain ⟨_,t,_,is⟩ := told
  split at is
  · subst is; exact ⟨kind,(by rw [show (row p.reloc).length = 3 from width]; rfl),rfl⟩
  · rename_i eq
    have := halved items p mp _ eq
    rcases kind with h | h
    · exact absurd h this.1
    · exact absurd h this.2
  · cases is

#print axioms finds
#print axioms others

end MachoPointerPairs
