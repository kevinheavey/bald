import GcStartStop
import LoopRounds
import Straight

/-! Which sections of an object a marker such as `__start_x` selects. -/
open Aeneas Aeneas.Std Result bald_gc_start_stop
open bald_input_types (ObjectFile)
namespace SelectedSections
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ] {N : Type}

private theorem split {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (do let x ← m; f x) = ok y) :
    ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => exact ⟨x,rfl,by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

private theorem round {α β : Type} {body : α → Result (ControlFlow α β)} {x : α} {y : β} (h : loop body x = ok y) :
    (∃ x', body x = ok (.cont x') ∧ loop body x' = ok y) ∨ body x = ok (.done y) := by
  cases first : body x with
  | vis e k => rw [loop.eq_1,first] at h; simp at h
  | div => rw [loop.eq_1,first] at h; simp at h
  | ret c =>
    cases c with
    | cont x' => exact .inl ⟨x',rfl,by rwa [LoopRounds.more first] at h⟩
    | done z => rw [LoopRounds.last first] at h; exact .inr (by rw [ok_injective h])

private theorem read {α : Type} (xs : Slice α) {i : Std.Usize} {x : α} (h : xs.val[i.val]? = some x) : Slice.index_usize xs i = ok x := by
  unfold Slice.index_usize; simp only [Slice.getElem?_Usize_eq,h]

/-- The bit of a name's length. -/
def lengthBit (n : Nat) : Std.U64 := ⟨1#64 <<< min n 63⟩

def alloc (h : bald_elf_abi.Shdr) : Bool := h.sh_flags &&& 2#u64 != 0#u64
def linkOrder (h : bald_elf_abi.Shdr) : Bool := h.sh_flags &&& 128#u64 != 0#u64

/-- What the tables of a file say about a section before its name is read. -/
def Maybe (o : ObjectFile) (lengths : Std.U64) (i : Nat) : Bool := match o.sections.val[i]? with
  | none => false
  | some h => (match o.sec_name_lens.val[i]? with
      | some l => l.val == 0 || (lengths &&& lengthBit (l.val - 1)) != 0#u64
      | none => true) && (match o.sec_class.val[i]? with
      | some c => c &&& 1#u8 != 0#u8
      | none => alloc h)

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; rw [Straight.shl _ _ (by decide)]; rfl
private theorem order_flag : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by
  unfold bald_elf_types.SHF_LINK_ORDER; rw [Straight.shl _ _ (by decide)]; rfl

private theorem bit_exact (n : Std.Usize) : selection.length_bit n = ok (lengthBit n.val) := by
  have shift (k : Std.Usize) (small : k.val < 64) : (1#u64 <<< k : Result Std.U64) = ok ⟨1#64 <<< k.val⟩ := by
    change UScalar.shiftLeft 1#u64 k.val = _
    simp only [UScalar.shiftLeft]; rw [ite_eq_left (by simpa using small)]; rfl
  have wraps (k : Std.Usize) (small : k.val < 64) : Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 k) = ⟨1#64 <<< k.val⟩ := by
    have same : (UScalar.cast .U32 k : Std.U32).val = k.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    rw [Straight.shlU64By _ _ (by omega),same]; rfl
  unfold selection.length_bit lengthBit
  have one (m : Std.Usize) (small : m.val ≤ 63) : (1#u64 <<< m : Result Std.U64) = ok ⟨1#64 <<< m.val⟩ ∧
      Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 m) = ⟨1#64 <<< m.val⟩ := ⟨shift m (by omega),wraps m (by omega)⟩
  by_cases h : n.val < 63
  · have h' : n < 63#usize := by scalar_tac
    simp only [h',ite_true,bind_ok,one n (by omega),show min n.val 63 = n.val by omega]
  · have h' : ¬n < 63#usize := by scalar_tac
    simp only [h',ite_false,bind_ok,one 63#usize (by simp),show min n.val 63 = 63 by omega]
    rfl

private theorem length_exact (l : bald_input_types.SectionNameLength) :
    ∃ r, bald_input_types.SectionNameLength.get l = ok r ∧ r.map (·.val) = if UScalar.val (ty := .U32) l = 0 then none else some (UScalar.val (ty := .U32) l - 1) := by
  change Std.U32 at l
  unfold bald_input_types.SectionNameLength.get
  by_cases zero : l = 0#u32
  · simp [zero]
  · have pos : 1 ≤ l.val := by scalar_tac
    obtain ⟨m,minus,value,_⟩ := Straight.result (UScalar.sub_spec (x := l) (y := 1#u32) (by simpa using pos))
    have wrap : Std.U32.wrapping_sub l 1#u32 = m := ok_injective ((Straight.sub l 1#u32 (by simpa using pos)).symm.trans minus)
    have value : m.val = l.val - 1 := by simpa using value
    have nz : l.val ≠ 0 := by omega
    simp only [zero,ite_false,minus,wrap,lift,bind_ok]
    exact ⟨_,rfl,by simp [nz,value]⟩

omit [Calls σ] in
theorem candidate_exact (o : ObjectFile) (lengths : Std.U64) (i : Std.Usize) : selection.candidate o lengths i = ok (Maybe o lengths i.val) := by
  have size : (Slice.len o.sections).val = o.sections.val.length := by simp
  have lens : (Slice.len o.sec_name_lens).val = o.sec_name_lens.val.length := by simp
  have classes : (Slice.len o.sec_class).val = o.sec_class.val.length := by simp
  unfold selection.candidate Maybe
  simp only [ge_iff_le,UScalar.le_equiv,UScalar.lt_equiv,size,lens,classes,alloc_flag,bit_exact,bald_section_class.SectionClass.alloc,
    bald_section_class.SectionClass.ALLOC]
  by_cases out : o.sections.val.length ≤ i.val
  · simp only [out,ite_true,List.getElem?_eq_none out]
  have here := List.getElem?_eq_getElem (l := o.sections.val) (i := i.val) (by omega)
  simp only [out,ite_false,here,read _ here,bind_ok,lift]
  by_cases known : i.val < o.sec_name_lens.val.length
  · have name_ := List.getElem?_eq_getElem known
    obtain ⟨r,get,is⟩ := length_exact o.sec_name_lens.val[i.val]
    simp only [known,ite_true,name_,read _ name_,bind_ok,get]
    have rest : (if i.val < o.sec_class.val.length then (do let sc ← Slice.index_usize o.sec_class i; ok (sc &&& 1#u8 != 0#u8))
        else ok (o.sections.val[i.val].sh_flags &&& 2#u64 != 0#u64)) = ok (match o.sec_class.val[i.val]? with
          | some c => c &&& 1#u8 != 0#u8
          | none => alloc o.sections.val[i.val]) := by
      by_cases dense : i.val < o.sec_class.val.length
      · have class_ := List.getElem?_eq_getElem dense
        simp only [dense,ite_true,class_,read _ class_,bind_ok]
      · simp only [dense,ite_false,List.getElem?_eq_none (Nat.le_of_not_lt dense),alloc]
    generalize o.sec_name_lens.val[i.val] = l at is ⊢
    change Std.U32 at l
    cases r with
    | none =>
      have zero : l.val = 0 := by
        by_contra no
        simp [no] at is
      simp only [rest,zero,beq_self_eq_true,Bool.true_or,Bool.true_and]
    | some n =>
      have some_ : ¬l.val = 0 ∧ n.val = l.val - 1 := by
        by_cases zero : l.val = 0
        · simp [zero] at is
        · simpa [zero] using is
      simp only [rest,some_.2,beq_eq_false_iff_ne.mpr some_.1,Bool.false_or]
      by_cases off : lengths &&& lengthBit (l.val - 1) = 0#u64 <;> simp [off]
  · simp only [known,ite_false,List.getElem?_eq_none (Nat.le_of_not_lt known),Bool.true_and]
    by_cases dense : i.val < o.sec_class.val.length
    · have class_ := List.getElem?_eq_getElem dense
      simp only [dense,ite_true,class_,read _ class_,bind_ok]
    · simp only [dense,ite_false,List.getElem?_eq_none (Nat.le_of_not_lt dense),alloc]

omit [Calls σ] in
private theorem eta (o : ObjectFile) : (⟨o.«name»,o.cache_record,o.data,o.e_machine,o.elf32,o.big_endian,o.e_flags,o.origin,
    o.name_flags,o.section_features,o.common_storage,o.has_deplibs,o.attributes_section,o.sections,o.shstrtab,o.symbols,
    o.strtab,o.shndx_ext,o.first_global,o.local_frames, o.relas,o.lazy_relas,o.storage,o.alloc_rela_count,o.comdat_groups,
    o.comdat_order,o.comdat_offsets,o.comdat_bytes,o.gsym_meta,o.sec_name_lens,o.sec_class,o.copied_bytes,o.section_sizes,
    o.merge_bytes,o.versioned_globals,o.symbol_features,o.has_merge_symbol,o.may_have_link_order,o.unknown_alloc_type,o.nonalloc_relocations,o.link_order_sections,
    o.version_codes,o.place_hints,o.decompressed⟩ : ObjectFile) = o := rfl

/-- Section `i` has the wanted name of number `n`. -/
def Picks (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (link_order : Bool) (i : Std.Usize) (n : Std.U32) : Prop :=
  ∃ h text, o.sections.val[i.val]? = some h ∧ (link_order = true ∨ linkOrder h = false) ∧
    ObjectFile.section_name_at o i = ok text ∧ names_.number names text = ok (some n)

theorem wanted_exact (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (link_order : Bool) (i : Std.Usize) {r : Option Std.U32}
    (run : selection.wanted names_ o names link_order i = ok r) (n : Std.U32) : Picks names_ o names link_order i n ↔ r = some n := by
  unfold selection.wanted at run
  have named {text : Slice Std.U8} (at_ : ObjectFile.section_name_at o i = ok text) (number : names_.number names text = ok r)
      (order : ∀ h, o.sections.val[i.val]? = some h → link_order = true ∨ linkOrder h = false) :
      Picks names_ o names link_order i n ↔ r = some n := by
    constructor
    · rintro ⟨_,_,_,_,at',number'⟩
      obtain rfl := ok_injective (at_.symm.trans at')
      exact ok_injective (number.symm.trans number')
    · rintro rfl
      obtain ⟨h,there,_⟩ := split (by unfold ObjectFile.section_name_at at at_; exact at_)
      unfold Slice.index_usize at there
      split at there
      · simp at there
      · rename_i y here
        have here : o.sections.val[i.val]? = some y := by simpa using here
        exact ⟨y,text,here,order y here,at_,number⟩
  cases link_order with
  | true =>
    simp only [ite_true] at run
    obtain ⟨text,at_,run⟩ := split run
    exact named at_ run fun _ _ => .inl rfl
  | false =>
    simp only [Bool.false_eq_true,ite_false,order_flag,bind_ok,lift] at run
    obtain ⟨h,there,run⟩ := split run
    have here : o.sections.val[i.val]? = some h := by
      unfold Slice.index_usize at there
      split at there
      · simp at there
      · rename_i y here
        rw [ok_injective there] at here
        simpa using here
    by_cases order : linkOrder h = true
    · rw [ite_eq_left (by exact order)] at run
      obtain rfl := ok_injective run
      refine iff_of_false ?_ (by simp)
      rintro ⟨h',_,here',either,_⟩
      rw [here,Option.some.injEq] at here'
      subst here'
      simp [order] at either
    · rw [ite_eq_right (by exact order)] at run
      obtain ⟨text,at_,run⟩ := split run
      refine named at_ run fun h' here' => .inr ?_
      rw [here,Option.some.injEq] at here'
      subst here'
      simpa using order

/-- The walk stops at section `i`, for the name of number `n`. -/
def Hit (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (link_order : Bool) (lengths : Std.U64) (i : Std.Usize) (n : Std.U32) : Prop :=
  Maybe o lengths i.val = true ∧ Picks names_ o names link_order i n

/-- The ring has the tests of the next eight sections. -/
def Ahead (o : ObjectFile) (s : selection.Selection) : Prop :=
  ∀ j < 8, s.ring.val[(s.next.val + j) % 8]? = some (Maybe o s.lengths (s.next.val + j))

/-- What a step of the walk from `s` to `s'` returns: the next section that it stops at, if there is one. -/
def Step (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (s s' : selection.Selection) (r : Option (Std.Usize × Std.U32)) : Prop :=
  s'.lengths = s.lengths ∧ s'.link_order = s.link_order ∧ Ahead o s' ∧ match r with
    | some (i,m) => s.next.val ≤ i.val ∧ s'.next.val = i.val + 1 ∧ Hit names_ o names s.link_order s.lengths i m ∧
        ∀ j k, s.next.val ≤ j.val → j.val < i.val → ¬Hit names_ o names s.link_order s.lengths j k
    | none => ∀ j k, s.next.val ≤ j.val → ¬Hit names_ o names s.link_order s.lengths j k

theorem advance_exact (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (room : o.sections.val.length + 8 ≤ Std.Usize.max) :
    ∀ (n : Nat) (s s' : selection.Selection) (r : Option (Std.Usize × Std.U32)), o.sections.val.length - s.next.val = n → Ahead o s →
      s.advance names_ o names = ok (r,s') →
      Step names_ o names s s' r
  | n,s,s',r,left,ahead,run => by
    unfold selection.Selection.advance selection.Selection.advance_loop at run
    obtain ⟨⟨r₁,lengths₁,order₁,next₁,ring₁⟩,walk,out⟩ := split run
    have out := ok_injective out
    simp only [Prod.mk.injEq] at out
    obtain ⟨rfl,rfl⟩ := out
    have size : (Slice.len o.sections).val = o.sections.val.length := by simp
    by_cases more : s.next.val < o.sections.val.length
    · obtain ⟨slot,rem,slot_⟩ := Straight.result (UScalar.rem_spec s.next (y := 8#usize) (by simp))
      have slot_ : slot.val = s.next.val % 8 := by simpa using slot_
      obtain ⟨far,plus8,wrap8,far_⟩ := Straight.plusSize s.next 8#usize (by simp; omega)
      obtain ⟨up,plus1,wrap1,up_⟩ := Straight.plusSize s.next 1#usize (by simp; omega)
      have far_ : far.val = s.next.val + 8 := by simpa using far_
      have up_ : up.val = s.next.val + 1 := by simpa using up_
      have length8 : s.ring.val.length = 8 := by simp
      have here : Array.index_usize s.ring slot = ok (Maybe o s.lengths s.next.val) := by
        have := ahead 0 (by omega)
        rw [Nat.add_zero,← slot_] at this
        unfold Array.index_usize
        simp only [Array.getElem?_Usize_eq,this]
      let ring' : Array Bool 8#usize := s.ring.set slot (Maybe o s.lengths far.val)
      have mut_ : Array.index_mut_usize s.ring slot = ok (Maybe o s.lengths s.next.val,s.ring.set slot) := by
        unfold Array.index_mut_usize; rw [here]; simp
      have ahead' (order : Bool) : Ahead o ⟨s.lengths,order,up,ring'⟩ := by
        intro j small
        simp only [ring',Array.set_val_eq,up_,slot_]
        by_cases last : j = 7
        · subst last
          rw [show (s.next.val + 1 + 7) % 8 = s.next.val % 8 by omega,List.getElem?_set_self (by omega),far_]
        · rw [List.getElem?_set_ne (by omega)]
          simpa only [Nat.add_assoc,Nat.add_comm 1 j] using ahead (j+1) (by omega)
      have onward (walk : (⟨s.lengths,s.link_order,up,ring'⟩ : selection.Selection).advance names_ o names = ok (r₁,⟨lengths₁,order₁,next₁,ring₁⟩))
          (miss : ∀ k, ¬Hit names_ o names s.link_order s.lengths s.next k) :
          Step names_ o names s ⟨lengths₁,order₁,next₁,ring₁⟩ r₁ := by
        have rest := advance_exact names_ o names room _ _ _ _ rfl (ahead' s.link_order) walk
        simp only [Step,up_] at rest
        refine ⟨rest.1,rest.2.1,rest.2.2.1,?_⟩
        have below := rest.2.2.2
        have first (j : Std.Usize) (k : Std.U32) (low : s.next.val ≤ j.val) (h : s.next.val + 1 ≤ j.val → ¬Hit names_ o names s.link_order s.lengths j k) :
            ¬Hit names_ o names s.link_order s.lengths j k := by
          by_cases eq : j.val = s.next.val
          · rw [UScalar.eq_of_val_eq eq]; exact miss k
          · exact h (by omega)
        cases r₁ with
        | none => exact fun j k low => first j k low fun low => below j k low
        | some found =>
          obtain ⟨i,m⟩ := found
          exact ⟨by omega,below.2.1,below.2.2.1,fun j k low high => first j k low fun low => below.2.2.2 j k low high⟩
      have again (walk : loop (fun s => selection.Selection.advance_loop.body names_ o o.cache_record o.e_machine o.elf32 o.big_endian o.e_flags o.origin
            o.name_flags o.section_features o.common_storage o.has_deplibs o.attributes_section o.first_global o.local_frames o.relas o.alloc_rela_count
            o.copied_bytes o.section_sizes o.merge_bytes o.versioned_globals o.symbol_features o.has_merge_symbol o.may_have_link_order
            o.unknown_alloc_type o.nonalloc_relocations o.decompressed names s) ⟨s.lengths,s.link_order,up,ring'⟩ =
            ok (r₁,lengths₁,order₁,next₁,ring₁)) :
          (⟨s.lengths,s.link_order,up,ring'⟩ : selection.Selection).advance names_ o names = ok (r₁,⟨lengths₁,order₁,next₁,ring₁⟩) := by
        unfold selection.Selection.advance selection.Selection.advance_loop
        exact Straight.pass walk _
      rcases round walk with ⟨next,body,rest⟩ | body
      · simp only [selection.Selection.advance_loop.body,UScalar.lt_equiv,size,more,ite_true,eta,selection.AHEAD,slot_,rem,plus8,wrap8,plus1,wrap1,
          here,mut_,candidate_exact,bind_ok,lift] at body
        obtain ⟨_,_,body⟩ := split body
        by_cases maybe : Maybe o s.lengths s.next.val = true
        · simp only [maybe,ite_true] at body
          obtain ⟨w,want,body⟩ := split body
          have exact_ := wanted_exact names_ o names s.link_order s.next want
          cases w with
          | none =>
            obtain rfl := ControlFlow.cont.inj (ok_injective body)
            exact onward (again rest) fun k hit => by simpa using (exact_ k).mp hit.2
          | some m => cases ok_injective body
        · simp only [maybe,ite_false] at body
          obtain rfl := ControlFlow.cont.inj (ok_injective body)
          exact onward (again rest) fun k hit => maybe hit.1
      · simp only [selection.Selection.advance_loop.body,UScalar.lt_equiv,size,more,ite_true,eta,selection.AHEAD,slot_,rem,plus8,wrap8,plus1,wrap1,
          here,mut_,candidate_exact,bind_ok,lift] at body
        obtain ⟨_,_,body⟩ := split body
        by_cases maybe : Maybe o s.lengths s.next.val = true
        · simp only [maybe,ite_true] at body
          obtain ⟨w,want,body⟩ := split body
          have exact_ := wanted_exact names_ o names s.link_order s.next want
          cases w with
          | none => cases ok_injective body
          | some m =>
            have body := ControlFlow.done.inj (ok_injective body)
            simp only [Prod.mk.injEq] at body
            obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := body
            exact ⟨rfl,rfl,ahead' _,le_refl _,up_,⟨maybe,(exact_ m).mpr rfl⟩,fun j k low high => by omega⟩
        · simp only [maybe,ite_false] at body
          cases ok_injective body
    · rcases round walk with ⟨next,body,rest⟩ | body
      · simp [selection.Selection.advance_loop.body,UScalar.lt_equiv,size,more] at body
      · simp only [selection.Selection.advance_loop.body,UScalar.lt_equiv,size,more,ite_false] at body
        have body := ControlFlow.done.inj (ok_injective body)
        simp only [Prod.mk.injEq] at body
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := body
        refine ⟨rfl,rfl,ahead,fun j k low hit => ?_⟩
        have := hit.1
        rw [Maybe,List.getElem?_eq_none (by omega)] at this
        simp at this
  termination_by n => n
  decreasing_by omega

omit [Calls σ] in
/-- `start` runs the first eight tests. -/
theorem start_exact (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (link_order : Bool) (lengths : Std.U64) {s : selection.Selection}
    (run : selection.Selection.start names_ o names link_order lengths = ok s) :
    s.lengths = lengths ∧ s.link_order = link_order ∧ s.next.val = 0 ∧ Ahead o s := by
  unfold selection.Selection.start selection.Selection.start_loop at run
  obtain ⟨ring,walk,out⟩ := split run
  obtain rfl := ok_injective out
  refine ⟨rfl,rfl,rfl,?_⟩
  suffices ∀ (n : Nat) (ring ring' : Array Bool 8#usize) (i : Std.Usize), 8 - i.val = n → i.val ≤ 8 →
      (∀ j < 8, ring.val[j]? = some (decide (j < i.val) && Maybe o lengths j)) →
      loop (fun (r,i) => selection.Selection.start_loop.body names_ o o.cache_record o.e_machine o.elf32 o.big_endian o.e_flags o.origin
        o.name_flags o.section_features o.common_storage o.has_deplibs o.attributes_section o.first_global o.local_frames o.relas o.alloc_rela_count
        o.copied_bytes o.section_sizes o.merge_bytes o.versioned_globals o.symbol_features o.has_merge_symbol o.may_have_link_order
        o.unknown_alloc_type o.nonalloc_relocations o.decompressed names lengths r i) (ring,i) = ok ring' →
      ∀ j < 8, ring'.val[j]? = some (Maybe o lengths j) by
    intro j small
    have := this _ _ _ _ rfl (by simp) (by
      intro j small
      simp only [Array.repeat_val]
      rw [List.getElem?_replicate_of_lt (by simpa using small)]
      simp) walk j small
    simpa [Nat.mod_eq_of_lt small] using this
  intro n
  induction n with
  | zero =>
    intro ring ring' i left inside have_ walk
    have done_ : ¬i.val < 8 := by omega
    rcases round walk with ⟨next,body,rest⟩ | body
    · simp [selection.Selection.start_loop.body,selection.AHEAD,UScalar.lt_equiv,done_] at body
    · simp only [selection.Selection.start_loop.body,selection.AHEAD,UScalar.lt_equiv] at body
      rw [ite_eq_right (by simpa using done_)] at body
      obtain rfl := ControlFlow.done.inj (ok_injective body)
      intro j small
      rw [have_ j small,decide_eq_true (by omega),Bool.true_and]
  | succ n ih =>
    intro ring ring' i left inside have_ walk
    have more : i.val < 8 := by omega
    have length8 : ring.val.length = 8 := by simp
    obtain ⟨up,plus1,wrap1,up_⟩ := Straight.plusSize i 1#usize (by simp; scalar_tac)
    have up_ : up.val = i.val + 1 := by simpa using up_
    have set_ : Array.update ring i true = ok (ring.set i true) := by
      have := List.getElem?_eq_getElem (l := ring.val) (i := i.val) (by omega)
      unfold Array.update
      simp only [Array.getElem?_Usize_eq,this]
      rfl
    rcases round walk with ⟨next,body,rest⟩ | body
    · simp only [selection.Selection.start_loop.body,selection.AHEAD,UScalar.lt_equiv] at body
      rw [ite_eq_left (by simpa using more)] at body
      simp only [eta,candidate_exact,bind_ok,plus1,wrap1,lift] at body
      obtain ⟨new,store,body⟩ := split body
      obtain rfl := ControlFlow.cont.inj (ok_injective body)
      refine ih new ring' up (by omega) (by omega) ?_ rest
      by_cases maybe : Maybe o lengths i.val = true
      · simp only [maybe,ite_true] at store
        obtain ⟨_,_,store⟩ := split store
        obtain ⟨_,_,store⟩ := split store
        rw [set_] at store
        obtain rfl := ok_injective store
        intro j small
        rw [Array.set_val_eq,up_]
        by_cases same : j = i.val
        · subst same
          rw [List.getElem?_set_self (by omega),maybe]; simp
        · rw [List.getElem?_set_ne (by omega),have_ j small]
          simp only [show j < i.val + 1 ↔ j < i.val by omega]
      · simp only [maybe,ite_false] at store
        obtain rfl := ok_injective store
        intro j small
        rw [have_ j small,up_]
        by_cases same : j = i.val
        · subst same; simp [maybe]
        · simp only [show j < i.val + 1 ↔ j < i.val by omega]
    · simp only [selection.Selection.start_loop.body,selection.AHEAD,UScalar.lt_equiv] at body
      rw [ite_eq_left (by simpa using more)] at body
      simp only [eta,candidate_exact,bind_ok,plus1,wrap1,lift] at body
      obtain ⟨_,_,body⟩ := split body
      cases ok_injective body

/-- What a caller gets that calls `advance` until it returns nothing. -/
inductive Walk (names_ : selection.Wanted N) (o : ObjectFile) (names : N) : selection.Selection → List (Std.Usize × Std.U32) → Prop
  | last {s s'} : s.advance names_ o names = ok (none,s') → Walk names_ o names s []
  | more {s s' x xs} : s.advance names_ o names = ok (some x,s') → Walk names_ o names s' xs → Walk names_ o names s (x :: xs)

/-- The walk returns the sections at or after its place that it stops at, each once and in order. -/
theorem walk_exact (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (room : o.sections.val.length + 8 ≤ Std.Usize.max)
    {s : selection.Selection} {found : List (Std.Usize × Std.U32)} (walk : Walk names_ o names s found) (ahead : Ahead o s) :
    found.Pairwise (·.1.val < ·.1.val) ∧
      ∀ i n, (i,n) ∈ found ↔ s.next.val ≤ i.val ∧ Hit names_ o names s.link_order s.lengths i n := by
  induction walk with
  | last run =>
    have step := advance_exact names_ o names room _ _ _ _ rfl ahead run
    exact ⟨.nil,fun i n => iff_of_false (by simp) fun h => step.2.2.2 i n h.1 h.2⟩
  | @more s s' x xs run _ ih =>
    obtain ⟨i,m⟩ := x
    obtain ⟨lengths_,order_,ahead',low,next_,hit,before⟩ := advance_exact names_ o names room _ _ _ _ rfl ahead run
    obtain ⟨sorted,members⟩ := ih ahead'
    rw [lengths_,order_] at members
    refine ⟨List.pairwise_cons.mpr ⟨fun y mem => ?_,sorted⟩,fun j k => ?_⟩
    · have := ((members y.1 y.2).mp mem).1
      change i.val < y.1.val
      omega
    · rw [List.mem_cons,members,next_]
      constructor
      · rintro (same | ⟨after,h⟩)
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
          exact ⟨low,hit⟩
        · exact ⟨by omega,h⟩
      · rintro ⟨after,h⟩
        rcases Nat.lt_trichotomy j.val i.val with lt | eq | gt
        · exact (before j k after lt h).elim
        · obtain rfl := UScalar.eq_of_val_eq eq
          obtain ⟨_,_,_,_,text,number⟩ := h.2
          obtain ⟨_,_,_,_,text',number'⟩ := hit.2
          obtain rfl := ok_injective (text.symm.trans text')
          exact .inl (by rw [Option.some.inj (ok_injective (number.symm.trans number'))])
        · exact .inr ⟨by omega,h⟩

/-- A file's tables say the truth about its sections, and `lengths` has the bit of each wanted name. -/
structure Tables (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (lengths : Std.U64) : Prop where
  length : ∀ (i : Std.Usize) l text, o.sec_name_lens.val[i.val]? = some l → UScalar.val (ty := .U32) l ≠ 0 →
    ObjectFile.section_name_at o i = ok text → text.val.length = UScalar.val (ty := .U32) l - 1
  loaded : ∀ (i : Nat) c h, o.sec_class.val[i]? = some c → o.sections.val[i]? = some h → (c &&& 1#u8 != 0#u8) = alloc h
  wanted : ∀ text n, names_.number names text = ok (some n) → (lengths &&& lengthBit text.val.length) ≠ 0#u64

/-- A walk over a whole file returns exactly the loaded sections with a wanted name, each once and in order. Without
`link_order` it leaves out the sections with `SHF_LINK_ORDER`. -/
theorem chosen (names_ : selection.Wanted N) (o : ObjectFile) (names : N) (link_order : Bool) (lengths : Std.U64)
    (room : o.sections.val.length + 8 ≤ Std.Usize.max) (tables : Tables names_ o names lengths) {s : selection.Selection}
    (run : selection.Selection.start names_ o names link_order lengths = ok s) {found : List (Std.Usize × Std.U32)}
    (walk : Walk names_ o names s found) :
    found.Pairwise (·.1.val < ·.1.val) ∧ ∀ i n, (i,n) ∈ found ↔
      (∃ h, o.sections.val[i.val]? = some h ∧ alloc h = true) ∧ Picks names_ o names link_order i n := by
  obtain ⟨lengths_,order_,zero,ahead⟩ := start_exact names_ o names link_order lengths run
  obtain ⟨sorted,members⟩ := walk_exact names_ o names room walk ahead
  refine ⟨sorted,fun i n => ?_⟩
  rw [members,lengths_,order_,zero]
  simp only [Nat.zero_le,true_and,Hit]
  refine and_congr_left fun picks => ?_
  obtain ⟨h,text,here,_,name_,number⟩ := picks
  have class_ : (match o.sec_class.val[i.val]? with | some c => c &&& 1#u8 != 0#u8 | none => alloc h) = alloc h := by
    cases c : o.sec_class.val[i.val]? with
    | none => rfl
    | some c' => exact tables.loaded i.val c' h c here
  have length : (match o.sec_name_lens.val[i.val]? with
      | some l => l.val == 0 || (lengths &&& lengthBit (l.val - 1)) != 0#u64
      | none => true) = true := by
    cases l : o.sec_name_lens.val[i.val]? with
    | none => rfl
    | some l' =>
      by_cases none_ : UScalar.val (ty := .U32) l' = 0
      · simp [none_]
      · have bit := tables.wanted text n number
        rw [tables.length i l' text l none_ name_] at bit
        simp [bit]
  simp only [Maybe,here,class_,length,Bool.true_and,Option.some.injEq,exists_eq_left']

#print axioms candidate_exact
#print axioms wanted_exact
#print axioms advance_exact
#print axioms start_exact
#print axioms walk_exact
#print axioms chosen
end SelectedSections
