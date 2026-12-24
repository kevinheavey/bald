import ElfReplaceFirst
import IteratorStream
import IteratorIndex
import Straight

/-! Room that a full link left after a table is taken exactly if one LOAD maps all of it from the file and no other
section has a byte there, in memory or in the file. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_elf_replace_first
set_option linter.unusedSimpArgs false

abbrev Sec := bald_elf_replace_elf.Section
abbrev Seg := bald_elf_replace_elf.Segment

/-- `n` bytes from `a` and `m` bytes from `b` have one in common. -/
def Meets (a n b m : Nat) : Prop := max a b < min (a + n) (b + m)

def Allocated (s : Sec) : Prop := s.flags &&& 2#u64 ≠ 0#u64

/-- A LOAD holds `n` bytes of the table in memory and in the file. -/
def Maps (s : Seg) (t : Sec) (n : Nat) : Prop :=
  s.kind.val = 1 ∧ s.vaddr.val ≤ t.addr.val ∧ t.addr.val + n ≤ s.vaddr.val + min s.filesz.val s.memsz.val ∧
    t.offset.val + s.vaddr.val = t.addr.val + s.offset.val

structure Exclusive (segments : List Seg) (sections : List Sec) (index : Nat) (t : Sec) (n length : Nat) : Prop where
  allocated : Allocated t
  stored : t.kind.val ≠ 0 ∧ t.kind.val ≠ 8
  room : t.size.val ≤ n
  memory : t.addr.val + n < 2^64
  file : t.offset.val + n ≤ length
  mapped : ∃ s ∈ segments, Maps s t n
  alone : ∀ (j : Nat) s, sections[j]? = some s → j ≠ index → s.kind.val ≠ 0 →
    ¬ (Allocated s ∧ Meets t.addr.val n s.addr.val s.size.val) ∧
    ¬ (s.kind.val ≠ 8 ∧ Meets t.offset.val n s.offset.val s.size.val)

private theorem flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by rw [bald_elf_types.SHF_ALLOC]; rfl

/-- An area is refused exactly if it is too small or passes the end of the address space or the file. -/
theorem area_new (v o u c : Std.U64) : ∃ r, bald_elf_replace_spans.cursor.Area.new v o u c = ok r ∧
    ((r = none ∧ ¬ (u.val ≤ c.val ∧ v.val + c.val < 2^64 ∧ o.val + c.val < 2^64)) ∨
      (r = some ⟨v,o,u,c⟩ ∧ u.val ≤ c.val ∧ v.val + c.val < 2^64 ∧ o.val + c.val < 2^64)) := by
  have top : Std.U64.max = 2^64 - 1 := by rw [Std.U64.max]; norm_num [U64.numBits,UScalarTy.numBits]
  have a := Std.U64.checked_add_bv_spec v c
  have b := Std.U64.checked_add_bv_spec o c
  unfold bald_elf_replace_spans.cursor.Area.new
  by_cases big : u > c
  · simp only [big,ite_true]
    exact ⟨_,rfl,.inl ⟨rfl,by have : c.val < u.val := big; omega⟩⟩
  have le : u.val ≤ c.val := by have : ¬ c.val < u.val := big; omega
  simp only [big,ite_false,lift,bind_ok,bind_tc_ok]
  cases h : U64.checked_add v c with
  | none =>
    rw [h] at a
    have : Std.U64.max < v.val + c.val := a
    exact ⟨_,rfl,.inl ⟨rfl,by omega⟩⟩
  | some x =>
    rw [h] at a
    have ha : v.val + c.val ≤ Std.U64.max := a.1
    cases k : U64.checked_add o c with
    | none =>
      rw [k] at b
      have : Std.U64.max < o.val + c.val := b
      exact ⟨_,rfl,.inl ⟨rfl,by omega⟩⟩
    | some y =>
      rw [k] at b
      have hb : o.val + c.val ≤ Std.U64.max := b.1
      exact ⟨_,rfl,.inr ⟨rfl,le,by omega,by omega⟩⟩

private theorem maps_exact (t : Sec) (fin : Std.U64) (n : Nat) (ends : fin.val = t.addr.val + n) (s : Seg) :
    ∃ b, checked_room.closure.Insts.CoreOpsFunctionFnMutTupleShared2SegmentBool.call_mut (t,fin) s = ok (b,(t,fin)) ∧
      (b = true ↔ Maps s t n) := by
  simp only [checked_room.closure.Insts.CoreOpsFunctionFnMutTupleShared2SegmentBool.call_mut,uncurry,Maps]
  by_cases load : s.kind = bald_elf_types.PT_LOAD
  swap
  · simp only [load,ite_false]
    refine ⟨_,rfl,by simp,fun h => absurd (UScalar.eq_of_val_eq ?_) load⟩
    rw [h.1,bald_elf_types.PT_LOAD]; rfl
  have one : s.kind.val = 1 := by rw [load,bald_elf_types.PT_LOAD]; rfl
  simp only [load,ite_true]
  by_cases above : s.vaddr.val ≤ t.addr.val
  swap
  · have : ¬ t.addr ≥ s.vaddr := above
    simp only [this,ite_false]
    exact ⟨_,rfl,by simp,fun h => absurd h.2.1 above⟩
  have : t.addr ≥ s.vaddr := above
  obtain ⟨delta,sub,sub',deltaVal⟩ := Straight.minus64 t.addr s.vaddr above
  obtain ⟨span,cut,cut',spanVal⟩ := Straight.minus64 fin s.vaddr (by omega)
  have least : (core.cmp.impls.OrdU64.min s.filesz s.memsz).val = min s.filesz.val s.memsz.val := by
    rw [core.cmp.impls.OrdU64.min]; split <;> scalar_tac
  simp only [this,ite_true,sub,sub',cut,cut',lift,bind_ok,bind_tc_ok]
  by_cases fits : span.val ≤ min s.filesz.val s.memsz.val
  swap
  · have : ¬ span ≤ core.cmp.impls.OrdU64.min s.filesz s.memsz := by rw [UScalar.le_equiv,least]; exact fits
    simp only [this,ite_false]
    exact ⟨_,rfl,by simp,fun h => absurd h.2.2.1 (by omega)⟩
  have : span ≤ core.cmp.impls.OrdU64.min s.filesz s.memsz := by rw [UScalar.le_equiv,least]; exact fits
  simp only [this,ite_true]
  have sum := Std.U64.checked_add_bv_spec s.offset delta
  cases h : U64.checked_add s.offset delta with
  | none =>
    rw [h] at sum
    have big : Std.U64.max < s.offset.val + delta.val := sum
    have : t.offset.val ≤ Std.U64.max := by scalar_tac
    exact ⟨false,by simp; rfl,by simp,fun h => absurd h.2.2.2 (by omega)⟩
  | some x =>
    rw [h] at sum
    have val : x.val = s.offset.val + delta.val := sum.2.1
    refine ⟨decide (x = t.offset),by simp; rfl,?_⟩
    rw [decide_eq_true_iff]
    refine ⟨fun e => ⟨by rw [← load]; exact one,above,by omega,by rw [← e]; omega⟩,fun h => UScalar.eq_of_val_eq (by have := h.2.2.2; omega)⟩

private theorem overlaps_exact (a fin b m : Std.U64) (n : Nat) (some_ : 0 < n) (ends : fin.val = a.val + n) :
    ∃ r, checked_room.closure_1.Insts.CoreOpsFunctionFnTupleU64U64U64U64Bool.call () (a,fin,b,m) = ok r ∧
      (r = true ↔ Meets a.val n b.val m.val) := by
  simp only [checked_room.closure_1.Insts.CoreOpsFunctionFnTupleU64U64U64U64Bool.call,uncurry,lift,bind_ok,bind_tc_ok,Meets]
  have gap : (core.num.U64.saturating_sub a b).val = a.val - b.val := by
    change (BitVec.ofNat 64 (Max.max 0 (a.val - b.val))).toNat = _
    have : a.val < 2^64 := a.bv.isLt
    rw [BitVec.toNat_ofNat]; omega
  by_cases before : b.val < fin.val
  · have : b < fin := before
    simp only [this,ite_true]
    refine ⟨_,rfl,?_⟩
    rw [decide_eq_true_iff,UScalar.lt_equiv,gap]; omega
  · have : ¬ b < fin := before
    simp only [this,ite_false]
    exact ⟨_,rfl,by simp,by omega⟩

/-- Another section has a byte of the reserved room. -/
def Takes (t : Sec) (n : Nat) (s : Sec) : Prop := s.kind.val ≠ 0 ∧
  ((Allocated s ∧ Meets t.addr.val n s.addr.val s.size.val) ∨ (s.kind.val ≠ 8 ∧ Meets t.offset.val n s.offset.val s.size.val))

private theorem taken_exact (t : Sec) (index : Std.Usize) (fin stop : Std.U64) (n : Nat) (some_ : 0 < n)
    (ends : fin.val = t.addr.val + n) (stops : stop.val = t.offset.val + n) (i : Std.Usize) (s : Sec) :
    ∃ b, checked_room.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7SectionBool.call_mut (index,(),t,fin,stop) (i,s) =
        ok (b,(index,(),t,fin,stop)) ∧ (b = true ↔ i ≠ index ∧ Takes t n s) := by
  obtain ⟨m,memRun,mem⟩ := overlaps_exact t.addr fin s.addr s.size n some_ ends
  obtain ⟨f,fileRun,file⟩ := overlaps_exact t.offset stop s.offset s.size n some_ stops
  have null : s.kind = bald_elf_types.SHT_NULL ↔ s.kind.val = 0 := by
    rw [bald_elf_types.SHT_NULL]; exact UScalar.eq_equiv _ _
  have bits : s.kind = bald_elf_types.SHT_NOBITS ↔ s.kind.val = 8 := by
    rw [bald_elf_types.SHT_NOBITS]; exact UScalar.eq_equiv _ _
  simp only [checked_room.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7SectionBool.call_mut,uncurry,
    checked_room.closure_2.Insts.CoreOpsFunctionFnTuplePairUsizeShared7SectionBool.call,flag,lift,bind_ok,bind_tc_ok,
    bne_iff_ne,ne_eq,null,bits]
  unfold Takes Allocated
  by_cases here : i = index
  · simp only [here,not_true,ite_false,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,by simp⟩
  by_cases none_ : s.kind.val = 0
  · simp only [here,none_,not_true,not_false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,by simp⟩
  have tail : ∃ b, (if ¬ s.kind.val = 8 then checked_room.closure_1.Insts.CoreOpsFunctionFnTupleU64U64U64U64Bool.call ()
      (t.offset,stop,s.offset,s.size) else ok false) = ok b ∧
      (b = true ↔ s.kind.val ≠ 8 ∧ Meets t.offset.val n s.offset.val s.size.val) := by
    by_cases bss : s.kind.val = 8
    · exact ⟨false,by simp [bss],by simp [bss]⟩
    · exact ⟨f,by simp only [bss,not_false_eq_true,ite_true]; exact fileRun,by rw [file]; simp [bss]⟩
  obtain ⟨g,tailRun,tail⟩ := tail
  simp only [here,none_,not_false_eq_true,ite_true]
  by_cases alloc : s.flags &&& 2#u64 = 0#u64
  · simp only [alloc,not_true,ite_false,tailRun,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,by rw [tail]; simp [here,none_,alloc]⟩
  · simp only [alloc,not_false_eq_true,ite_true,memRun,bind_ok,bind_tc_ok]
    cases m with
    | true =>
      simp only [ite_true,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by simp [here,none_,alloc,mem.mp rfl]⟩
    | false =>
      have apart : ¬ Meets t.addr.val n s.addr.val s.size.val := fun h => by have := mem.mpr h; cases this
      simp only [Bool.false_eq_true,ite_false,tailRun,bind_ok,bind_tc_ok]
      exact ⟨_,rfl,by rw [tail]; simp [here,none_,alloc,apart]⟩

/-- Run the first step of a computation whose result is wanted. -/
private theorem after {α β : Type} {m : Result α} {f : α → Result β} {x : α} {q : β → Prop} (run : m = ok x)
    (rest : ∃ r, f x = ok r ∧ q r) : ∃ r, (do let y ← m; f y) = ok r ∧ q r := by
  subst run; simpa only [bind_ok,bind_tc_ok] using rest

private theorem taken {β : Type} {b : Bool} {x y : Result β} {q : β → Prop} (run : b = true) (rest : ∃ r, x = ok r ∧ q r) :
    ∃ r, (if b then x else y) = ok r ∧ q r := by subst run; exact rest

private theorem other {β : Type} {b : Bool} {x y : Result β} {q : β → Prop} (run : b = false) (rest : ∃ r, y = ok r ∧ q r) :
    ∃ r, (if b then x else y) = ok r ∧ q r := by subst run; exact rest

/-- Enumeration pairs each section with its position. -/
private theorem counted {α : Type} (s : Slice α) (rest : List α) : ∀ i : Std.Usize, s.val.drop i.val = rest → ∃ xs,
    IteratorStream.Reads Relr.Dynamic.Extracted.advance (Relr.Dynamic.Extracted.enumerate s i) xs ∧
      ∀ (j : Std.Usize) x, (j,x) ∈ xs ↔ i.val ≤ j.val ∧ s.val[j.val]? = some x := by
  induction rest with
  | nil =>
    intro i here
    refine ⟨[],.nil (Relr.Dynamic.Extracted.stop s i here),fun j x => ?_⟩
    have := List.drop_eq_nil_iff.mp here
    simp only [List.not_mem_nil,false_iff,not_and]
    intro le e
    have := (List.getElem?_eq_some_iff.mp e).1
    omega
  | cons a rest ih =>
    intro i here
    obtain ⟨k,_,kv,step,tail,_⟩ := Relr.Dynamic.Extracted.stepEnum s i a rest here
    obtain ⟨xs,read,mem⟩ := ih k tail
    have first : s.val[i.val]? = some a := by rw [← List.head?_drop,here]; rfl
    refine ⟨(i,a) :: xs,.cons step read,fun j x => ?_⟩
    rw [List.mem_cons,mem,Prod.mk.injEq]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨le,e⟩)
      · exact ⟨Nat.le_refl _,first⟩
      · exact ⟨by omega,e⟩
    · rintro ⟨le,e⟩
      by_cases same : j = i
      · subst same; rw [first] at e; exact .inl ⟨rfl,(Option.some.inj e).symm⟩
      · exact .inr ⟨by have : j.val ≠ i.val := fun h => same (UScalar.eq_of_val_eq h); omega,e⟩

/-- The table stays where it is with its reserved room exactly if nothing else is there. -/
theorem room_exact (segments : Slice Seg) (sections : Slice Sec) (index : Std.Usize) (capacity length : Std.U64) :
    ∃ r, checked_room segments sections index capacity length = ok r ∧
      ∀ area, r = some area ↔ ∃ t, sections.val[index.val]? = some t ∧
        Exclusive segments.val sections.val index.val t capacity.val length.val ∧ area = ⟨t.addr,t.offset,t.size,capacity⟩ := by
  have at_ : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice Sec) sections index = ok sections.val[index.val]? := by
    simp only [core.slice.Slice.get,core.slice.index.SliceIndexUsizeSlice,core.slice.index.Usize.get,Slice.getElem?_Usize_eq]
  simp only [checked_room,at_,core.option.Try.branch,bind_ok,bind_tc_ok]
  cases found : sections.val[index.val]? with
  | none =>
    simp only [core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    exact ⟨none,rfl,by simp⟩
  | some t =>
  simp only
  -- Everything below decides `Exclusive` for this table.
  have refuse (no : ¬ Exclusive segments.val sections.val index.val t capacity.val length.val) :
      ∀ area, (none : Option bald_elf_replace_spans.cursor.Area) = some area ↔ ∃ u, some t = some u ∧
        Exclusive segments.val sections.val index.val u capacity.val length.val ∧ area = ⟨u.addr,u.offset,u.size,capacity⟩ := by
    intro area
    refine ⟨fun h => (Option.some_ne_none _ h.symm).elim,fun ⟨u,e,ex,_⟩ => ?_⟩
    cases e; exact (no ex).elim
  have accept (yes : Exclusive segments.val sections.val index.val t capacity.val length.val) :
      ∀ area, some (⟨t.addr,t.offset,t.size,capacity⟩ : bald_elf_replace_spans.cursor.Area) = some area ↔ ∃ u, some t = some u ∧
        Exclusive segments.val sections.val index.val u capacity.val length.val ∧ area = ⟨u.addr,u.offset,u.size,capacity⟩ := by
    intro area
    refine ⟨fun h => ⟨t,rfl,yes,(Option.some.inj h).symm⟩,fun ⟨u,e,_,h⟩ => ?_⟩
    cases e; rw [h]
  have host : length.val < 2^64 := length.bv.isLt
  obtain ⟨o,newRun,⟨rfl,bad⟩ | ⟨rfl,le,memory,file⟩⟩ := area_new t.addr t.offset t.size capacity
  · simp only [newRun,core.option.FromResidual.from_residual,bind_ok,bind_tc_ok]
    exact ⟨_,rfl,refuse fun ex => bad ⟨ex.room,ex.memory,by have := ex.file; omega⟩⟩
  have top : Std.U64.max = 2^64 - 1 := by rw [Std.U64.max]; norm_num [U64.numBits,UScalarTy.numBits]
  obtain ⟨fin,add,add',finVal⟩ := Straight.plus64 t.addr capacity (by omega)
  obtain ⟨stop,sum,sum',stopVal⟩ := Straight.plus64 t.offset capacity (by omega)
  simp only [newRun,bald_elf_replace_spans.cursor.Area.end,add,add',sum,sum',flag,lift,bind_ok,bind_tc_ok]
  by_cases alloc : t.flags &&& 2#u64 = 0#u64
  · simp only [alloc,ite_true]
    exact ⟨_,rfl,refuse fun ex => ex.allocated alloc⟩
  simp only [alloc,ite_false]
  refine after (x := decide (t.kind.val = 0 ∨ t.kind.val = 8)) (by
    split
    · rename_i h; rw [h]; rfl
    · rename_i h; rw [h]; rfl
    · rename_i a b
      have : ¬ (t.kind.val = 0 ∨ t.kind.val = 8) := by
        rintro (h | h)
        · exact b (UScalar.eq_of_val_eq h)
        · exact a (UScalar.eq_of_val_eq h)
      simp [this]) ?_
  by_cases special : t.kind.val = 0 ∨ t.kind.val = 8
  · simp only [special,decide_true,ite_true]
    exact ⟨_,rfl,refuse fun ex => by have := ex.stored; omega⟩
  simp only [special,decide_false,Bool.false_eq_true,ite_false]
  by_cases past : length.val < stop.val
  · have : stop > length := past
    simp only [this,ite_true]
    exact ⟨_,rfl,refuse fun ex => by have := ex.file; omega⟩
  have : ¬ stop > length := past
  simp only [this,ite_false]
  classical
  choose maps mapsRun mapsVal using fun s => maps_exact t fin capacity.val finVal s
  have iter {α : Type} (s : Slice α) : core.slice.Slice.iter s = ok ⟨s,0⟩ := rfl
  have scan := core.slice.iter.IteratorSliceIter.any_eq
    checked_room.closure.Insts.CoreOpsFunctionFnMutTupleShared2SegmentBool (t,fin) maps mapsRun segments 0
  rw [List.drop_zero] at scan
  refine after (iter segments) (after scan ?_)
  have mapped : segments.val.any maps = true ↔ ∃ s ∈ segments.val, Maps s t capacity.val := by
    simp only [List.any_eq_true,mapsVal]
  cases hit : segments.val.any maps with
  | false =>
    exact ⟨_,rfl,refuse fun ex => by rw [mapped.mpr ex.mapped] at hit; cases hit⟩
  | true =>
  refine taken rfl ?_
  have exclusive (alone : ∀ (j : Nat) s, sections.val[j]? = some s → j ≠ index.val → ¬ Takes t capacity.val s) :
      Exclusive segments.val sections.val index.val t capacity.val length.val := by
    refine ⟨alloc,by omega,le,by omega,by omega,mapped.mp hit,fun j s e ne kind => ?_⟩
    have := alone j s e ne
    unfold Takes at this
    constructor
    · exact fun h => this ⟨kind,.inl h⟩
    · exact fun h => this ⟨kind,.inr h⟩
  by_cases empty : capacity.val = 0
  · have : (capacity != 0#u64) = false := by
      have : capacity = 0#u64 := UScalar.eq_of_val_eq empty
      simp [this]
    refine other this ⟨_,rfl,accept (exclusive fun j s _ _ takes => ?_)⟩
    unfold Takes Meets at takes; omega
  have : (capacity != 0#u64) = true := by
    have : capacity ≠ 0#u64 := fun e => empty (by rw [e]; rfl)
    simp [this]
  refine taken this ?_
  choose takes takesRun takesVal using fun p : Std.Usize × Sec =>
    taken_exact t index fin stop capacity.val (by omega) finVal stopVal p.1 p.2
  obtain ⟨xs,read,mem⟩ := counted sections _ 0#usize rfl
  obtain ⟨_,sweep⟩ := IteratorStream.any (core.iter.traits.iterator.IteratorEnumerate (core.iter.traits.iterator.IteratorSliceIter Sec))
    checked_room.closure_2.Insts.CoreOpsFunctionFnMutTuplePairUsizeShared7SectionBool (index,(),t,fin,stop) takes takesRun read
  have count : core.iter.traits.iterator.Iterator.enumerate.trait_default (core.iter.traits.iterator.IteratorSliceIter Sec) ⟨sections,0⟩ =
    ok (Relr.Dynamic.Extracted.enumerate sections 0#usize) := rfl
  refine after (iter sections) (after count (after sweep ?_))
  cases met : xs.any takes with
  | true =>
    refine ⟨_,rfl,refuse fun ex => ?_⟩
    obtain ⟨⟨j,s⟩,inside,hit⟩ := List.any_eq_true.mp met
    obtain ⟨ne,kind,h⟩ := (takesVal (j,s)).mp hit
    have := ex.alone j.val s ((mem j s).mp inside).2 (fun e => ne (UScalar.eq_of_val_eq e)) kind
    rcases h with h | h
    · exact this.1 h
    · exact this.2 h
  | false =>
    refine ⟨_,rfl,accept (exclusive fun j s e ne takes => ?_)⟩
    have lt := (List.getElem?_eq_some_iff.mp e).1
    have mx := sections.property
    let k : Std.Usize := Std.Usize.ofNatCore j (by scalar_tac)
    have kv : k.val = j := by simp [k]
    have := List.any_eq_true.mpr ⟨(k,s),(mem k s).mpr ⟨by simp,by rw [kv]; exact e⟩,
      (takesVal (k,s)).mpr ⟨fun h => ne (kv.symm.trans (congrArg UScalar.val h)),takes⟩⟩
    rw [met] at this; cases this

#print axioms room_exact
end bald_elf_replace_first
