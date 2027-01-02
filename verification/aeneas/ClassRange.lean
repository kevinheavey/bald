import ReturnsSmall
import ReaderSlots
import GroupFill
import ParseSymbolErrors

/-! The loop over a run of sections refuses only a section that is placed in the order of one that does not exist. -/
open Aeneas Aeneas.Std Result ControlFlow ParseRun
namespace bald_input_parse
open bald_elf_abi (Shdr)
open bald_input_section_classify
variable {σ : Type} [Foreign σ] [Calls σ]

/-- `SHF_LINK_ORDER` with a section number past the table. -/
def Unordered (sections : Slice Shdr) : Prop :=
  ∃ x ∈ sections.val, x.sh_flags &&& 0x80#u64 ≠ 0#u64 ∧ sections.val.length ≤ x.sh_link.val

theorem order_flag : bald_elf_types.SHF_LINK_ORDER = ok 0x80#u64 := by
  unfold bald_elf_types.SHF_LINK_ORDER; rfl

theorem unordered {sections : Slice Shdr} {i : Std.Usize} {x m n l} (at_ : Slice.index_usize sections i = ok x) (flag : bald_elf_types.SHF_LINK_ORDER = ok m)
    (masked : lift (x.sh_flags &&& m) = ok n) (yes : (n != 0#u64) = true) (cast_ : lift (UScalar.cast .Usize x.sh_link) = ok l)
    (past : l ≥ sections.len) : Unordered sections := by
  cases same (order_flag.symm.trans flag)
  cases same masked
  refine ⟨x,List.mem_of_getElem? (at_ok at_),by simpa using yes,?_⟩
  have : sections.len.val ≤ l.val := past
  rw [← same cast_,widened] at this
  exact this

open core.slice.iter (IterMut)
open core.iter.adapters.enumerate (Enumerate IteratorEnumerate.next_mut)
open bald_section_class (SectionClass)

/-- How a class is written back. -/
abbrev Back := SectionClass → Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)

/-- Writing back keeps the number of classes. -/
def Keeps (n : Nat) (back : Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)) : Prop :=
  ∀ e, e.iter.slice.val.length = n → (back e).iter.slice.val.length = n

/-- What one step of the loop says about its error and the number of classes. -/
def Classes (n : Nat) (sections : Slice Shdr) (hints : Slice Std.U32) (it : Enumerate (IterMut SectionClass)) {γ : Type} (hinter : γ) (sum : Summary) :
    ControlFlow (Enumerate (IterMut SectionClass) × (Enumerate (IterMut SectionClass) → Enumerate (IterMut SectionClass)) × γ × Slice Std.U32 × Summary)
      (core.result.Result Summary anyhow.Error × Slice Std.U32 × Enumerate (IterMut SectionClass)) → Prop
  | .cont y => y.1.iter.slice.val.length = n ∧ y.1.iter.i = it.iter.i + 1 ∧ it.iter.i < n ∧ y.1.count.val = it.count.val + 1 ∧ Keeps n y.2.1 ∧
      y.2.2.2.1.val.length = hints.val.length ∧ y.2.2.1 = hinter ∧ y.2.2.2.2.link_order_sections.val.length ≤ sum.link_order_sections.val.length + 1
  | .done z => (∀ e, z.1 = .Err e → Unordered sections) ∧ z.2.2.iter.slice.val.length = n ∧ z.2.1.val.length = hints.val.length ∧
      ∀ s, z.1 = .Ok s → s.link_order_sections = sum.link_order_sections

omit [Foreign σ] [Calls σ] in
/-- What the iterator gives. -/
theorem class_step {n : Nat} {it it' : Enumerate (IterMut SectionClass)} {o restore} (size : it.iter.slice.val.length = n)
    (h : IteratorEnumerate.next_mut (core.iter.traits.iterator.IteratorSliceIterMut SectionClass) it = ok (o,it',restore)) :
    it'.iter.slice.val.length = n ∧ (∀ y, Keeps n fun e => restore e y) ∧
      (o = none ∨ ∃ x, o = some (it.count,x) ∧ it.iter.i < n ∧ it'.iter.i = it.iter.i + 1 ∧ it'.count.val = it.count.val + 1) := by
  have back_ : ∀ y, Keeps n fun e => restore e y := by
    simp only [IteratorEnumerate.next_mut,core.slice.iter.IteratorIterMut.next] at h
    split at h
    all_goals
      peel h with r first
      cases same first
      try peel h with m _m
      cases same h
      intro y e is
      cases y <;> simp [Slice.setAtNat,is]
  obtain ⟨rfl,_,is,_⟩ | ⟨x,rfl,lt,whole,at_,count,_⟩ := slot_step h
  · exact ⟨by rw [is]; exact size,back_,.inl rfl⟩
  · exact ⟨by rw [whole]; exact size,back_,.inr ⟨x,rfl,by omega,at_,count⟩⟩

omit [Foreign σ] [Calls σ] in
theorem index_mut_keeps {T : Type} {s : Slice T} {i} : Every (Slice.index_mut_usize s i) fun r => ∀ w, (r.2 w).val.length = s.val.length := by
  unfold Slice.index_mut_usize
  exact .step fun _ _ => .value fun w => by simp

set_option maxHeartbeats 4000000 in
omit [Calls σ] in
theorem range_step_tells {a b c slots tables e compact lz first nm sections names lengths hinter hints sum n} {it : Enumerate (IterMut SectionClass)} {back}
    (size : it.iter.slice.val.length = n) (keeps : Keeps n back) :
    Every (classify_range_loop.body (σ := σ) a b c slots tables e compact lz first nm sections names lengths it back hinter hints sum)
      (Classes n sections hints it hinter sum) := by
  unfold classify_range_loop.body
  refine Every.step fun p took => ?_
  obtain ⟨o,it',restore⟩ := p
  obtain ⟨size',kept,rfl | ⟨x,rfl,lt,at_,count⟩⟩ := class_step size took
  · exact .value ⟨nofun,keeps _ (kept none _ size'),rfl,fun s is => by cases is; rfl⟩
  have on (w : SectionClass) : Keeps n fun e => back (restore e (some (it.count,w))) := fun e is => keeps _ (kept _ e is)
  have unchanged {s : Summary} (h : s.link_order_sections = sum.link_order_sections) :
      s.link_order_sections.val.length ≤ sum.link_order_sections.val.length + 1 := by
    rw [h]
    exact Nat.le_succ _
  dsimp only [Std.uncurry]
  repeat' first
    | with_reducible refine Every.value ?_
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Enumerate (IterMut SectionClass) × Back =>
          r.2.1 = it' ∧ r.2.2 = (fun w e => restore e (some (it.count,w))) ∧ r.1.link_order_sections = sum.link_order_sections) ?_ ?_
       rotate_left
       rintro ⟨_,_,_⟩ ⟨rfl,rfl,_⟩)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary × Back =>
          r.2 = (fun w e => restore e (some (it.count,w))) ∧ r.1.link_order_sections = sum.link_order_sections) ?_ ?_
       rotate_left
       rintro ⟨_,_⟩ ⟨rfl,_⟩)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Summary => r.link_order_sections = sum.link_order_sections) ?_ fun _ _ => ?_)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Bool × alloc.vec.Vec Std.U32 =>
          r.2.val.length ≤ sum.link_order_sections.val.length + 1) ?_ fun _ _ => ?_)
    | (with_reducible_and_instances refine Every.next (Q := fun r : Bool × Back =>
          r.2 = fun w e => restore e (some (it.count,w))) ?_ ?_
       rotate_left
       rintro ⟨_,_⟩ rfl)
    | with_reducible_and_instances refine Every.next (index_mut_keeps (s := hints)) fun _ _ => ?_
    | (with_reducible_and_instances refine Every.next (Q := fun r : Slice Std.U32 => r.val.length = hints.val.length) ?_ fun _ _ => ?_)
    | with_reducible_and_instances refine Every.step fun _ _ => ?_
    | with_reducible_and_instances refine Every.either (fun _ => ?_) (fun _ => ?_)
    | dsimp only [Aeneas.Std.uncurry]
    | split
  all_goals first
    | exact ⟨rfl,rfl,rfl⟩
    | exact ⟨rfl,rfl,‹Summary.link_order_sections _ = _›⟩
    | exact ⟨rfl,rfl⟩
    | exact ⟨rfl,‹Summary.link_order_sections _ = _›⟩
    | (rw [push_is ‹_›,‹Summary.link_order_sections _ = _›]
       simp)
    | (rw [‹Summary.link_order_sections _ = _›]
       exact Nat.le_succ _)
    | exact fun _ up => by rw [(slot_ok up).2]; simp
    | exact ⟨size',at_,lt,count,on _,by first | rfl | assumption | exact (‹∀ w, ((_ : Std.U32 × (Std.U32 → Slice Std.U32)).2 w).val.length = _›) _,
        rfl,by first | assumption | exact Nat.le_succ _ | exact unchanged ‹_›⟩
    | exact ⟨fun _ _ => unordered ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›,on _ _ size',by first | rfl | assumption,nofun⟩

/-- What holds for the value of a call holds for its result. -/
theorem kept_by {α : Type} {m : Result α} {P : α → Prop} {r} (h : Yields m P) (run : m = ok r) : P r := by
  obtain ⟨x,again,is⟩ := h
  exact same (again.symm.trans run) ▸ is

omit [Calls σ] in
/-- The loop over a run of sections keeps the lengths of the tables, and lists at most one link order for each section. -/
theorem range_tells {q : Inputs (σ := σ)} {first classes hints} :
    Every (classify_range (σ := σ) q first classes hints) fun r =>
      (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.1.val.length = classes.val.length ∧ r.2.2.val.length = hints.val.length ∧
        ∀ s, r.1 = .Ok s → s.link_order_sections.val.length ≤ classes.val.length := by
  unfold classify_range
  refine .step fun sum fresh => .step fun p opened => ?_
  cases same opened
  refine .step fun p counted => ?_
  cases same counted
  have none_ : sum.link_order_sections.val.length = 0 := by
    unfold Summary.Insts.CoreDefaultDefault.default at fresh
    peel fresh with _a _b
    peel fresh with _c _d
    peel fresh with v new
    cases same new
    rw [← same fresh]; rfl
  refine .next (Q := fun r => (∀ e, r.1 = .Err e → Unordered q.names.sections) ∧ r.2.2.iter.slice.val.length = classes.val.length ∧
    r.2.1.val.length = hints.val.length ∧ ∀ s, r.1 = .Ok s → s.link_order_sections.val.length ≤ classes.val.length) ?_ ?_
  · intro r run
    unfold classify_range_loop at run
    have post := loop_ok (fun p => p.1.iter.slice.val.length = classes.val.length ∧ Keeps classes.val.length p.2.1 ∧ p.2.2.2.1.val.length = hints.val.length ∧
        p.2.2.2.2.link_order_sections.val.length ≤ p.1.iter.i ∧ p.1.iter.i ≤ classes.val.length)
      (fun p => classes.val.length - p.1.iter.i) (fun z => (∀ e, z.1 = .Err e → Unordered q.names.sections) ∧ z.2.2.iter.slice.val.length = classes.val.length ∧
        z.2.1.val.length = hints.val.length ∧ ∀ s, z.1 = .Ok s → s.link_order_sections.val.length ≤ classes.val.length)
      ?_ ?_ _ _ ⟨rfl,fun _ is => is,rfl,by dsimp only; omega,Nat.zero_le _⟩ run
    · exact post
    · rintro ⟨it,back,o,hs,sum⟩ y ⟨size,keeps,wide,links,upto⟩ step
      obtain ⟨a,b,c,_,d,e,_,f⟩ := range_step_tells size keeps _ step
      dsimp only at b c e f wide links ⊢
      refine ⟨⟨a,d,by omega,by omega,by omega⟩,by omega⟩
    · rintro ⟨it,back,o,hs,sum⟩ z ⟨size,keeps,wide,links,upto⟩ step
      obtain ⟨a,b,c,d⟩ := range_step_tells size keeps _ step
      dsimp only at c d wide links upto
      exact ⟨a,b,c.trans wide,fun s is => by rw [d s is]; omega⟩
  · rintro ⟨r,hs,e⟩ ⟨bad,size,wide,links⟩
    exact .value ⟨bad,size,wide,links⟩

#print axioms range_step_tells
end bald_input_parse
