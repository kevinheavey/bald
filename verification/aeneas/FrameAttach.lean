import FrameRoom

/-! What the layout does with the collected unwind records when it makes room for them. `attach_eh_frame` can change the number of rows and
the kind of the search table, and nothing else about the records. `.eh_frame` gets the size of the records, and `.eh_frame_hdr` that of the table. -/
open Aeneas Aeneas.Std Result
open bald_layout_unwind bald_eh_frame_policy bald_layout_merge_types bald_layout_script_types
namespace FrameAttach
variable {σ : Type} [Foreign σ] [Calls σ]

private theorem bound {α β : Type} {m : Result α} {k : α → Result β} {r : β} (run : (m >>= k) = ok r) : ∃ x, m = ok x ∧ k x = ok r := by
  revert run; cases m <;> simp

private theorem same {α : Type} {a b : α} (h : ok a = ok b) : a = b := by simpa using h

/-- What holds if a run succeeds. -/
def Ends {α : Type} (P : α → Prop) (r : Result α) : Prop := ∀ x, r = ok x → P x

theorem ends_bind {α β : Type} {P : β → Prop} {m : Result α} {f : α → Result β} (h : ∀ y, m = ok y → Ends P (f y)) : Ends P (m >>= f) := by
  intro x run
  obtain ⟨y,e,rest⟩ := bound run
  exact h y e x rest
theorem ends_ok {α : Type} {P : α → Prop} {x : α} (h : P x) : Ends P (ok x) := fun y e => by simp only [ok.injEq] at e; exact e ▸ h
theorem ends_pair {α β γ : Type} {P : γ → Prop} {m : Result (α × β)} {f : α × β → Result γ} (h : ∀ a b, m = ok (a,b) → Ends P (f (a,b))) :
    Ends P (m >>= f) := ends_bind fun y e => h y.1 y.2 e
theorem ends_if {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : Result α} (yes : c → Ends P a) (no : ¬c → Ends P b) :
    Ends P (if c then a else b) := by split; exact yes ‹_›; exact no ‹_›
theorem ends_eq {α : Type} {P : α → Prop} {r : Result α} (h : Ends P r) {x} (run : r = ok x) : P x := h x run

/-- A walk through all branches of a run. -/
macro "walk" : tactic => `(tactic| repeat' first | (refine ends_pair fun _ _ _ => ?_) | (refine ends_bind fun _ _ => ?_) | (refine ends_if (fun _ => ?_) fun _ => ?_) | refine ends_ok ?_)

/-- **Making room keeps the records**: their fragments, their size and their place are those of the collector. -/
theorem keeps {out out' : OutSecs } {eh eh' : EhFrames } {hdr lld : Bool} {names} {count : Option Std.Usize} {secs}
    (run : attach_eh_frame out eh hdr lld names count = ok (secs,out',eh')) : settle eh count = ok eh' := by
  refine ends_eq (P := fun r : _ × OutSecs  × EhFrames  => settle eh count = ok r.2.2) ?_ run
  unfold attach_eh_frame
  refine ends_bind fun e settled => ends_bind fun two is => ?_
  have same : two.1 = e := by
    refine ends_eq (P := fun r : EhFrames  × Bool => r.1 = e) ?_ is
    walk <;> rfl
  obtain ⟨e₂,empty⟩ := two
  cases same
  walk <;> exact settled

/-! ## The sections -/

/-- The section with this number. -/
def At (out : OutSecs) (i : OutputSectionId) (s : OutputSection) : Prop := out.secs.val[i.val]? = some s

/-- What `OutSecs::get_default_sec` does with a table that is in order, such as one whose index of names matches its sections, and has room for
`k` more sections: the section has the
name, and the other sections keep their names and sizes. A new type, size or alignment of a section leaves the table in order. -/
structure Adds (Sound : Nat → OutSecs → Prop) : Prop where
  finds : ∀ {k : Nat} {out : OutSecs} {n flags kind i out'}, Sound (k+1) out → out.get_default_sec n flags kind = ok (i,out') →
    Sound k out' ∧ (∃ s, At out' i s ∧ s.name = n) ∧ ∀ k s, At out k s → ∃ s', At out' k s' ∧ s'.name = s.name ∧ s'.size = s.size
  stores : ∀ {k : Nat} {out : OutSecs} {i s w} {v : alloc.vec.Vec OutputSection}, Sound k out → At out i s → v.val = out.secs.val.set i.val w →
    w.name = s.name → w.flags = s.flags → w.script_command = s.script_command → Sound k { out with secs := v }

private theorem written {v : alloc.vec.Vec OutputSection} {i : OutputSectionId} {j : Std.Usize} (at_ : i.index = ok j) {o back}
    (run : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) v j = ok (o,back)) :
    v.val[i.val]? = some o ∧ ∀ w, (back w).val = v.val.set i.val w := by
  have is : j.val = i.val := by
    simp only [OutputSectionId.index,ok.injEq] at at_
    rw [← at_]; simp
  rw [← is]
  simp only [alloc.vec.Vec.index_mut,core.slice.index.Usize.index_mut] at run
  by_cases inside : j.val < v.val.length
  · obtain ⟨⟨y,put⟩,write,now,rfl⟩ := Straight.result (Slice.index_mut_usize_spec v.slice j inside)
    rw [write] at run
    replace run := (bind_tc_ok _ _).symm.trans run
    have run : (y,fun o' => (⟨v.slice.set j o'⟩ : alloc.vec.Vec OutputSection)) = (o,back) := same run
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
    refine ⟨?_,fun z => ?_⟩
    · rw [List.getElem?_eq_getElem inside]
      exact congrArg some now.symm
    · show (v.slice.set j z).val = _
      rw [Slice.set_val_eq]
      rfl
  · have out : Slice.index_mut_usize v.slice j = fail .arrayOutOfBounds := by
      unfold Slice.index_mut_usize Slice.index_usize
      rw [Slice.getElem?_Usize_eq,List.getElem?_eq_none (by simp at inside ⊢; exact inside)]
      simp
    rw [out] at run
    obtain ⟨_,no,_⟩ := bound run
    simp at no

private theorem aligned {o r : OutputSection} {n : Std.U64} (run : o.set_generated_alignment n = ok r) :
    r.name = o.name ∧ r.size = o.size ∧ r.flags = o.flags ∧ r.script_command = o.script_command := by
  refine ends_eq (P := fun r : OutputSection => r.name = o.name ∧ r.size = o.size ∧ r.flags = o.flags ∧ r.script_command = o.script_command) ?_ run
  unfold OutputSection.set_generated_alignment
  walk; exact ⟨rfl,rfl,rfl,rfl⟩

/-- What `attach_eh_frame` returns. -/
structure Room (r : (Option OutputSectionId × Option OutputSectionId) × OutSecs × EhFrames) : Prop where
  frames : ∀ i, r.1.1 = some i → ∃ s, At r.2.1 i s ∧ s.size = r.2.2.size
  table : ∀ i, r.1.2 = some i → ∃ s, At r.2.1 i s ∧ table_size r.2.2 = ok s.size
  /-- Without a section, there are no records. -/
  without : r.1.1 = none → r.1.2 = none ∧ r.2.2.size = 0#u64

private theorem put {out : OutSecs} {i : OutputSectionId} {o w : OutputSection} {v : alloc.vec.Vec OutputSection} (at_ : out.secs.val[i.val]? = some o)
    (wrote : v.val = out.secs.val.set i.val w) : At { out with secs := v } i w := by
  show v.val[i.val]? = some w
  rw [wrote,List.getElem?_set_self (List.getElem?_eq_some_iff.1 at_).1]

abbrev main : Slice Std.U8 := (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]).to_slice
abbrev search : Slice Std.U8 :=
  (Array.make 13#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,95#u8,104#u8,100#u8,114#u8]).to_slice

private theorem differ : main ≠ search := by
  intro same
  have := congrArg (fun s : Slice Std.U8 => s.val.length) same
  simp [main,search,Array.to_slice,Array.make] at this

/-- The search table's section, after `.eh_frame` has its size. -/
private theorem beside {Sound : Nat → OutSecs → Prop} (adds : Adds (σ := σ) Sound) {out : OutSecs} {eh : EhFrames} {i : OutputSectionId} {s : OutputSection}
    (sound : Sound 1 out) (here : At out i s)
    (named : s.name = main) (size : s.size = eh.size) (flags : Std.U64) :
    Ends Room (do
      let s1 ← lift search
      let (table, outsecs2) ← out.get_default_sec s1 flags bald_elf_types.SHT_PROGBITS
      let i4 ← OutputSectionId.index table
      let (osec3, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice OutputSection) outsecs2.secs i4
      let i5 ← table_size eh
      let osec4 ← OutputSection.set_generated_alignment { osec3 with size := i5 } 4#u64
      let v1 := index_mut_back1 osec4
      ok ((some i, some table), { outsecs2 with secs := v1 }, eh)) := by
  refine ends_bind fun n is => ?_
  simp only [lift,ok.injEq] at is
  subst is
  refine ends_pair fun table out₂ got => ends_bind fun j index => ends_pair fun o back borrow => ends_bind fun rows sized =>
    ends_bind fun w filled => ends_ok ?_
  obtain ⟨-,⟨t,there,called⟩,others⟩ := adds.finds sound got
  obtain ⟨s',kept,name',size'⟩ := others i s here
  obtain ⟨old,wrote⟩ := written index borrow
  have ot : o = t := Option.some.inj (old.symm.trans there)
  obtain ⟨_,filled',_⟩ := aligned filled
  have apart : table.val ≠ i.val := by
    intro same
    have : s' = t := Option.some.inj (kept.symm.trans (by rw [← same]; exact there))
    exact differ (named.symm.trans (name'.symm.trans (this ▸ called)))
  refine ⟨fun k is => ?_,fun k is => ?_,fun no => by simp at no⟩
  · obtain rfl := Option.some.inj is
    refine ⟨s',?_,size'.trans size⟩
    show (back w).val[_]? = _
    rw [wrote,List.getElem?_set_ne apart]; exact kept
  · obtain rfl := Option.some.inj is
    exact ⟨w,put old (wrote w),by rw [filled']; exact sized⟩

/-- **The sections get the sizes of what is written in them.** -/
theorem room {Sound : Nat → OutSecs → Prop} (adds : Adds (σ := σ) Sound) {out : OutSecs} {eh : EhFrames} {hdr lld : Bool} {names} {count : Option Std.Usize} {r}
    (sound : Sound 2 out) (run : attach_eh_frame out eh hdr lld names count = ok r) : Room r := by
  refine ends_eq (P := Room) ?_ run
  unfold attach_eh_frame
  refine ends_bind fun e settled => ends_pair fun eh empty is => ?_
  have alone : ∀ {out : OutSecs} {i s}, At out i s → s.size = eh.size → Room ((some i,none),out,eh) := fun here size =>
    ⟨fun k is => by obtain rfl := Option.some.inj is; exact ⟨_,here,size⟩,fun k is => by simp at is,fun no => by simp at no⟩
  refine ends_if (fun zero => ends_if (fun _ => ?_) fun _ => ends_ok ⟨fun k is => by simp at is,fun k is => by simp at is,fun _ => ⟨rfl,zero⟩⟩)
    fun _ => ?_
  all_goals
    refine ends_bind fun kind _ => ends_bind fun n named => ends_bind fun flags _ => ends_pair fun i out₁ got => ends_bind fun j index =>
      ends_pair fun o back borrow => ends_bind fun _ _ => ends_bind fun _ _ => ends_bind fun _ _ => ends_bind fun _ _ => ends_bind fun w filled =>
      ends_pair fun w₂ hdr₁ passed => ?_
    simp only [lift,ok.injEq] at named
    subst named
    obtain ⟨sound₁,⟨t,there,called⟩,-⟩ := adds.finds sound got
    obtain ⟨old,wrote⟩ := written index borrow
    have ot : o = t := Option.some.inj (old.symm.trans there)
    obtain ⟨name',size',flags',script'⟩ := aligned filled
    have same : w₂ = w := by
      refine ends_eq (P := fun r : OutputSection × Bool => r.1 = w) ?_ passed
      walk <;> rfl
    subst same
    have here := put old (wrote w₂)
    have still := adds.stores sound₁ old (wrote w₂) name' flags' script'
    have named : w₂.name = main := name'.trans (ot ▸ called)
    repeat' first
      | exact beside adds still here named size' flags
      | exact ends_ok (alone here size')
      | (refine ends_if (fun _ => ?_) fun _ => ?_)
      | (refine ends_bind fun _ _ => ?_)

#print axioms keeps
#print axioms room
end FrameAttach
