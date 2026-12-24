import ParseNames

/-! One section group: its members, its flag and the hash of its signature. -/
open Aeneas Aeneas.Std Result ParseRun LinkBytes
namespace bald_input_parse
open Stub (field unsigned)
open bald_elf_abi (Shdr Sym)
open bald_input_facts.member (GsymMeta)
open bald_input_parse_groups
variable {σ : Type} [Foreign σ] [Calls σ]

theorem less {i a b : Std.U32} (h : lift (core.num.U32.wrapping_sub a i) = ok b) (one : i.val = 1) :
    b.val = (a.val + 4294967295) % 4294967296 := by
  rw [← same h]
  simp only [core.num.U32.wrapping_sub,UScalar.wrapping_sub_val_eq,one,UScalar.size_def]
  rfl

theorem missing_ok {l : Slice Std.U32} {n : Std.Usize} (some_ : 1 ≤ n.val) (few : n.val < 4294967296) (h : missing_member l n = ok false) :
    ∀ x ∈ l.val, 1 ≤ x.val ∧ x.val < n.val := by
  unfold missing_member at h
  peel h with it into
  cases same into
  refine loop_ok (Inv := fun (it : core.slice.iter.Iter Std.U32) => it.slice = l ∧ it.i ≤ l.val.length ∧
      ∀ j < it.i, ∀ x, l.val[j]? = some x → 1 ≤ x.val ∧ x.val < n.val)
    (left := fun it => l.val.length - it.i)
    (Post := fun b => b = false → ∀ x ∈ l.val, 1 ≤ x.val ∧ x.val < n.val)
    ?_ ?_ _ _ ⟨rfl,Nat.zero_le _,fun j lt => absurd lt (Nat.not_lt_zero j)⟩ h rfl
  · rintro it y ⟨whole,le,inv⟩ step
    simp only [missing_member_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,_⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · simp at step
    rw [whole] at here
    peel step with a sub
    peel step with b wide
    peel step with c last
    split at step
    · simp at step
    · rename_i small
      cases same step
      have lt := (List.getElem?_eq_some_iff.mp here).1
      refine ⟨⟨whole,lt,fun j small_ y get => ?_⟩,by dsimp only at *; omega⟩
      rcases Nat.lt_or_ge j it.i with old | new
      · exact inv j old y get
      · obtain rfl : j = it.i := by dsimp only at *; omega
        cases here.symm.trans get
        have sub_ := less sub rfl
        have wide_ : b.val = a.val := by cases same wide; exact widened a
        have total : c.val = n.val - 1 := by diff last using some_
        have small : ¬c.val ≤ b.val := small
        have bound : x.val < 4294967296 := x.hBounds
        have few_ := few
        rw [wide_,sub_] at small
        constructor <;> omega
  · rintro it z ⟨whole,le,inv⟩ step
    simp only [missing_member_loop.body] at step
    peel step with r next
    obtain ⟨o,it'⟩ := r
    obtain ⟨rfl,done⟩ | ⟨x,rfl,here,rfl⟩ := take_ok next
    · cases same step
      rintro _ x mem
      obtain ⟨j,lt,rfl⟩ := List.mem_iff_getElem.mp mem
      rw [whole] at done
      exact inv j (by omega) _ (List.getElem?_eq_getElem lt)
    · peel step with a sub
      peel step with b wide
      peel step with c last
      split at step
      · cases same step
        simp
      · simp at step


/-- The words of a group section. -/
def Words (d : Slice Std.U8) (x : Shdr) (w : Slice Std.U32) : Prop :=
  w.val.length = x.sh_size.val / 4 ∧ Table 4 (fun l (x : Std.U32) => x.val = unsigned l) d.val x.sh_offset.val w.val

/-- The words come from the file, or from the copies of it that `copies` made. -/
theorem words_ok (layouts : Layouts σ) {o : Object (σ := σ)} {x : Shdr} {p : Place} {kept w}
    (fits : x.sh_size.val ≤ o.headers.data.val.length)
    (room_ : ∀ start, p.copy = some start → start.val + x.sh_size.val / 4 ≤ kept.val.length)
    (copied : ∀ start, p.copy = some start → ∀ stop w, stop.val = start.val + x.sh_size.val / 4 →
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice Std.U32) kept { start, «end» := stop } = ok w →
        Words o.headers.data x w)
    (h : group_words o x p kept = ok (.Ok w)) : Words o.headers.data x w := by
  unfold group_words at h
  peel h with q quot
  peel h with n cast
  obtain ⟨z,eq,times⟩ := UScalar.div_spec x.sh_size (y := 4#u64) (by decide)
  rw [eq] at quot
  cases same quot
  have times : q.val = x.sh_size.val / 4 := times
  have room := o.headers.data.property
  have count : n.val = x.sh_size.val / 4 := by
    cases same cast
    rw [narrowed (by omega),times]
  cases c : p.copy with
  | none =>
    rw [c] at h
    peel h with r rows
    cases r with
    | Ok v =>
      cases same h
      obtain ⟨len,table⟩ := aligned_ok layouts.word rows (by decide)
      exact ⟨len.trans count,table⟩
    | Err e => reject h
  | some start =>
    rw [c] at h
    peel h with stop sum
    peel h with s cut
    cases same h
    have fits_ := room_ start c
    have total : stop.val = start.val + n.val := by sum sum under kept.len
    exact copied start c stop w (total.trans (by rw [count])) cut

#print axioms missing_ok
end bald_input_parse
