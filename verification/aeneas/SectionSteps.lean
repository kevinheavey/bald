import ApplyRun
import ApplyAbsent
import ApplyEdit

/-! The loop over a section's relocations, when each relocation has a part of the section for itself. Bald reads old instructions from the input, but changes the output, so it relies on
that part being untouched until its turn comes. Nothing writes there later either, so what one turn leaves is what the section has at the end. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section bald_output_apply_x86_64_section.bald_output_apply_x86_64
namespace Steps
variable {σ : Type} [Foreign σ] [ForeignCalls σ] {L : Type}

/-- Two sections have the same bytes in a part, which is an offset and a size. -/
def Same (part : Nat × Nat) (l m : List Std.U8) : Prop := ∀ q, part.1 ≤ q → q < part.1+part.2 → l[q]? = m[q]?
def Outside (part : Nat × Nat) (q : Nat) : Prop := q < part.1 ∨ part.1+part.2 ≤ q
def Apart (a b : Nat × Nat) : Prop := ∀ q, Outside a q ∨ Outside b q

/-- What one turn of the loop does: the number of its record without the ones that have no meaning (`R_X86_64_NONE`), whether it uses up the next one too, its part of the section, and what holds for the section afterwards. -/
structure Effect where
  record : Nat
  pair : Bool
  part : Nat × Nat
  holds : List Std.U8 → Prop

variable (M D I : Bool) (look : Lookups L) (S : Section (σ := σ)) (relas : bald_reloc_records.Relocations) (stop : Std.Usize) (old : List Std.U8)

/-- Record `i` changes only its part, if that part is as it was in `old`, and record `j` is next. What holds afterwards depends only on that part. -/
structure Step (i j : Std.Usize) (l l' : L) (e : Effect) : Prop where
  next : j.val = i.val+1+e.pair.toNat
  room : e.part.1+e.part.2 ≤ old.length
  local_ : ∀ {u v}, u.length = old.length → v.length = old.length → Same e.part u v → e.holds u → e.holds v
  run : ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → Same e.part s.val old →
    ∃ (r : bald_elf_abi.Rela) (u : Slice Std.U8), bald_reloc_records.Relocations.at relas i = ok r ∧ u.val.length = old.length ∧ (∀ q, Outside e.part q → u.val[q]? = s.val[q]?) ∧ e.holds u.val ∧
      (row.Section.direct S s r = ok (true, u) ∧ e.pair = false ∧ l' = l ∨ row.Section.direct S s r = ok (false, s) ∧ row.Section.row M D I look S l false s r = ok (.Ok e.pair, l', false, u))

/-- The steps from record `i` on, which is number `m` of those with a meaning. There are `count` of these. -/
inductive All (l' : L) (count : Nat) : Std.Usize → Nat → L → List Effect → Prop
  | done {i} (h : stop.val ≤ i.val) : All l' count i count l' []
  | skip {i j m l es r} (h : i.val < stop.val) (at_ : bald_reloc_records.Relocations.at relas i = ok r) (quiet : Apply.Quiet S r old.length) (next : j.val = i.val+1)
      (rest : All l' count j m l es) : All l' count i m l es
  | step {i j l l1 e es} (h : i.val < stop.val) (one : Step M D I look S relas old i j l l1 e) (rest : All l' count j (e.record+1+e.pair.toNat) l1 es) : All l' count i e.record l (e :: es)

variable {M D I look S relas stop old}

/-- A change of one part, as one piece. -/
theorem one_piece {s u : Slice Std.U8} {part : Nat × Nat} (size : u.val.length = s.val.length) (room : part.1+part.2 ≤ s.val.length) (rest : ∀ q, Outside part q → u.val[q]? = s.val[q]?) :
    Apply.Stores s [(part.1,(u.val.drop part.1).take part.2)] u := by
  have len : ((u.val.drop part.1).take part.2).length = part.2 := by simp; omega
  refine Apply.Stores.one (by rw [len]; exact room) (List.ext_getElem? fun q => ?_)
  rw [Apply.edited]
  split
  · next inside =>
    rw [len] at inside
    rw [List.getElem?_take_of_lt (by omega),List.getElem?_drop]
    congr 1; omega
  · next out =>
    rw [len] at out
    by_cases past : q < s.val.length
    · exact rest q (by unfold Outside; omega)
    · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

/-- **All turns have their effects at the end**, if no two of them share a byte. The other bytes stay. -/
theorem All.turns {l' l : L} {i : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count i m l es) (apart : es.Pairwise fun a b => Apart a.part b.part) :
    ∀ s : Slice Std.U8, Apply.Roomy s → s.val.length = old.length → (∀ e ∈ es, Same e.part s.val old) →
      ∃ (u : Slice Std.U8) (ps : Apply.Pieces), Apply.Turns M D I look S relas stop l' false u i l false s ps ∧ u.val.length = old.length ∧ (∀ e ∈ es, e.holds u.val) ∧
        ∀ q, (∀ e ∈ es, Outside e.part q) → u.val[q]? = s.val[q]? := by
  induction all with
  | done h => exact fun s _ size _ => ⟨s,[],.done h,size,by simp,fun _ _ => rfl⟩
  | @skip i j m l es r h at_ quiet next rest ih =>
    intro s big size fresh
    obtain ⟨u,ps,turns,rest⟩ := ih apart s big size fresh
    obtain ⟨a,b⟩ := Apply.row_quiet (M := M) (look := look) (l := l) (s := s) D I false (by rw [size]; exact quiet)
    exact ⟨u,_,.turn h ⟨r,at_,.none s,.inr ⟨false,a,b,by simpa using next⟩⟩ turns,rest⟩
  | @step i j l l1 e es h one rest ih =>
    intro s big size fresh
    obtain ⟨others,apart⟩ := List.pairwise_cons.mp apart
    obtain ⟨r,m,at_,size',away,holds,way⟩ := one.run s big size (fresh e (by simp))
    have big' : Apply.Roomy m := by unfold Apply.Roomy at big ⊢; omega
    obtain ⟨u,ps,turns,size'',effects,same⟩ := ih apart m big' size' fun x mem q low high => by
      rw [away q ((others x mem q).resolve_right (by unfold Outside; omega))]
      exact fresh x (by simp [mem]) q low high
    refine ⟨u,_,.turn h ⟨r,at_,one_piece (by omega) (by rw [size]; exact one.room) away,?_⟩ turns,size'',?_,?_⟩
    · have next := one.next
      rcases way with ⟨a,b,c⟩ | ⟨a,b⟩
      · exact .inl ⟨a,by rw [next,b]; rfl,c,rfl⟩
      · exact .inr ⟨e.pair,a,b,next⟩
    · refine List.forall_mem_cons.mpr ⟨one.local_ size' size'' (fun q low high => ?_) holds,effects⟩
      exact (same q fun x mem => (others x mem q).resolve_left (by unfold Outside; omega)).symm
    · intro q out
      rw [same q fun x mem => out x (by simp [mem]),away q (out e (by simp))]

/-- **The whole loop**, over a section that is still as `old` everywhere. -/
theorem All.run {l' l : L} {first : Std.Usize} {count m : Nat} {es : List Effect} (all : All M D I look S relas stop old l' count first m l es) (apart : es.Pairwise fun a b => Apart a.part b.part)
    (s : Slice Std.U8) (big : Apply.Roomy s) (copied : s.val = old) :
    ∃ u : Slice Std.U8, bald_output_apply_x86_64_section.run M D I look S l s relas first stop = ok (.Ok false, l', u) ∧ u.val.length = old.length ∧ (∀ e ∈ es, e.holds u.val) ∧
      ∀ q, (∀ e ∈ es, Outside e.part q) → u.val[q]? = old[q]? := by
  obtain ⟨u,_,turns,size,effects,rest⟩ := all.turns apart s big (by rw [copied]) fun _ _ q _ _ => by rw [copied]
  exact ⟨u,turns.run,size,effects,fun q out => by rw [rest q out,copied]⟩

#print axioms All.run
end Steps
