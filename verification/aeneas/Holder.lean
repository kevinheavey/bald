import ElfReplaceHeaders
import PartialLoop
import Straight
import YieldLoop

/-! Which section a row of `.symtab` names, after a relink has moved what it describes. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_replace_headers
open PartialLoop (Gives)
open YieldLoop (along numbered)
namespace Holder
-- Subtraction is a different function with and without overflow checks.
set_option linter.unusedSimpArgs false

abbrev Sect := bald_elf_replace_elf.Section
abbrev Room := bald_elf_replace_spans.cursor.Area

/-- `size` bytes from `start` include `address`. -/
def Within (start size address : Std.U64) : Prop := start.val ≤ address.val ∧ address.val < start.val + size.val

/-- The loader maps it. `.tbss` has addresses, but takes up none. -/
def Mapped (s : Sect) : Prop := s.flags &&& 2#u64 ≠ 0#u64 ∧ (s.kind = 8#u32 → s.flags &&& 1024#u64 = 0#u64)

/-- An array of initializers. -/
def Starts (s : Sect) : Prop := s.kind = 14#u32 ∨ s.kind = 15#u32

/-- Section `i` is the right one for `address`. -/
inductive Names (sections : List Sect) (first : List (Std.U64 × Std.U64 × Std.U32)) (arrays : List Room) (address : Std.U64) :
    Std.U32 → Prop
  /-- It is what the patch says is there. -/
  | patched {start size i} (is : (start,size,i) ∈ first) (has : Within start size address) : Names sections first arrays address i
  /-- It is an array which has the room at `address`. -/
  | array {room i s} (is : room ∈ arrays) (has : Within room.vaddr room.capacity address) (at_ : sections[i.val]? = some s)
      (starts : Starts s ∧ s.addr = room.vaddr) : Names sections first arrays address i
  /-- It has `address` in the image. -/
  | image {i s} (at_ : sections[i.val]? = some s) (mapped : Mapped s) (has : Within s.addr s.size address) :
      Names sections first arrays address i
  /-- No section has `address`, and it is one that ends there. -/
  | ends {i s} (none_ : ∀ s ∈ sections, Mapped s → ¬Within s.addr s.size address) (at_ : sections[i.val]? = some s)
      (mapped : Mapped s) (is : s.size.val ≠ 0 ∧ address.val = s.addr.val + s.size.val) : Names sections first arrays address i
  /-- No section has `address` or ends there. The symbol is absolute. -/
  | absolute (none_ : ∀ s ∈ sections, Mapped s → ¬Within s.addr s.size address)
      (ends : ∀ s ∈ sections, Mapped s → ¬(s.size.val ≠ 0 ∧ address.val = s.addr.val + s.size.val)) :
      Names sections first arrays address 65521#u32

section
variable (sections : Slice Sect) (first : List (Std.U64 × Std.U64 × Std.U32)) (arrays : List Room) (address : Std.U64)

private theorem within (start size : Std.U64) :
    Gives (holder.closure.Insts.CoreOpsFunctionFnPairU64U64Bool.call address (start,size)) fun b =>
      b = true ↔ Within start size address := by
  unfold holder.closure.Insts.CoreOpsFunctionFnPairU64U64Bool.call Within
  change Gives (if start ≤ address then _ else _) _
  split
  · rename_i le
    have le : start.val ≤ address.val := by simpa [UScalar.le_equiv] using le
    obtain ⟨z,run,wrap,is⟩ := Straight.minus64 address start le
    simp only [run,wrap,lift,bind_ok]
    refine Gives.ret ?_
    simp only [decide_eq_true_eq,UScalar.lt_equiv,is]
    omega
  · rename_i gt
    refine Gives.ret ?_
    simp [UScalar.le_equiv] at gt
    simp; omega

private theorem index {i : Std.Usize} {s : Sect} (few : sections.val.length ≤ 2^32) (at_ : sections.val[i.val]? = some s) :
    (UScalar.cast .U32 i).val = i.val := by
  obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp at_
  rw [UScalar.cast_val_eq]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le lt few)

/-- The search for the array at `room`. -/
private theorem array_found (few : sections.val.length ≤ 2^32) (room : Room) :
    Gives (holder_loop0_loop0_loop1 ⟨⟨sections,0⟩,0#usize⟩ room) fun o =>
      ∀ i, o = some i → ∃ s, sections.val[i.val]? = some s ∧ Starts s ∧ s.addr = room.vaddr := by
  obtain ⟨xs,yields,_,places⟩ := numbered sections
  unfold holder_loop0_loop0_loop1
  refine along yields (A := Unit) (fun i _ => i) (fun _ _ => True) ?_ ?_ (a := ()) trivial
  · rintro i j ⟨n,s⟩ _ _ next here _
    unfold holder_loop0_loop0_loop1.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Section) i = ok (some (n,s),j) := next
    simp only [next,bind_ok,uncurry,bald_elf_replace_spans.cursor.Area.impl.vaddr]
    split
    · rename_i same
      refine Gives.step fun b kind => ?_
      have kind : b = true → Starts s := by
        intro yes; subst yes
        unfold Starts
        split at kind
        · rename_i is; exact .inl is
        · rename_i is; exact .inr is
        · simp at kind
      split
      · rename_i yes
        refine Gives.step fun k cast => Gives.ret fun i is => ?_
        obtain rfl : UScalar.cast .U32 n = k := by simpa [lift] using cast
        obtain rfl : UScalar.cast .U32 n = i := by simpa using is
        exact ⟨s,by rw [index sections few (places _ here)]; exact places _ here,kind yes,same⟩
      · exact Gives.ret ⟨(),rfl,trivial⟩
    · exact Gives.ret ⟨(),rfl,trivial⟩
  · intro i j _ next _
    unfold holder_loop0_loop0_loop1.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Section) i = ok (none,j) := next
    simp only [next,bind_ok,uncurry]
    exact Gives.ret (by simp)

private theorem alloc_flag : bald_elf_types.SHF_ALLOC = ok 2#u64 := by
  unfold bald_elf_types.SHF_ALLOC; exact Straight.shl 1#u64 1#i32 (by decide)

private theorem tls_flag : bald_elf_types.SHF_TLS = ok 1024#u64 := by
  unfold bald_elf_types.SHF_TLS; exact Straight.shl 1#u64 10#i32 (by decide)

def Ends (s : Sect) (address : Std.U64) : Prop := s.size.val ≠ 0 ∧ address.val = s.addr.val + s.size.val

/-- The search among the image's sections. -/
private theorem image_found (few : sections.val.length ≤ 2^32) :
    Gives (holder_loop0_loop0_loop0 ⟨⟨sections,0⟩,0#usize⟩ address 65521#u32) fun r =>
      Names sections.val first arrays address (r.2.getD r.1) := by
  obtain ⟨xs,yields,are,places⟩ := numbered sections
  unfold holder_loop0_loop0_loop0
  refine along yields (fun i (ended : Std.U32) => (i,ended)) (fun before ended =>
    (∀ p ∈ before, Mapped p.2 → ¬Within p.2.addr p.2.size address) ∧
    ((ended = 65521#u32 ∧ ∀ p ∈ before, Mapped p.2 → ¬Ends p.2 address) ∨
      ∃ s, sections.val[ended.val]? = some s ∧ Mapped s ∧ Ends s address)) ?_ ?_ ⟨by simp,.inl ⟨rfl,by simp⟩⟩
  · rintro i j ⟨n,s⟩ ended before next here ⟨none_,last⟩
    have at_ : sections.val[(UScalar.cast .U32 n).val]? = some s := by
      rw [index sections few (places _ here)]; exact places _ here
    unfold holder_loop0_loop0_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Section) i = ok (some (n,s),j) := next
    simp only [next,bind_ok,uncurry,alloc_flag,tls_flag,bald_elf_types.SHT_NOBITS,lift]
    -- The section is passed over: it is not mapped, or neither has the address nor ends there.
    have skip (no : Mapped s → ¬Within s.addr s.size address ∧ ¬Ends s address) : ∃ b, (j,ended) = (j,b) ∧
        (∀ p ∈ before ++ [(n,s)], Mapped p.2 → ¬Within p.2.addr p.2.size address) ∧
        ((b = 65521#u32 ∧ ∀ p ∈ before ++ [(n,s)], Mapped p.2 → ¬Ends p.2 address) ∨
          ∃ s, sections.val[b.val]? = some s ∧ Mapped s ∧ Ends s address) := by
      refine ⟨ended,rfl,?_,last.imp (fun ⟨e,all_⟩ => ⟨e,?_⟩) id⟩
      · simp only [List.forall_mem_append,List.forall_mem_singleton]
        exact ⟨none_,fun m => (no m).1⟩
      · simp only [List.forall_mem_append,List.forall_mem_singleton]
        exact ⟨all_,fun m => (no m).2⟩
    by_cases alloc : s.flags &&& 2#u64 = 0#u64
    · rw [ite_eq_left alloc]
      exact Gives.ret (skip fun m => (m.1 alloc).elim)
    by_cases zero : s.kind = 8#u32 ∧ s.flags &&& 1024#u64 ≠ 0#u64
    · rw [ite_eq_right alloc,ite_eq_left zero.1,ite_eq_left (by simpa using zero.2)]
      exact Gives.ret (skip fun m => (zero.2 (m.2 zero.1)).elim)
    have mapped : Mapped s := ⟨alloc,fun k => Classical.byContradiction fun h => zero ⟨k,h⟩⟩
    have tls : s.kind = 8#u32 → ¬((s.flags &&& 1024#u64 != 0#u64) = true) := fun k => by simp [mapped.2 k]
    rw [ite_eq_right alloc]
    split
    all_goals
      try rw [ite_eq_right (tls ‹_›)]
      refine Gives.step fun b has => ?_
      have has := within address _ _ b has
      split
      · rename_i yes
        exact Gives.ret (.image at_ mapped (has.mp yes))
      · rename_i no
        have no : ¬Within s.addr s.size address := fun h => no (has.mpr h)
        split
        · rename_i below
          have below : s.addr.val < address.val := by simpa [UScalar.lt_equiv] using below
          obtain ⟨z,run,wrap,is⟩ := Straight.minus64 address s.addr (by omega)
          simp only [run,wrap,bind_ok]
          split
          · rename_i size
            have : Ends s address := by
              have := congrArg UScalar.val size
              unfold Ends; omega
            refine Gives.ret ⟨_,rfl,?_,.inr ⟨s,at_,mapped,this⟩⟩
            simp only [List.forall_mem_append,List.forall_mem_singleton]
            exact ⟨none_,fun _ => no⟩
          · rename_i size
            refine Gives.ret (skip fun _ => ⟨no,fun e => size (UScalar.eq_of_val_eq ?_)⟩)
            unfold Ends at e; omega
        · rename_i above
          have above : ¬s.addr.val < address.val := by simpa [UScalar.lt_equiv] using above
          exact Gives.ret (skip fun _ => ⟨no,fun e => by unfold Ends at e; omega⟩)
  · rintro i j ended next ⟨none_,last⟩
    unfold holder_loop0_loop0_loop0.body
    have next : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter bald_elf_replace_elf.Section) i = ok (none,j) := next
    simp only [next,bind_ok,uncurry]
    refine Gives.ret ?_
    have none_ : ∀ s ∈ sections.val, Mapped s → ¬Within s.addr s.size address := by
      intro s m; rw [← are] at m
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      exact none_ p hp
    rcases last with ⟨rfl,ends⟩ | ⟨s,at_,mapped,is⟩
    · refine .absolute none_ fun s m => ?_
      rw [← are] at m
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
      exact ends p hp
    · exact .ends none_ at_ mapped is

private theorem listed (r : List Room) (few : sections.val.length ≤ 2^32) (are : ∀ x ∈ r, x ∈ arrays) :
    Gives (holder_loop0_loop0 (⟨r⟩ : core.array.iter.IntoIter Room 2#usize) sections address) fun x =>
      Names sections.val first arrays address x.1 := by
  unfold holder_loop0_loop0
  refine along (core.iter.traits.iterator.Iterator.Yields.ofArray 2#usize r) (A := Unit) (fun i _ => i) (fun _ _ => True) ?_ ?_
    (a := ()) trivial
  · rintro i j room _ _ next here _
    have next : core.array.iter.IntoIter.next i = ok (some room,j) := next
    unfold holder_loop0_loop0.body
    simp only [next,bind_ok,uncurry,bald_elf_replace_spans.cursor.Area.impl.vaddr,
      bald_elf_replace_spans.cursor.Area.impl.capacity]
    refine Gives.step fun b has => ?_
    have has := within address _ _ b has
    split
    · rename_i yes
      refine Gives.step fun it start => Gives.step fun it' start' => ?_
      obtain rfl : (⟨sections,0⟩ : core.slice.iter.Iter Sect) = it := by simpa [core.slice.Slice.iter] using start
      obtain rfl : (⟨⟨sections,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Sect)) = it' := by
        simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default] using start'
      refine Gives.step fun o found => ?_
      have found := array_found sections few room o found
      cases o with
      | none => exact Gives.ret ⟨(),rfl,trivial⟩
      | some k =>
        obtain ⟨s,at_,starts⟩ := found k rfl
        exact Gives.ret (.array (are _ here) (has.mp yes) at_ starts)
    · exact Gives.ret ⟨(),rfl,trivial⟩
  · rintro i j _ next _
    have next : core.array.iter.IntoIter.next i = ok (none,j) := next
    unfold holder_loop0_loop0.body
    simp only [next,bind_ok,uncurry,lift]
    have absolute : core.convert.num.FromU32U16.from bald_elf_types.SHN_ABS = 65521#u32 := by
      apply UScalar.eq_of_val_eq; rw [bald_elf_types.SHN_ABS]; rfl
    refine Gives.step fun it start => Gives.step fun it' start' => ?_
    obtain rfl : (⟨sections,0⟩ : core.slice.iter.Iter Sect) = it := by simpa [core.slice.Slice.iter] using start
    obtain rfl : (⟨⟨sections,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Sect)) = it' := by
        simpa [core.iter.traits.iterator.Iterator.enumerate.trait_default,
          core.iter.traits.iterator.Iterator.enumerate.default] using start'
    rw [absolute]
    refine Gives.step fun ⟨ended,o⟩ found => ?_
    have found := image_found sections first arrays address few _ found
    cases o with
    | none => exact Gives.ret found
    | some k => exact Gives.ret found
end

/-- **A row of `.symtab` names the right section for its address**: the one of the patch's own ranges, or the array of
initializers, whose room it is in, or the section of the image that has it. If none does, it names one that ends there, and
if there is none, the symbol is absolute. -/
theorem holder_exact (sections : Slice Sect) (first : Array (Std.U64 × Std.U64 × Std.U32) 4#usize) (arrays : Array Room 2#usize)
    (address : Std.U64) (few : sections.val.length ≤ 2^32) :
    Gives (holder sections first arrays address) (Names sections.val first.val arrays.val address) := by
  unfold holder
  refine Gives.step fun it start => ?_
  obtain rfl : (⟨first.val⟩ : core.array.iter.IntoIter _ 4#usize) = it := by
    simpa [core.array.iter.IntoIter.into_iter] using start
  unfold holder_loop0
  refine along (core.iter.traits.iterator.Iterator.Yields.ofArray 4#usize first.val) (A := Unit) (fun i _ => i)
    (fun _ _ => True) ?_ ?_ (a := ()) trivial
  · rintro i j ⟨start,size,k⟩ _ _ next here _
    have next : core.array.iter.IntoIter.next i = ok (some (start,size,k),j) := next
    unfold holder_loop0.body
    simp only [next,bind_ok,uncurry]
    refine Gives.step fun b has => ?_
    have has := within address _ _ b has
    split
    · rename_i yes; exact Gives.ret (.patched here (has.mp yes))
    · exact Gives.ret ⟨(),rfl,trivial⟩
  · rintro i j _ next _
    have next : core.array.iter.IntoIter.next i = ok (none,j) := next
    unfold holder_loop0.body
    simp only [next,bind_ok,uncurry]
    refine Gives.step fun it start => ?_
    obtain rfl : (⟨arrays.val⟩ : core.array.iter.IntoIter _ 2#usize) = it := by
      simpa [core.array.iter.IntoIter.into_iter] using start
    refine Gives.step fun ⟨k,way⟩ found => ?_
    have found := listed sections first.val arrays.val address arrays.val few (fun _ h => h) (k,way) found
    change Gives (match way with
      | 0#uscalar => ok (done k)
      | 1#uscalar => ok (done k)
      | _ => ok (done k)) _
    split <;> exact Gives.ret found

#print axioms holder_exact
end Holder
