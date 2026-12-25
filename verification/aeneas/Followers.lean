import ResolveComdat
import LoopRounds
import Straight

/-! Sections that follow a lost one (SHF_LINK_ORDER). They go too, in any order and through other followers. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_resolve_comdat
open bald_elf_abi (Shdr)
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Section `n` was lost at first, or it follows one that goes. -/
inductive Goes (sections : List Shdr) (mask : List Bool) : Nat → Prop
  | lost {n} : mask[n]? = some true → Goes sections mask n
  | follows {n h} : sections[n]? = some h → h.sh_flags.val &&& 128 ≠ 0 → h.sh_link.val ≠ 0 → Goes sections mask h.sh_link.val → Goes sections mask n

/-- The bytes of the sections that are still kept. -/
def room : List Bool → List Shdr → Nat
  | m :: ms, h :: hs => (if m then 0 else h.sh_size.val) + room ms hs
  | _, _ => 0

private theorem room_set : ∀ (ms : List Bool) (hs : List Shdr) (i : Nat) (h : Shdr), ms[i]? = some false → hs[i]? = some h →
    room (ms.set i true) hs + h.sh_size.val = room ms hs
  | [], _, _, _, m, _ => by simp at m
  | _ :: _, [], _, _, _, s => by simp at s
  | m :: ms, x :: hs, 0, h, a, b => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at a b
    subst a b
    simp [room]; omega
  | m :: ms, x :: hs, i+1, h, a, b => by
    have := room_set ms hs i h (by simpa using a) (by simpa using b)
    simp only [List.set_cons_succ,room]; omega

private theorem count_set : ∀ (ms : List Bool) (i : Nat), ms[i]? = some false → (ms.set i true).count false + 1 = ms.count false
  | [], _, m => by simp at m
  | m :: ms, 0, a => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at a
    subst a; simp
  | m :: ms, i+1, a => by
    have := count_set ms i (by simpa using a)
    simp only [List.set_cons_succ,List.count_cons]; omega

/-- Section `n` is kept although the one that it follows is lost. -/
def Stays (sections : List Shdr) (mask : List Bool) (n : Nat) : Prop :=
  ∃ h, sections[n]? = some h ∧ h.sh_flags.val &&& 128 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ mask[n]? = some false ∧ mask[h.sh_link.val]? = some true

private theorem flag : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by
  simp only [bald_elf_types.SHF_LINK_ORDER]
  rfl

private theorem follows_exact (h : Shdr) (mask : Slice Bool) (si : Std.Usize) (inside : si.val < mask.val.length) :
    ∃ b, follows_lost h mask si = ok b ∧
      (b = true ↔ h.sh_flags.val &&& 128 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ mask.val[si.val]? = some false ∧ mask.val[h.sh_link.val]? = some true) := by
  have wide : (UScalar.cast .Usize h.sh_link).val = h.sh_link.val := by simp
  obtain ⟨m,read,is⟩ := Straight.result (Slice.index_usize_spec mask si inside)
  have at_ : mask.val[si.val]? = some m := by rw [is]; exact List.getElem?_eq_getElem inside
  have bits : (h.sh_flags &&& 128#u64 != 0#u64) = decide (h.sh_flags.val &&& 128 ≠ 0) := by
    have : (h.sh_flags &&& 128#u64).val = h.sh_flags.val &&& 128 := by simp
    rw [bne,beq_eq_decide,← decide_not]
    exact decide_eq_decide.mpr (not_congr (by rw [UScalar.eq_equiv,this]; rfl))
  unfold follows_lost
  simp only [flag,lift,bind_ok,bits]
  by_cases f : h.sh_flags.val &&& 128 = 0
  · exact ⟨false,by simp [f],by simp [f]⟩
  have zero : (UScalar.cast .Usize h.sh_link != 0#usize) = decide (h.sh_link.val ≠ 0) := by
    rw [bne,beq_eq_decide,← decide_not]
    exact decide_eq_decide.mpr (not_congr (by rw [UScalar.eq_equiv,wide]; rfl))
  simp only [zero]
  by_cases o : h.sh_link.val = 0
  · exact ⟨false,by simp [f,o],by simp [o]⟩
  · cases m with
    | true => exact ⟨false,by simp [f,o,read],by simp [at_]⟩
    | false =>
      by_cases low : h.sh_link.val < mask.val.length
      · obtain ⟨x,get,eq⟩ := Straight.result (Slice.index_usize_spec mask (UScalar.cast .Usize h.sh_link) (by rw [wide]; exact low))
        have there : mask.val[h.sh_link.val]? = some x := by
          simp only [eq,wide]; exact List.getElem?_eq_getElem low
        have less : UScalar.cast .Usize h.sh_link < Slice.len mask := by
          simp only [UScalar.lt_equiv,wide,Slice.len_val]; exact low
        exact ⟨x,by simp [f,o,read,less,get],by simp [f,o,at_,there]⟩
      · have less : ¬ UScalar.cast .Usize h.sh_link < Slice.len mask := by
          simp only [UScalar.lt_equiv,wide,Slice.len_val]; exact low
        exact ⟨false,by simp [f,o,read,less],by simp [List.getElem?_eq_none (Nat.le_of_not_lt low)]⟩

private theorem bytes_small (h : Shdr) (classes : Slice bald_section_class.SectionClass) (si : Std.Usize) :
    ∃ n, copied_bytes h classes si = ok n ∧ n.val ≤ h.sh_size.val := by
  unfold copied_bytes
  dsimp only
  split
  · rename_i low
    obtain ⟨c,read,_⟩ := Straight.result (Slice.index_usize_spec classes si (by
      simpa only [UScalar.lt_equiv,Slice.len_val] using low))
    rw [read,bind_ok,bald_section_class.SectionClass.copied]
    simp only [lift,bind_ok]
    split
    · exact ⟨_,rfl,Nat.le_refl _⟩
    · exact ⟨_,rfl,by simp⟩
  · exact ⟨_,rfl,by simp⟩

/-- The sections that the walk looks at. -/
def picked (listed : Slice Std.U32) (n : Nat) : Nat := if listed.val = [] then n else (listed.val.getD n 0#u32).val

/-- What stays true: only sections that go are marked, and the bytes still fit. -/
structure Walked (sections : Slice Shdr) (first : List Bool) (mask : Slice Bool) (dropped : Option Std.U64) : Prop where
  size : mask.val.length = sections.val.length
  goes : ∀ n : Nat, mask.val[n]? = some true → Goes sections.val first n
  more : ∀ n : Nat, first[n]? = some true → mask.val[n]? = some true
  fits : ∀ b : Std.U64, dropped = some b → b.val + room mask.val sections.val ≤ Std.U64.max

private theorem pass (listed : Slice Std.U32) (sections : Slice Shdr) (classes : Slice bald_section_class.SectionClass)
    (first : List Bool) (hi : Std.Usize) (inside : ∀ n < hi.val, picked listed n < sections.val.length)
    (short : listed.val ≠ [] → hi.val ≤ listed.val.length)
    (left : Nat) : ∀ (lo : Std.Usize) (mask : Slice Bool) (dropped : Option Std.U64) (again : Bool), hi.val - lo.val = left →
    Walked sections first mask dropped →
    ∃ mask' dropped' again', drop_followers_loop0_loop0 ⟨lo,hi⟩ listed sections classes mask dropped again = ok (mask',dropped',again') ∧
      Walked sections first mask' dropped' ∧ mask'.val.count false ≤ mask.val.count false ∧
      (again = true → again' = true) ∧ (again' = true → again = true ∨ mask'.val.count false < mask.val.count false) ∧
      (again' = false → mask' = mask ∧ ∀ n, lo.val ≤ n → n < hi.val → ¬Stays sections.val mask.val (picked listed n)) := by
  induction left with
  | zero =>
    intro lo mask dropped again none_ walked
    refine ⟨mask,dropped,again,?_,walked,Nat.le_refl _,id,.inl,fun _ => ⟨rfl,fun n a b => by omega⟩⟩
    rw [drop_followers_loop0_loop0]
    exact LoopRounds.last (by simp only [drop_followers_loop0_loop0.body,LoopRounds.noNumber lo hi (by omega),bind_ok,uncurry])
  | succ left ih =>
    intro lo mask dropped again some_ walked
    have here : lo.val < hi.val := by omega
    obtain ⟨j,val,step⟩ := LoopRounds.number lo hi here
    obtain ⟨si,which,is⟩ : ∃ si : Std.Usize, (if (listed.val = []) then ok lo else do
          let i ← Slice.index_usize listed lo
          ok (UScalar.cast .Usize i)) = ok si ∧ si.val = picked listed lo.val := by
      by_cases none_ : listed.val = []
      · exact ⟨lo,by simp [none_],by simp [picked,none_]⟩
      · obtain ⟨x,read,eq⟩ := Straight.result (Slice.index_usize_spec listed lo (Nat.lt_of_lt_of_le here (short none_)))
        refine ⟨UScalar.cast .Usize x,by simp [none_,read],?_⟩
        have at_ : listed.val[lo.val]? = some x := by rw [eq]; exact List.getElem?_eq_getElem (Nat.lt_of_lt_of_le here (short none_))
        simp [picked,none_,List.getD_eq_getElem?_getD,at_]
    have empty : core.slice.Slice.is_empty listed = ok (decide (listed.val = [])) := by
      cases e : listed.val <;> simp [core.slice.Slice.is_empty,e]
    have low : si.val < sections.val.length := is ▸ inside lo.val here
    obtain ⟨h,get,eq⟩ := Straight.result (Slice.index_usize_spec sections si low)
    have at_ : sections.val[si.val]? = some h := by rw [eq]; exact List.getElem?_eq_getElem low
    obtain ⟨b,test,means⟩ := follows_exact h mask si (Nat.lt_of_lt_of_eq low walked.size.symm)
    have stays : Stays sections.val mask.val (picked listed lo.val) ↔ b = true := by
      rw [means,← is]
      constructor
      · rintro ⟨h',a,rest⟩
        obtain rfl := Option.some.inj (at_.symm.trans a)
        exact rest
      · exact fun rest => ⟨h,at_,rest⟩
    cases b with
    | false =>
      obtain ⟨mask',dropped',again',run,next,less,on,went,end_⟩ := ih j mask dropped again (by omega) walked
      refine ⟨mask',dropped',again',?_,next,less,on,went,fun no => ⟨(end_ no).1,fun n a b => ?_⟩⟩
      · rw [← run,drop_followers_loop0_loop0]
        refine LoopRounds.more ?_
        simp only [drop_followers_loop0_loop0.body,step,bind_ok,uncurry,empty,decide_eq_true_eq]
        erw [which]
        simp [get,test]
      · by_cases e : n = lo.val
        · subst e; rw [stays]; simp
        · exact (end_ no).2 n (by omega) b
    | true =>
      obtain ⟨linked,named,kept,gone⟩ := means.mp rfl
      obtain ⟨n,bytes,small⟩ := bytes_small h classes si
      obtain ⟨mask1,put,set⟩ := Straight.result (Slice.update_spec mask si true (Nat.lt_of_lt_of_eq low walked.size.symm))
      have set : mask1.val = mask.val.set si.val true := by rw [set]; simp
      have sum := room_set mask.val sections.val si.val h kept at_
      have fewer := count_set mask.val si.val kept
      obtain ⟨dropped1,add,fits⟩ : ∃ d : Option Std.U64, (dropped = none ∧ d = none ∨ ∃ x z, dropped = some x ∧ d = some z ∧
          x + n = ok z ∧ core.num.U64.wrapping_add x n = z) ∧ ∀ b : Std.U64, d = some b → b.val + room mask1.val sections.val ≤ Std.U64.max := by
        cases dropped with
        | none => exact ⟨none,.inl ⟨rfl,rfl⟩,by simp⟩
        | some d =>
          have := walked.fits d rfl
          obtain ⟨z,plus,wraps,val⟩ := Straight.plus64 d n (by omega)
          refine ⟨some z,.inr ⟨d,z,rfl,rfl,plus,wraps⟩,fun b e => ?_⟩
          obtain rfl := Option.some.inj e
          have val : z.val = d.val + n.val := val
          rw [set]; omega
      have then_ : Walked sections first mask1 dropped1 := by
        refine ⟨by rw [set,List.length_set]; exact walked.size,fun m so => ?_,fun m so => ?_,fits⟩
        · rw [set,List.getElem?_set] at so
          by_cases e : si.val = m
          · subst e; exact .follows at_ linked named (walked.goes _ gone)
          · rw [ite_eq_right e] at so; exact walked.goes m so
        · rw [set,List.getElem?_set]
          have old := walked.more m so
          by_cases e : si.val = m
          · subst e; rw [old] at kept; simp at kept
          · rw [ite_eq_right e]; exact old
      obtain ⟨mask',dropped',again',run,next,less,on,went,end_⟩ := ih j mask1 dropped1 true (by omega) then_
      rw [set] at less
      refine ⟨mask',dropped',again',?_,next,by omega,fun _ => on rfl,fun _ => .inr (by omega),fun no => by simp [on rfl] at no⟩
      · rw [← run,drop_followers_loop0_loop0]
        refine LoopRounds.more ?_
        simp only [drop_followers_loop0_loop0.body,step,bind_ok,uncurry,empty,decide_eq_true_eq]
        erw [which]
        simp only [bind_ok,get,test,ite_true,put]
        rcases add with ⟨rfl,rfl⟩ | ⟨x,z,rfl,rfl,plus,wraps⟩
        · simp only [bind_ok]
        · simp only [bytes,bind_ok,lift]
          first
            | simp only [plus,bind_ok]
            | exact congrArg (fun y => ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask1,some y,true))) wraps

/-- Every section with the flag gets its turn. -/
def Listed (listed : Slice Std.U32) (sections : Slice Shdr) : Prop :=
  listed.val = [] ∨ (∀ x ∈ listed.val, x.val < sections.val.length) ∧
    ∀ (n : Nat) (h : Shdr), sections.val[n]? = some h → h.sh_flags.val &&& 128 ≠ 0 → n ∈ listed.val.map (·.val)

private theorem passes (listed : Slice Std.U32) (sections : Slice Shdr) (classes : Slice bald_section_class.SectionClass)
    (first : List Bool) (hi : Std.Usize) (inside : ∀ n < hi.val, picked listed n < sections.val.length)
    (short : listed.val ≠ [] → hi.val ≤ listed.val.length)
    (all : ∀ (n : Nat) (h : Shdr), sections.val[n]? = some h → h.sh_flags.val &&& 128 ≠ 0 → ∃ k < hi.val, picked listed k = n)
    (left : Nat) : ∀ (mask : Slice Bool) (dropped : Option Std.U64), mask.val.count false = left →
    Walked sections first mask dropped →
    ∃ mask' dropped', drop_followers_loop0 listed sections classes mask dropped hi true = ok (mask',dropped') ∧
      Walked sections first mask' dropped' ∧ ∀ n, ¬Stays sections.val mask'.val n := by
  induction left using Nat.strong_induction_on with
  | _ left ih =>
    intro mask dropped is walked
    obtain ⟨mask1,dropped1,again,run,next,_,_,went,end_⟩ := pass listed sections classes first hi inside short hi.val 0#usize mask dropped false
      (by simp) walked
    have one : drop_followers_loop0.body listed sections classes hi mask dropped true = ok (cont (mask1,dropped1,again)) := by
      simp only [drop_followers_loop0.body,ite_true]
      erw [run]
      simp only [bind_ok,uncurry]
    cases again with
    | true =>
      obtain ⟨mask',dropped',rest,now,none_⟩ := ih _ (by rcases went rfl with h | h <;> [simp at h; omega]) mask1 dropped1 rfl next
      refine ⟨mask',dropped',?_,now,none_⟩
      rw [← rest,drop_followers_loop0]
      exact LoopRounds.more one
    | false =>
      refine ⟨mask1,dropped1,?_,next,fun n stays => ?_⟩
      · rw [drop_followers_loop0]
        refine (LoopRounds.more one).trans (LoopRounds.last ?_)
        simp [drop_followers_loop0.body]
      · obtain ⟨h,at_,linked,_⟩ := id stays
        obtain ⟨k,low,rfl⟩ := all n h at_ linked
        rw [(end_ rfl).1] at stays
        exact (end_ rfl).2 k (by simp) low stays

/-- **Bald drops exactly the sections that follow a lost one**, also through other followers and in any order. `mask` marks the
sections that are lost already. The sizes of the kept sections must fit into the count of dropped bytes. -/
theorem followers_exact (listed : Slice Std.U32) (sections : Slice Shdr) (classes : Slice bald_section_class.SectionClass)
    (mask : Slice Bool) (dropped : Option Std.U64) (size : mask.val.length = sections.val.length) (all : Listed listed sections)
    (fits : ∀ b : Std.U64, dropped = some b → b.val + room mask.val sections.val ≤ Std.U64.max) :
    ∃ mask' dropped', drop_followers listed sections classes mask dropped = ok (mask',dropped') ∧
      mask'.val.length = mask.val.length ∧ ∀ n : Nat, mask'.val[n]? = some true ↔ Goes sections.val mask.val n := by
  obtain ⟨hi,count,is⟩ : ∃ hi : Std.Usize, (if listed.val = [] then ok (Slice.len sections) else ok (Slice.len listed)) = ok hi ∧
      hi.val = if listed.val = [] then sections.val.length else listed.val.length := by
    by_cases e : listed.val = []
    · exact ⟨Slice.len sections,by simp [e],by simp [e]⟩
    · exact ⟨Slice.len listed,by simp [e],by simp [e]⟩
  obtain ⟨mask',dropped',run,walked,none_⟩ := passes listed sections classes mask.val hi
    (by
      intro n low
      by_cases e : listed.val = []
      · simpa [picked,e,is] using low
      · rw [is,ite_eq_right e] at low
        rw [picked,ite_eq_right e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem low]
        exact (all.resolve_left e).1 _ (List.getElem_mem low))
    (by intro e; rw [is,ite_eq_right e])
    (by
      intro n h at_ linked
      by_cases e : listed.val = []
      · exact ⟨n,by rw [is,ite_eq_left e]; exact (List.getElem?_eq_some_iff.mp at_).1,by simp [picked,e]⟩
      · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ((all.resolve_left e).2 n h at_ linked)
        obtain ⟨k,low,rfl⟩ := List.mem_iff_getElem.mp mem
        exact ⟨k,by rw [is,ite_eq_right e]; exact low,by
          rw [picked,ite_eq_right e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem low]; rfl⟩)
    _ mask dropped rfl ⟨size,fun _ => .lost,fun _ => id,fits⟩
  have empty : core.slice.Slice.is_empty listed = ok (decide (listed.val = [])) := by
    cases e : listed.val <;> simp [core.slice.Slice.is_empty,e]
  refine ⟨mask',dropped',?_,walked.size.trans size.symm,fun n => ⟨walked.goes n,fun goes => ?_⟩⟩
  · rw [drop_followers,empty,bind_ok]
    simp only [decide_eq_true_eq]
    erw [count]
    rw [bind_ok]
    exact run
  · induction goes with
    | lost was => exact walked.more _ was
    | @follows n h at_ linked named _ gone =>
      have low : n < mask'.val.length := by rw [walked.size]; exact (List.getElem?_eq_some_iff.mp at_).1
      cases now : mask'.val[n]? with
      | none => rw [List.getElem?_eq_none_iff] at now; omega
      | some b =>
        cases b with
        | true => rfl
        | false => exact absurd ⟨h,at_,linked,named,now,gone⟩ (none_ n)

#print axioms followers_exact
end bald_resolve_comdat
