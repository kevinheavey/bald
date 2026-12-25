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

/-- Section `n` follows section `o`. -/
def Follows (sections : List Shdr) (n o : Nat) : Prop :=
  ∃ h, sections[n]? = some h ∧ h.sh_flags.val &&& 128 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ h.sh_link.val = o

/-- What stays true: only sections that go are marked, only followers get a new mark, and the bytes still fit. -/
structure Walked (sections : Slice Shdr) (first : List Bool) (mask : Slice Bool) (dropped : Option Std.U64) : Prop where
  size : mask.val.length = sections.val.length
  goes : ∀ n : Nat, mask.val[n]? = some true → Goes sections.val first n
  more : ∀ n : Nat, first[n]? = some true → mask.val[n]? = some true
  plain : ∀ (n : Nat) h, sections.val[n]? = some h → h.sh_flags.val &&& 128 = 0 → mask.val[n]? = some true → first[n]? = some true
  fits : ∀ b : Std.U64, dropped = some b → b.val + room mask.val sections.val ≤ Std.U64.max

/-- One more follower of a lost section gets its mark. -/
private theorem marks {sections : Slice Shdr} {first : List Bool} {mask : Slice Bool} {dropped : Option Std.U64} (walked : Walked sections first mask dropped)
    (classes : Slice bald_section_class.SectionClass) {si : Std.Usize} {h : Shdr} (at_ : sections.val[si.val]? = some h) (linked : h.sh_flags.val &&& 128 ≠ 0)
    (named : h.sh_link.val ≠ 0) (kept : mask.val[si.val]? = some false) (gone : mask.val[h.sh_link.val]? = some true) :
    ∃ (n : Std.U64) (mask1 : Slice Bool) (d : Option Std.U64), copied_bytes h classes si = ok n ∧ Slice.update mask si true = ok mask1 ∧ mask1.val = mask.val.set si.val true ∧
      (dropped = none ∧ d = none ∨ ∃ x z, dropped = some x ∧ d = some z ∧ x + n = ok z ∧ core.num.U64.wrapping_add x n = z) ∧ Walked sections first mask1 d := by
  have low : si.val < sections.val.length := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨n,bytes,small⟩ := bytes_small h classes si
  obtain ⟨mask1,put,set⟩ := Straight.result (Slice.update_spec mask si true (Nat.lt_of_lt_of_eq low walked.size.symm))
  have set : mask1.val = mask.val.set si.val true := by rw [set]; simp
  have sum := room_set mask.val sections.val si.val h kept at_
  obtain ⟨d,add,fits⟩ : ∃ d : Option Std.U64, (dropped = none ∧ d = none ∨ ∃ x z, dropped = some x ∧ d = some z ∧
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
  refine ⟨n,mask1,d,bytes,put,set,add,by rw [set,List.length_set]; exact walked.size,fun m so => ?_,fun m so => ?_,fun m x there none_ so => ?_,fits⟩
  · rw [set,List.getElem?_set] at so
    by_cases e : si.val = m
    · subst e; exact .follows at_ linked named (walked.goes _ gone)
    · rw [ite_eq_right e] at so; exact walked.goes m so
  · rw [set,List.getElem?_set]
    have old := walked.more m so
    by_cases e : si.val = m
    · subst e; rw [old] at kept; simp at kept
    · rw [ite_eq_right e]; exact old
  · rw [set,List.getElem?_set] at so
    by_cases e : si.val = m
    · subst e; obtain rfl := Option.some.inj (at_.symm.trans there); exact absurd none_ linked
    · rw [ite_eq_right e] at so; exact walked.plain m x there none_ so

private theorem kept_on {l : List Bool} {i n : Nat} (h : l[n]? = some true) : (l.set i true)[n]? = some true := by
  rw [List.getElem?_set]
  split
  · subst_vars; rw [ite_eq_left (List.getElem?_eq_some_iff.mp h).1]
  · exact h

private theorem kept_off {l : List Bool} {i n : Nat} (h : (l.set i true)[n]? = some false) : l[n]? = some false ∧ i ≠ n := by
  rw [List.getElem?_set] at h
  split at h
  · split at h <;> simp at h
  · exact ⟨h,by assumption⟩

/-- The list has each follower that is still kept and whose owner can still go. The owner of any other one is no follower, so it stays. -/
def Waits (sections : List Shdr) (mask : List Bool) (waiting : List (Std.Usize × Std.Usize)) (n : Nat) : Prop :=
  ∀ o, Follows sections n o → mask[n]? = some false →
    (∃ p ∈ waiting, p.1.val = o ∧ p.2.val = n) ∨ mask[o]? ≠ some true ∧ ∀ h, sections[o]? = some h → h.sh_flags.val &&& 128 = 0

private theorem Waits.set {sections : List Shdr} {mask : List Bool} {waiting} {n i : Nat} (w : Waits sections mask waiting n)
    {h : Shdr} (at_ : sections[i]? = some h) (linked : h.sh_flags.val &&& 128 ≠ 0) : Waits sections (mask.set i true) waiting n := by
  intro o follows kept
  obtain ⟨kept,_⟩ := kept_off kept
  refine (w o follows kept).imp_right fun ⟨stays,none_⟩ => ⟨?_,none_⟩
  rw [List.getElem?_set]
  split
  · subst_vars; exact absurd (none_ h at_) linked
  · exact stays

private theorem Waits.grow {sections : List Shdr} {mask : List Bool} {waiting more_ : List (Std.Usize × Std.Usize)} {n : Nat} (w : Waits sections mask waiting n) :
    Waits sections mask (waiting ++ more_) n := fun o f k => (w o f k).imp_left fun ⟨p,m,e⟩ => ⟨p,List.mem_append_left _ m,e⟩

/-- The first pass. -/
private theorem pass (listed : Slice Std.U32) (sections : Slice Shdr) (classes : Slice bald_section_class.SectionClass)
    (first : List Bool) (hi : Std.Usize) (inside : ∀ n < hi.val, picked listed n < sections.val.length)
    (short : listed.val ≠ [] → hi.val ≤ listed.val.length)
    (left : Nat) : ∀ (lo : Std.Usize) (mask : Slice Bool) (dropped : Option Std.U64) (waiting : alloc.vec.Vec (Std.Usize × Std.Usize)), hi.val - lo.val = left →
    lo.val ≤ hi.val → waiting.val.length ≤ lo.val → Walked sections first mask dropped → (∀ p ∈ waiting.val, Follows sections.val p.2.val p.1.val ∧ p.1.val < sections.val.length) →
    (∀ k < lo.val, Waits sections.val mask.val waiting.val (picked listed k)) →
    ∃ mask' dropped' waiting', drop_followers_loop0 ⟨lo,hi⟩ listed sections classes mask dropped waiting = ok (mask',dropped',waiting') ∧
      Walked sections first mask' dropped' ∧ (∀ p ∈ waiting'.val, Follows sections.val p.2.val p.1.val ∧ p.1.val < sections.val.length) ∧
      ∀ k < hi.val, Waits sections.val mask'.val waiting'.val (picked listed k) := by
  induction left with
  | zero =>
    intro lo mask dropped waiting none_ le _ walked real waits
    refine ⟨mask,dropped,waiting,?_,walked,real,fun k low => waits k (by omega)⟩
    rw [drop_followers_loop0]
    exact LoopRounds.last (by simp only [drop_followers_loop0.body,LoopRounds.noNumber lo hi (by omega),bind_ok,uncurry])
  | succ left ih =>
    intro lo mask dropped waiting some_ _ few walked real waits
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
    have next {waiting1 : alloc.vec.Vec (Std.Usize × Std.Usize)} {mask1 : Slice Bool} (old : ∀ k < lo.val, Waits sections.val mask1.val waiting1.val (picked listed k))
        (new : Waits sections.val mask1.val waiting1.val si.val) : ∀ k < j.val, Waits sections.val mask1.val waiting1.val (picked listed k) := by
      intro k less
      by_cases e : k = lo.val
      · rw [e,← is]; exact new
      · exact old k (by omega)
    cases b with
    | true =>
      obtain ⟨linked,named,kept,gone⟩ := means.mp rfl
      obtain ⟨n,mask1,dropped1,bytes,put,set,add,then_⟩ := marks walked classes at_ linked named kept gone
      obtain ⟨mask',dropped',waiting',run,rest⟩ := ih j mask1 dropped1 waiting (by omega) (by omega) (by omega) then_ real
        (next (fun k less => by rw [set]; exact (waits k less).set at_ linked) (fun o _ off => by rw [set] at off; exact absurd rfl (kept_off off).2))
      refine ⟨mask',dropped',waiting',?_,rest⟩
      rw [← run,drop_followers_loop0]
      refine LoopRounds.more ?_
      simp only [drop_followers_loop0.body,step,bind_ok,uncurry,empty,decide_eq_true_eq]
      erw [which]
      simp only [bind_ok,get,test,ite_true,put]
      rcases add with ⟨rfl,rfl⟩ | ⟨x,z,rfl,rfl,plus,wraps⟩
      · simp only [bind_ok]
      · simp only [bytes,bind_ok,lift]
        first
          | simp only [plus,bind_ok]
          | exact congrArg (fun y => ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask1,some y,waiting))) wraps
    | false =>
      have no : ¬(h.sh_flags.val &&& 128 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ mask.val[si.val]? = some false ∧ mask.val[h.sh_link.val]? = some true) := fun c => by simp at means; exact means c.1 c.2.1 c.2.2.1 c.2.2.2
      have wide : (UScalar.cast .Usize h.sh_link).val = h.sh_link.val := by simp
      have same (new : Waits sections.val mask.val waiting.val si.val)
          (one : drop_followers_loop0.body listed sections classes ⟨lo,hi⟩ mask dropped waiting = ok (cont (⟨j,hi⟩,mask,dropped,waiting))) :
          ∃ mask' dropped' waiting', drop_followers_loop0 ⟨lo,hi⟩ listed sections classes mask dropped waiting = ok (mask',dropped',waiting') ∧
            Walked sections first mask' dropped' ∧ (∀ p ∈ waiting'.val, Follows sections.val p.2.val p.1.val ∧ p.1.val < sections.val.length) ∧
            ∀ k < hi.val, Waits sections.val mask'.val waiting'.val (picked listed k) := by
        obtain ⟨mask',dropped',waiting',run,rest⟩ := ih j mask dropped waiting (by omega) (by omega) (by omega) walked real (next waits new)
        exact ⟨mask',dropped',waiting',by rw [← run,drop_followers_loop0]; exact LoopRounds.more one,rest⟩
      have bits (h : Shdr) : (h.sh_flags &&& 128#u64 != 0#u64) = decide (h.sh_flags.val &&& 128 ≠ 0) := by
        have : (h.sh_flags &&& 128#u64).val = h.sh_flags.val &&& 128 := by simp
        rw [bne,beq_eq_decide,← decide_not]
        exact decide_eq_decide.mpr (not_congr (by rw [UScalar.eq_equiv,this]; rfl))
      have mine {o : Nat} (f : Follows sections.val si.val o) : h.sh_flags.val &&& 128 ≠ 0 ∧ h.sh_link.val ≠ 0 ∧ h.sh_link.val = o := by
        obtain ⟨x,there,rest⟩ := f
        obtain rfl := Option.some.inj (at_.symm.trans there); exact rest
      have start {r} (e : (do
          let i ← bald_elf_types.SHF_LINK_ORDER
          let i1 ← lift (h.sh_flags &&& i)
          if i1 != 0#u64 then do
            let b2 ← Slice.index_usize mask si
            if b2 then ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask,dropped,waiting))
            else do
              let owner ← lift (UScalar.cast .Usize h.sh_link)
              if owner != 0#usize then do
                let o1 ← core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) sections owner
                let b3 ← core.option.Option.is_some_and drop_followers.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5ShdrBool o1 ()
                if b3 then do
                  let waiting1 ← alloc.vec.Vec.push waiting (owner,si)
                  ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask,dropped,waiting1))
                else ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask,dropped,waiting))
              else ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask,dropped,waiting))
          else ok (cont ((⟨j,hi⟩ : core.ops.range.Range Std.Usize),mask,dropped,waiting)) :
            Result (ControlFlow (core.ops.range.Range Std.Usize × Slice Bool × Option Std.U64 × alloc.vec.Vec (Std.Usize × Std.Usize)) (Slice Bool × Option Std.U64 × alloc.vec.Vec (Std.Usize × Std.Usize)))) = r) :
          drop_followers_loop0.body listed sections classes ⟨lo,hi⟩ mask dropped waiting = r := by
        rw [← e]
        simp only [drop_followers_loop0.body,step,bind_ok,uncurry,empty,decide_eq_true_eq]
        erw [which]
        simp only [bind_ok,get,test,Bool.false_eq_true,ite_false]
      by_cases f : h.sh_flags.val &&& 128 = 0
      · exact same (fun o fo _ => absurd f (mine fo).1) (start (by simp [flag,lift,bits,f]))
      obtain ⟨m,read,eqm⟩ := Straight.result (Slice.index_usize_spec mask si (Nat.lt_of_lt_of_eq low walked.size.symm))
      have mat : mask.val[si.val]? = some m := by rw [eqm]; exact List.getElem?_eq_getElem _
      cases m with
      | true => exact same (fun o _ off => by rw [mat] at off; simp at off) (start (by simp [flag,lift,bits,f,read]))
      | false =>
        have zero : (UScalar.cast .Usize h.sh_link != 0#usize) = decide (h.sh_link.val ≠ 0) := by
          rw [bne,beq_eq_decide,← decide_not]
          exact decide_eq_decide.mpr (not_congr (by rw [UScalar.eq_equiv,wide]; rfl))
        by_cases o0 : h.sh_link.val = 0
        · exact same (fun o fo _ => absurd o0 (mine fo).2.1) (start (by simp [flag,lift,bits,f,read,zero,o0]))
        have found : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice bald_elf_abi.Shdr) sections (UScalar.cast .Usize h.sh_link) = ok sections.val[h.sh_link.val]? := by
          simp [core.slice.Slice.get,core.slice.index.Usize.get,wide]
        by_cases owner : ∃ x, sections.val[h.sh_link.val]? = some x ∧ x.sh_flags.val &&& 128 ≠ 0
        · obtain ⟨x,xat,xf⟩ := owner
          have room : waiting.val.length < Std.Usize.max := by have := hi.hBounds; scalar_tac
          obtain ⟨waiting1,push,pushed⟩ := Straight.result (alloc.vec.Vec.push_spec waiting (UScalar.cast .Usize h.sh_link,si) room)
          obtain ⟨mask',dropped',waiting',run,rest⟩ := ih j mask dropped waiting1 (by omega) (by omega) (by rw [pushed]; simp; omega) walked
            (by
              intro p mem
              rw [pushed] at mem
              rcases List.mem_append.mp mem with mem | mem
              · exact real p mem
              · obtain rfl := List.mem_singleton.mp mem; exact ⟨⟨h,at_,f,o0,wide.symm⟩,by rw [show _ = h.sh_link.val from wide]; exact (List.getElem?_eq_some_iff.mp xat).1⟩)
            (next (fun k less => by rw [pushed]; exact (waits k less).grow) (fun o fo _ => .inl ⟨_,by rw [pushed]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl),wide.trans (mine fo).2.2,rfl⟩))
          refine ⟨mask',dropped',waiting',?_,rest⟩
          rw [← run,drop_followers_loop0]
          exact LoopRounds.more (start (by simp [flag,lift,bits,f,read,zero,o0,found,xat,core.option.Option.is_some_and,
            drop_followers.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5ShdrBool.call_once,xf,push]))
        · refine same (fun o fo _ => .inr ?_) (start ?_)
          · obtain ⟨_,_,rfl⟩ := mine fo
            exact ⟨fun yes => no ⟨f,o0,mat,yes⟩,fun x xat => by_contra fun xf => owner ⟨x,xat,xf⟩⟩
          · cases xat : sections.val[h.sh_link.val]? with
            | none => simp [flag,lift,bits,f,read,zero,o0,found,xat,core.option.Option.is_some_and]
            | some x =>
              have xf : x.sh_flags.val &&& 128 = 0 := by_contra fun xf => owner ⟨x,xat,xf⟩
              simp [flag,lift,bits,f,read,zero,o0,found,xat,core.option.Option.is_some_and,
                drop_followers.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared5ShdrBool.call_once,xf]

/-! ## The list of owners -/

abbrev Wait := Std.Usize × Std.Usize

private theorem wait_order (s : Slice Wait) : ∃ out, core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s = ok out ∧
    out.val.Perm s.val ∧ out.val.Pairwise fun a b => a.1.val ≤ b.1.val := by
  let below (a b : Wait) : Bool := decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val < b.2.val)
  have part (x y : Std.Usize) : core.cmp.impls.PartialOrdUsize.partial_cmp x y = some (compare x.val y.val) := rfl
  have lt (a b : Wait) : (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize).partialOrdInst.lt a b = ok (below a b) := by
    obtain ⟨a,s⟩ := a
    obtain ⟨b,t⟩ := b
    first
      | (simp only [core.tuple.PartialOrdPair.lt,below,liftFun2,lift,part,bind_ok,core.cmp.impls.PartialOrdUsize.lt]
         rcases Nat.lt_trichotomy a.val b.val with h | h | h
         · simp [Nat.compare_eq_lt.mpr h,h]
         · simp [Nat.compare_eq_eq.mpr h,h]
         · simp [Nat.compare_eq_gt.mpr h,show ¬ a.val < b.val by omega,show ¬ a.val = b.val by omega])
  obtain ⟨out,run,perm,order⟩ := Straight.result (core.slice.Slice.sort_unstable.spec _ s below ⟨lt,
    fun a b h => by simp only [below,decide_eq_true_eq,decide_eq_false_iff_not] at *; omega,
    fun a b c h g => by simp only [below,decide_eq_false_iff_not] at *; omega⟩)
  exact ⟨out,run,perm,order.imp fun {a b} h => by simp only [below,decide_eq_false_iff_not] at h; omega⟩

/-- The entries of one owner are together. -/
private theorem cut_exact (o : Nat) : ∀ l : List Wait, l.Pairwise (fun a b => a.1.val ≤ b.1.val) → ∃ cut ≤ l.length,
    (∀ (i : Nat) (hi : i < l.length), l[i].1.val < o ↔ i < cut) ∧ ∀ p ∈ l, p.1.val = o → p ∈ (l.drop cut).takeWhile fun p => decide (p.1.val = o)
  | [], _ => ⟨0,by simp,by simp,by simp⟩
  | x :: xs, order => by
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp order
    by_cases low : x.1.val < o
    · obtain ⟨cut,le,part,run⟩ := cut_exact o xs rest
      refine ⟨cut+1,by simpa using le,fun i hi => ?_,fun p mem is => ?_⟩
      · cases i with
        | zero => simpa using low
        | succ i => simpa using part i (by simpa using hi)
      · rcases List.mem_cons.mp mem with rfl | mem
        · omega
        · exact run p mem is
    · refine ⟨0,by simp,fun i hi => ?_,fun p mem is => ?_⟩
      · cases i with
        | zero => simpa using low
        | succ i => simp only [List.getElem_cons_succ]; have := head _ (List.getElem_mem (by simpa using hi)); omega
      · have run : ∀ l : List Wait, l.Pairwise (fun a b => a.1.val ≤ b.1.val) → (∀ q ∈ l, o ≤ q.1.val) → p ∈ l → p ∈ l.takeWhile fun p => decide (p.1.val = o) := by
          intro l
          induction l with
          | nil => intro _ _ h; exact h
          | cons y ys ih =>
            intro order high mem
            obtain ⟨before,rest⟩ := List.pairwise_cons.mp order
            have same : y.1.val = o := by
              have a := high y List.mem_cons_self
              rcases List.mem_cons.mp mem with rfl | m
              · exact is
              · have := before p m; omega
            rw [List.takeWhile_cons_of_pos (by simp [same])]
            rcases List.mem_cons.mp mem with rfl | m
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (ih rest (fun q m => high q (List.mem_cons_of_mem _ m)) m)
        exact run (x :: xs) order (fun q m => by
          rcases List.mem_cons.mp m with rfl | m
          · omega
          · have := head q m; omega) mem

private theorem count_true : ∀ ms : List Bool, ((List.range ms.length).filter fun i => ms[i]? == some true).length + ms.count false = ms.length
  | [] => rfl
  | m :: ms => by
    have ih := count_true ms
    have shift : (((List.range ms.length).map Nat.succ).filter fun i => (m :: ms)[i]? == some true).length =
        ((List.range ms.length).filter fun i => ms[i]? == some true).length := by
      rw [List.filter_map,List.length_map]; rfl
    rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.count_cons]
    cases m <;> simp only [List.getElem?_cons_zero] <;> simp [shift] <;> omega

/-- Different lost sections are at most as many as there are. -/
private theorem few_lost (ms : List Bool) (l : List Nat) (once : l.Nodup) (lost : ∀ n ∈ l, ms[n]? = some true) : l.length + ms.count false ≤ ms.length := by
  have count := count_true ms
  have sub : l.length ≤ ((List.range ms.length).filter fun i => ms[i]? == some true).length := by
    refine (List.subperm_of_subset once fun n m => ?_).length_le
    have := lost n m
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (List.getElem?_eq_some_iff.mp this).1,by simp [this]⟩
  omega

/-- What the walk over the list keeps true: a follower that is still kept although its owner is lost has its owner on the list. -/
structure Owed (sections : Slice Shdr) (first before : List Bool) (mask : Slice Bool) (dropped : Option Std.U64) (lost : alloc.vec.Vec Std.Usize) : Prop
    extends Walked sections first mask dropped where
  since : ∀ n : Nat, before[n]? = some true → mask.val[n]? = some true
  gone : ∀ o ∈ lost.val, mask.val[o.val]? = some true
  few : lost.val.length + mask.val.count false ≤ sections.val.length

/-- A follower that is kept although its owner is lost. -/
def Stays (sections : List Shdr) (mask : List Bool) (n o : Nat) : Prop := Follows sections n o ∧ mask[n]? = some false ∧ mask[o]? = some true

/-- One owner: all its followers go. -/
private theorem owner_goes {sections : Slice Shdr} {first before : List Bool} (classes : Slice bald_section_class.SectionClass) {owner : Nat}
    {it : core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter Wait) drop_followers.closure_5} {xs : List Wait}
    (all : (core.iter.traits.iterator.IteratorTakeWhile (core.iter.traits.iterator.IteratorSliceIter Wait)
      drop_followers.closure_5.Insts.CoreOpsFunctionFnMutTupleShared7Shared5PairUsizeUsizeBool).Yields it xs) :
    ∀ (mask : Slice Bool) (dropped : Option Std.U64) (lost : alloc.vec.Vec Std.Usize), Owed sections first before mask dropped lost →
    (∀ p ∈ xs, Follows sections.val p.2.val owner) → mask.val[owner]? = some true →
    ∃ mask' dropped' lost', drop_followers_loop1_loop0 it sections classes mask dropped lost = ok (mask',dropped',lost') ∧
      Owed sections first before mask' dropped' lost' ∧ lost'.val.length + mask'.val.count false ≤ lost.val.length + mask.val.count false ∧
      (∀ o ∈ lost.val, o ∈ lost'.val) ∧ (∀ p ∈ xs, mask'.val[p.2.val]? = some true) ∧
      (∀ n : Nat, mask.val[n]? = some true → mask'.val[n]? = some true) ∧
      ∀ n : Nat, mask'.val[n]? = some true → mask.val[n]? = some true ∨ ∃ o ∈ lost'.val, o.val = n := by
  induction all with
  | nil stop =>
    intro mask dropped lost owed _ _
    refine ⟨mask,dropped,lost,?_,owed,Nat.le_refl _,fun _ => id,by simp,fun _ => id,fun _ => .inl⟩
    have stop : core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _ := stop
    rw [drop_followers_loop1_loop0]
    exact LoopRounds.last (by simp only [drop_followers_loop1_loop0.body,stop,bind_ok,uncurry])
  | @cons s rest p xs next _ ih =>
    intro mask dropped lost owed real mine
    have next : core.iter.adapters.take_while.TakeWhile.Insts.CoreIterTraitsIteratorIterator.next _ _ _ = _ := next
    obtain ⟨o,si⟩ := p
    obtain ⟨h,at_,linked,named,link⟩ : Follows sections.val si.val owner := real _ List.mem_cons_self
    have low : si.val < sections.val.length := (List.getElem?_eq_some_iff.mp at_).1
    obtain ⟨m,read,eqm⟩ := Straight.result (Slice.index_usize_spec mask si (Nat.lt_of_lt_of_eq low owed.size.symm))
    have mat : mask.val[si.val]? = some m := by rw [eqm]; exact List.getElem?_eq_getElem _
    cases m with
    | true =>
      obtain ⟨mask',dropped',lost',run,owed',less,on,all_,grows,new⟩ := ih mask dropped lost owed (fun p m => real p (List.mem_cons_of_mem _ m)) mine
      refine ⟨mask',dropped',lost',?_,owed',less,on,fun p mem => ?_,grows,new⟩
      · rw [← run,drop_followers_loop1_loop0]
        exact LoopRounds.more (by simp only [drop_followers_loop1_loop0.body,next,bind_ok,uncurry,read,ite_true])
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact grows _ mat
        · exact all_ p mem
    | false =>
      obtain ⟨n,mask1,dropped1,bytes,put,set,add,then_⟩ := marks owed.toWalked classes at_ linked named mat (by rw [link]; exact mine)
      have fewer : (mask.val.set si.val true).count false + 1 = mask.val.count false := count_set mask.val si.val mat
      have few := owed.few
      obtain ⟨lost1,push,pushed⟩ := Straight.result (alloc.vec.Vec.push_spec lost si (by have := sections.property; omega))
      have here : mask1.val[si.val]? = some true := by rw [set,List.getElem?_set_self (Nat.lt_of_lt_of_eq low owed.size.symm)]
      have owed1 : Owed sections first before mask1 dropped1 lost1 :=
        ⟨then_,fun n so => by rw [set]; exact kept_on (owed.since n so),fun o mem => by
          rw [pushed] at mem
          rcases List.mem_append.mp mem with mem | mem
          · rw [set]; exact kept_on (owed.gone o mem)
          · obtain rfl := List.mem_singleton.mp mem; exact here,by
          rw [pushed,set,List.length_append,List.length_singleton]; omega⟩
      obtain ⟨mask',dropped',lost',run,owed',less,on,all_,grows,new⟩ := ih mask1 dropped1 lost1 owed1 (fun p m => real p (List.mem_cons_of_mem _ m))
        (by rw [set]; exact kept_on mine)
      have back : si ∈ lost'.val := on si (by rw [pushed]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
      refine ⟨mask',dropped',lost',?_,owed',?_,fun o m => on o (by rw [pushed]; exact List.mem_append_left _ m),fun p mem => ?_,
        fun n so => grows n (by rw [set]; exact kept_on so),fun n so => ?_⟩
      · rw [← run,drop_followers_loop1_loop0]
        refine LoopRounds.more ?_
        have get : Slice.index_usize sections si = ok h := by
          obtain ⟨x,get,eq⟩ := Straight.result (Slice.index_usize_spec sections si low)
          have : sections.val[si.val]? = some x := by rw [eq]; exact List.getElem?_eq_getElem low
          rw [get]; exact congrArg ok (Option.some.inj (this.symm.trans at_))
        simp only [drop_followers_loop1_loop0.body,next,bind_ok,uncurry,read,Bool.false_eq_true,ite_false]
        rcases add with ⟨rfl,rfl⟩ | ⟨x,z,rfl,rfl,plus,wraps⟩
        · simp only [bind_ok,put,push]
        · simp only [get,bytes,bind_ok,lift]
          first
            | (simp only [plus,bind_ok,put,push]; done)
            | (simp only [bind_ok,put,push]; exact congrArg (fun y => ok (cont (rest,mask1,some y,lost1))) wraps)
      · rw [pushed,set,List.length_append,List.length_singleton] at less; omega
      · rcases List.mem_cons.mp mem with rfl | mem
        · exact grows _ here
        · exact all_ p mem
      · rcases new n so with old | new
        · rw [set,List.getElem?_set] at old
          split at old
          · subst_vars; exact .inr ⟨si,back,rfl⟩
          · exact .inl old
        · exact .inr new

private theorem deref_slice {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
  apply (Slice.eq_iff _ _).mpr
  simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]

/-- The walk over the owners. -/
private theorem owners {sections : Slice Shdr} {first before : List Bool} (classes : Slice bald_section_class.SectionClass) {waiting : alloc.vec.Vec Wait}
    (sorted : waiting.val.Pairwise fun a b => a.1.val ≤ b.1.val) (real : ∀ p ∈ waiting.val, Follows sections.val p.2.val p.1.val)
    (waits : ∀ (mask : Slice Bool) dropped, Walked sections first mask dropped → (∀ n : Nat, before[n]? = some true → mask.val[n]? = some true) →
      ∀ n o, Stays sections.val mask.val n o → ∃ p ∈ waiting.val, p.1.val = o ∧ p.2.val = n) (left : Nat) :
    ∀ (mask : Slice Bool) (dropped : Option Std.U64) (lost : alloc.vec.Vec Std.Usize), lost.val.length + mask.val.count false = left →
    Owed sections first before mask dropped lost → (∀ n o, Stays sections.val mask.val n o → ∃ x ∈ lost.val, x.val = o) →
    ∃ mask' dropped', drop_followers_loop1 lost sections classes mask dropped waiting = ok (mask',dropped') ∧
      Walked sections first mask' dropped' ∧ ∀ n o, ¬Stays sections.val mask'.val n o := by
  induction left using Nat.strong_induction_on with
  | _ left ih =>
    intro mask dropped lost size owed pending
    rcases List.eq_nil_or_concat lost.val with none_ | ⟨front,owner,is⟩
    · refine ⟨mask,dropped,?_,owed.toWalked,fun n o stays => ?_⟩
      · rw [drop_followers_loop1]
        exact LoopRounds.last (by simp only [drop_followers_loop1.body,alloc.vec.Vec.pop_empty lost none_,bind_ok,uncurry])
      · obtain ⟨x,mem,_⟩ := pending n o stays
        rw [none_] at mem; cases mem
    have is : lost.val = front ++ [owner] := by simpa using is
    let lost0 : alloc.vec.Vec Std.Usize := .from front (by have := lost.property; rw [is,List.length_append,List.length_singleton] at this; omega)
    have front_ : lost0.val = front := by simp [lost0]
    have pop : alloc.vec.Vec.pop lost = ok (some owner,lost0) := alloc.vec.Vec.pop_last lost0 owner lost (by rw [front_,is])
    have marked := owed.gone owner (by rw [is]; exact List.mem_append_right _ (List.mem_singleton.mpr rfl))
    obtain ⟨cut,within,part,run_⟩ := cut_exact owner.val waiting.val sorted
    obtain ⟨start,search,start_⟩ := Straight.result (core.slice.Slice.partition_point.spec
      drop_followers.closure_4.Insts.CoreOpsFunctionFnMutTupleShared6PairUsizeUsizeBool (alloc.vec.Vec.deref waiting) owner cut (by simpa [alloc.vec.Vec.deref] using within)
      (by
        intro i hi
        have this := part i (by simpa [alloc.vec.Vec.deref] using hi)
        have same : (alloc.vec.Vec.deref waiting).val[i] = waiting.val[i]'(by simpa [alloc.vec.Vec.deref] using hi) := by simp [alloc.vec.Vec.deref]
        rw [same]
        change ok (decide ((waiting.val[i]'(by simpa [alloc.vec.Vec.deref] using hi)).1 < owner),owner) = _
        rw [decide_eq_decide.mpr ((UScalar.lt_equiv _ _).trans this)]))
    obtain ⟨tail,index,tail_,_⟩ := Straight.result (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec (⟨start⟩ : core.ops.range.RangeFrom Std.Usize)
      (alloc.vec.Vec.deref waiting) (by simp only [alloc.vec.Vec.deref] ; simp [start_,within]))
    have tail_ : tail.val = waiting.val.drop cut := by simpa [start_,alloc.vec.Vec.deref] using tail_
    let it : core.iter.adapters.take_while.TakeWhile (core.slice.iter.Iter Wait) drop_followers.closure_5 := ⟨⟨tail,0⟩,false,owner⟩
    have entries := (core.iter.traits.iterator.Iterator.Yields.ofSlice tail 0).takeWhile
      drop_followers.closure_5.Insts.CoreOpsFunctionFnMutTupleShared7Shared5PairUsizeUsizeBool owner (fun p => decide (p.1.val = owner.val)) (by
        intro p _
        change ok (decide (p.1 = owner),owner) = _
        rw [decide_eq_decide.mpr (UScalar.eq_equiv p.1 owner)])
    rw [List.drop_zero,tail_] at entries
    have owed0 : Owed sections first before mask dropped lost0 :=
      ⟨owed.toWalked,owed.since,fun o m => owed.gone o (by rw [is]; exact List.mem_append_left _ (front_ ▸ m)),by
        have := owed.few; rw [is,List.length_append,List.length_singleton] at this; rw [front_]; omega⟩
    obtain ⟨mask1,dropped1,lost1,inner,owed1,less,on,all_,grows,new⟩ := owner_goes classes entries mask dropped lost0 owed0 (fun p mem => by
      have same := List.all_eq_true.mp List.all_takeWhile p mem
      have := real p (List.mem_of_mem_drop ((List.takeWhile_sublist _).subset mem))
      rwa [of_decide_eq_true same] at this) marked
    have size1 : lost1.val.length + mask1.val.count false < left := by
      rw [is,List.length_append,List.length_singleton] at size; rw [front_] at less; omega
    obtain ⟨mask',dropped',run,rest⟩ := ih _ size1 mask1 dropped1 lost1 rfl owed1 (fun n o stays => by
      obtain ⟨p,mem,rfl,rfl⟩ := waits mask1 dropped1 owed1.toWalked owed1.since n o stays
      obtain ⟨follows,off,gone⟩ := stays
      by_cases e : p.1.val = owner.val
      · rw [all_ p (run_ p mem e)] at off; simp at off
      rcases new _ gone with old | found
      · have off0 : mask.val[p.2.val]? = some false := by
          have low : p.2.val < mask.val.length := by rw [owed.size,← owed1.size]; exact (List.getElem?_eq_some_iff.mp off).1
          cases m : mask.val[p.2.val]? with
          | none => rw [List.getElem?_eq_none_iff] at m; omega
          | some b =>
            cases b with
            | false => rfl
            | true => rw [grows _ m] at off; simp at off
        obtain ⟨x,mx,same⟩ := pending _ _ ⟨follows,off0,old⟩
        rw [is] at mx
        rcases List.mem_append.mp mx with mx | mx
        · exact ⟨x,on x (by rw [front_]; exact mx),same⟩
        · obtain rfl := List.mem_singleton.mp mx; exact absurd same.symm e
      · exact found)
    refine ⟨mask',dropped',?_,rest⟩
    rw [← run,drop_followers_loop1]
    refine LoopRounds.more ?_
    have index : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice (Std.Usize × Std.Usize)) waiting ⟨start⟩ = ok tail := by unfold alloc.vec.Vec.index; rw [← deref_slice]; exact index
    simp only [drop_followers_loop1.body,pop,bind_ok,uncurry]
    erw [search]
    simp only [bind_ok]
    erw [index]
    simp only [bind_ok,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.take_while.trait_default,core.iter.traits.iterator.Iterator.take_while.default]
    erw [inner]
    simp only [bind_ok,uncurry]

/-- Every section with the flag gets its turn. -/
def Listed (listed : Slice Std.U32) (sections : Slice Shdr) : Prop :=
  listed.val = [] ∨ (∀ x ∈ listed.val, x.val < sections.val.length) ∧
    ∀ (n : Nat) (h : Shdr), sections.val[n]? = some h → h.sh_flags.val &&& 128 ≠ 0 → n ∈ listed.val.map (·.val)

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
  have inside : ∀ n < hi.val, picked listed n < sections.val.length := by
    intro n low
    by_cases e : listed.val = []
    · simpa [picked,e,is] using low
    · rw [is,ite_eq_right e] at low
      rw [picked,ite_eq_right e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem low]
      exact (all.resolve_left e).1 _ (List.getElem_mem low)
  have turn : ∀ (n : Nat) (h : Shdr), sections.val[n]? = some h → h.sh_flags.val &&& 128 ≠ 0 → ∃ k < hi.val, picked listed k = n := by
    intro n h at_ linked
    by_cases e : listed.val = []
    · exact ⟨n,by rw [is,ite_eq_left e]; exact (List.getElem?_eq_some_iff.mp at_).1,by simp [picked,e]⟩
    · obtain ⟨x,mem,rfl⟩ := List.mem_map.mp ((all.resolve_left e).2 n h at_ linked)
      obtain ⟨k,low,rfl⟩ := List.mem_iff_getElem.mp mem
      exact ⟨k,by rw [is,ite_eq_right e]; exact low,by
        rw [picked,ite_eq_right e,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem low]; rfl⟩
  obtain ⟨mask0,dropped0,waiting,run0,walked0,real,waits⟩ := pass listed sections classes mask.val hi inside (by intro e; rw [is,ite_eq_right e]) hi.val
    0#usize mask dropped (alloc.vec.Vec.new _) (by simp) (by simp) (by simp) ⟨size,fun _ => .lost,fun _ => id,fun _ _ _ _ => id,fits⟩ (by simp) (by simp)
  have listed_ : ∀ (mask1 : Slice Bool) dropped1, Walked sections mask.val mask1 dropped1 → (∀ n : Nat, mask0.val[n]? = some true → mask1.val[n]? = some true) →
      ∀ n o, Stays sections.val mask1.val n o → ∃ p ∈ waiting.val, p.1.val = o ∧ p.2.val = n := by
    intro mask1 dropped1 walked since n o ⟨follows,off,gone⟩
    obtain ⟨h,at_,linked,_⟩ := id follows
    obtain ⟨k,low,rfl⟩ := turn n h at_ linked
    have off0 : mask0.val[picked listed k]? = some false := by
      have low : picked listed k < mask0.val.length := by rw [walked0.size]; exact (List.getElem?_eq_some_iff.mp at_).1
      cases m : mask0.val[picked listed k]? with
      | none => rw [List.getElem?_eq_none_iff] at m; omega
      | some b =>
        cases b with
        | false => rfl
        | true => rw [since _ m] at off; simp at off
    refine (waits k low o follows off0).resolve_right fun ⟨stays,plain⟩ => stays ?_
    have low : o < sections.val.length := by rw [← walked.size]; exact (List.getElem?_eq_some_iff.mp gone).1
    exact walked0.more _ (walked.plain o _ (List.getElem?_eq_getElem low) (plain _ (List.getElem?_eq_getElem low)) gone)
  obtain ⟨mask',dropped',run,walked,none_⟩ : ∃ mask' dropped', (do
      let b1 ← alloc.vec.Vec.is_empty waiting
      if b1 then ok (mask0,dropped0)
      else do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut waiting)
        let s1 ← core.slice.Slice.sort_unstable (Pair.Insts.CoreCmpOrd core.cmp.OrdUsize core.cmp.OrdUsize) s
        let waiting1 := deref_mut_back s1
        let s2 := alloc.vec.Vec.deref waiting1
        let i ← core.slice.Slice.iter s2
        let m ← core.iter.traits.iterator.Iterator.map.default (core.iter.traits.iterator.IteratorSliceIter (Std.Usize × Std.Usize))
          drop_followers.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizeUsize i ()
        let f ← core.iter.traits.iterator.Iterator.filter.default (core.iter.traits.iterator.IteratorMap (core.iter.traits.iterator.IteratorSliceIter (Std.Usize × Std.Usize))
          drop_followers.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizeUsize)
          drop_followers.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6UsizeBool m mask0
        let lost ← core.iter.traits.iterator.Iterator.collect.default (core.iter.traits.iterator.IteratorFilter (core.iter.traits.iterator.IteratorMap
          (core.iter.traits.iterator.IteratorSliceIter (Std.Usize × Std.Usize)) drop_followers.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizeUsize)
          drop_followers.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6UsizeBool) (core.iter.traits.collect.FromIteratorVec Std.Usize) f
        let lost1 ← alloc.vec.Vec.dedup core.cmp.PartialEqUsize lost
        drop_followers_loop1 lost1 sections classes mask0 dropped0 waiting1 : Result (Slice Bool × Option Std.U64)) = ok (mask',dropped') ∧
      Walked sections mask.val mask' dropped' ∧ ∀ n o, ¬Stays sections.val mask'.val n o := by
    by_cases nothing : waiting.val = []
    · refine ⟨mask0,dropped0,by simp [alloc.vec.Vec.is_empty,nothing],walked0,fun n o stays => ?_⟩
      obtain ⟨p,mem,_⟩ := listed_ mask0 dropped0 walked0 (fun _ => id) n o stays
      rw [nothing] at mem; cases mem
    obtain ⟨out,sort,perm,order⟩ := wait_order (alloc.vec.Vec.deref waiting)
    have perm : out.val.Perm waiting.val := by simpa [alloc.vec.Vec.deref] using perm
    let waiting1 : alloc.vec.Vec Wait := (alloc.vec.Vec.deref_mut waiting).2 out
    have is1 : waiting1.val = out.val := rfl
    have low : ∀ p ∈ out.val, p.1.val < mask0.val.length := fun p mem => by rw [walked0.size]; exact (real p (perm.mem_iff.mp mem)).2
    let key : Std.Usize → Bool := fun i => mask0.val.getD i.val false
    have run1 := ((core.iter.traits.iterator.Iterator.Yields.ofSlice (alloc.vec.Vec.deref waiting1) 0).map
      drop_followers.closure_2.Insts.CoreOpsFunctionFnMutTupleShared5PairUsizeUsizeUsize () Prod.fst (fun _ _ => rfl)).filter
      drop_followers.closure_3.Insts.CoreOpsFunctionFnMutTupleShared6UsizeBool mask0 key (by
        intro i mem
        obtain ⟨p,mp,rfl⟩ := List.mem_map.mp mem
        have inside := low p (by simpa [alloc.vec.Vec.deref,is1] using mp)
        obtain ⟨m,read,eqm⟩ := Straight.result (Slice.index_usize_spec mask0 p.1 inside)
        change (do let b ← Slice.index_usize mask0 p.1; ok (b,mask0)) = _
        rw [read]
        simp [key,eqm,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem inside])
    have list_ : ((((alloc.vec.Vec.deref waiting1).val.drop 0).map Prod.fst).filter key) = (out.val.map Prod.fst).filter key := by simp [alloc.vec.Vec.deref,is1]
    rw [list_] at run1
    obtain ⟨lost,collected,lost_⟩ := run1.collect (((List.length_filter_le _ _).trans (by simp)).trans out.property)
    have ascending : lost.val.Pairwise fun a b => a.val ≤ b.val := by
      rw [lost_]; exact List.Pairwise.filter key ((List.pairwise_map (R := fun a b : Std.Usize => a.val ≤ b.val)).mpr order)
    have : Std.Antisymm fun a b : Std.Usize => a.val ≤ b.val := ⟨fun a b x y => UScalar.eq_of_val_eq (Nat.le_antisymm x y)⟩
    obtain ⟨lost1,dedup,lost1_⟩ := Straight.result (alloc.vec.Vec.dedup_sorted core.cmp.PartialEqUsize (fun a b => by simp) (fun a b => a.val ≤ b.val) lost ascending)
    have gone : ∀ o ∈ lost1.val, mask0.val[o.val]? = some true := by
      intro o mem
      rw [lost1_,List.mem_dedup,lost_] at mem
      have yes := (List.mem_filter.mp mem).2
      simp only [key,List.getD_eq_getElem?_getD] at yes
      cases m : mask0.val[o.val]? with
      | none => rw [m] at yes; simp at yes
      | some b => rw [m] at yes; simpa using yes
    have few : lost1.val.length + mask0.val.count false ≤ sections.val.length := by
      have := few_lost mask0.val (lost1.val.map UScalar.val) (by
        rw [lost1_]; exact (List.nodup_dedup _).map (fun a b e => UScalar.eq_of_val_eq e)) (by
        intro n mem; obtain ⟨o,m,rfl⟩ := List.mem_map.mp mem; exact gone o m)
      rw [List.length_map,walked0.size] at this; exact this
    obtain ⟨mask',dropped',run,rest⟩ := owners classes (waiting := waiting1) (by rw [is1]; exact order)
      (fun p mem => (real p (perm.mem_iff.mp (is1 ▸ mem))).1)
      (fun mask1 dropped1 walked since n o stays => by
        obtain ⟨p,mem,rest⟩ := listed_ mask1 dropped1 walked since n o stays
        exact ⟨p,by rw [is1]; exact perm.mem_iff.mpr mem,rest⟩) _ mask0 dropped0 lost1 rfl ⟨walked0,fun _ => id,gone,few⟩ (by
      intro n o stays
      obtain ⟨p,mem,rfl,_⟩ := listed_ mask0 dropped0 walked0 (fun _ => id) n o stays
      refine ⟨p.1,?_,rfl⟩
      rw [lost1_,List.mem_dedup,lost_]
      exact List.mem_filter.mpr ⟨List.mem_map_of_mem (perm.mem_iff.mpr mem),by simp [key,List.getD_eq_getElem?_getD,stays.2.2]⟩)
    refine ⟨mask',dropped',?_,rest⟩
    have full : alloc.vec.Vec.is_empty waiting = ok false := by simp [alloc.vec.Vec.is_empty,nothing]
    rw [deref_slice] at sort
    simp only [full,bind_ok,Bool.false_eq_true,ite_false,lift,alloc.vec.Vec.deref_mut,uncurry]
    erw [sort]
    simp only [bind_ok,core.slice.Slice.iter,core.iter.traits.iterator.Iterator.map.default,core.iter.traits.iterator.Iterator.filter.default]
    erw [collected]
    simp only [bind_ok]
    erw [dedup]
    simp only [bind_ok]
    exact run
  have empty : core.slice.Slice.is_empty listed = ok (decide (listed.val = [])) := by
    cases e : listed.val <;> simp [core.slice.Slice.is_empty,e]
  refine ⟨mask',dropped',?_,walked.size.trans size.symm,fun n => ⟨walked.goes n,fun goes => ?_⟩⟩
  · rw [drop_followers,empty,bind_ok]
    simp only [decide_eq_true_eq]
    erw [count]
    rw [bind_ok]
    erw [run0]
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
        | false => exact absurd ⟨⟨h,at_,linked,named,rfl⟩,now,gone⟩ (none_ n _)

#print axioms followers_exact
end bald_resolve_comdat
