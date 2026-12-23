import KeptText

/-! The hint of a text section agrees with its output. -/
open Aeneas Aeneas.Std Result
open bald_section_hints
namespace KeptText
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem sized (s : Slice Std.U8) (k : Std.Usize) : (Slice.len s = k) = (s.val.length = k.val) := by
  refine propext ⟨fun h => ?_,fun h => UScalar.eq_of_val_eq ?_⟩
  · rw [← h]; simp [Slice.length]
  · rw [← h]; simp [Slice.length]

theorem mismatch (s p : Slice Std.U8) (k : Std.Usize) (hs : s.val.length = k.val) (hp : p.val.length = k.val) :
    core.intrinsics.slice_prefix_mismatch s p k = ok (if s.val = p.val then 0#i32 else 1#i32) := by
  unfold core.intrinsics.slice_prefix_mismatch
  have c : k.val ≤ s.length ∧ k.val ≤ p.length := ⟨by simp only [Slice.length]; omega,by simp only [Slice.length]; omega⟩
  rw [ite_eq_left c,← hs,List.take_length,hs,← hp,List.take_length]

private theorem hit (s p : Slice Std.U8) (k : Std.Usize) (hs : s.val.length = k.val) (e : s.val = p.val) :
    core.intrinsics.slice_prefix_mismatch s p k = ok 0#i32 := by
  rw [mismatch s p k hs (by rw [← e]; exact hs),ite_eq_left e]

private theorem miss (s p : Slice Std.U8) (k : Std.Usize) (hs : s.val.length = k.val) (hp : p.val.length = k.val) (e : s.val ≠ p.val) :
    core.intrinsics.slice_prefix_mismatch s p k = ok 1#i32 := by
  rw [mismatch s p k hs hp,ite_eq_right e]

theorem add (a b c : Std.U32) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨x,run,val⟩ := Straight.result (U32.add_spec (x := a) (y := b) (by rw [h]; scalar_tac))
  rw [run]; exact congrArg ok (UScalar.eq_of_val_eq (val.trans h))

theorem code_text (s : Slice Std.U8) (h : s.val = text) : bald_section_hints.code s = ok (some 1#u32) := by
  unfold bald_section_hints.code
  have l : s.val.length = 5 := by rw [h]; rfl
  simp only [sized,l,lift,bind_ok,bind_tc_ok]
  rw [ite_eq_left (show 5 = (5#usize).val from rfl),hit _ _ _ l (by rw [h]; rfl)]
  simp only [bind_ok,bind_tc_ok]
  first
  | show (do let i ← (1#u32 + 0#u32 : Result Std.U32); ok (some i)) = _
    rw [add 1#u32 0#u32 1#u32 rfl,bind_tc_ok]
  | show ok (some (Std.U32.wrapping_add 1#u32 0#u32)) = _
    rfl

theorem code_large (s : Slice Std.U8) (h : s.val = large) : bald_section_hints.code s = ok (some 9#u32) := by
  unfold bald_section_hints.code
  have l : s.val.length = 6 := by rw [h]; rfl
  simp only [sized,l,lift,bind_ok,bind_tc_ok]
  rw [ite_eq_right (show ¬ 6 = (5#usize).val by simp),ite_eq_right (show ¬ 6 = (7#usize).val by simp),
    ite_eq_right (show ¬ 6 = (4#usize).val by simp),ite_eq_right (show ¬ 6 = (12#usize).val by simp),
    ite_eq_left (show 6 = (6#usize).val from rfl),miss _ _ _ l rfl (by rw [h]; decide),hit _ _ _ l (by rw [h]; rfl)]
  simp only [bind_ok,bind_tc_ok]
  first
  | show (do let i ← (1#u32 + 8#u32 : Result Std.U32); ok (some i)) = _
    rw [add 1#u32 8#u32 9#u32 rfl,bind_tc_ok]
  | show ok (some (Std.U32.wrapping_add 1#u32 8#u32)) = _
    rfl

/-- No kept part has a place among the hinted names. -/
theorem code_kept (s : Slice Std.U8) (base c : Bytes) (hb : base = text ∨ base = large) (hc : c ∈ stems) (h : s.val = spell base (some c)) :
    bald_section_hints.code s = ok none := by
  simp only [stems,List.mem_cons,List.not_mem_nil,or_false] at hc
  unfold bald_section_hints.code
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    have l := congrArg List.length h
    simp only [spell,text,large,hot,unknown,unlikely,startup,exit,splitted,List.cons_append,List.nil_append,List.length_cons,List.length_nil,Nat.zero_add,Nat.reduceAdd] at h l
    simp [sized,l,lift]
    try (repeat rw [miss _ _ _ l rfl (by rw [h]; decide)]; simp only [bind_ok,bind_tc_ok])
  all_goals rfl

private theorem bit64 (i : Std.I32) (r : Std.U64) (hi : 0 ≤ i.val ∧ i.toNat < 64) (h : (1#64) <<< i.toNat = r.bv) : (1#u64 : Std.U64) <<< i = ok r := by
  rw [Straight.shl (t := .U64) 1#u64 i hi]
  exact congrArg ok (congrArg UScalar.mk h)

private theorem bit32 (i : Std.I32) (r : Std.U32) (hi : 0 ≤ i.val ∧ i.toNat < 32) (h : (1#32) <<< i.toNat = r.bv) : (1#u32 : Std.U32) <<< i = ok r := by
  rw [Straight.shl (t := .U32) 1#u32 i hi]
  exact congrArg ok (congrArg UScalar.mk h)

theorem shf_write : bald_elf_types.SHF_WRITE = ok 1#u64 := by unfold bald_elf_types.SHF_WRITE; exact bit64 _ _ (by decide) (by decide)
theorem shf_alloc : bald_elf_types.SHF_ALLOC = ok 2#u64 := by unfold bald_elf_types.SHF_ALLOC; exact bit64 _ _ (by decide) (by decide)
theorem shf_exec : bald_elf_types.SHF_EXECINSTR = ok 4#u64 := by unfold bald_elf_types.SHF_EXECINSTR; exact bit64 _ _ (by decide) (by decide)
theorem shf_merge : bald_elf_types.SHF_MERGE = ok 16#u64 := by unfold bald_elf_types.SHF_MERGE; exact bit64 _ _ (by decide) (by decide)
theorem shf_link : bald_elf_types.SHF_LINK_ORDER = ok 128#u64 := by unfold bald_elf_types.SHF_LINK_ORDER; exact bit64 _ _ (by decide) (by decide)
theorem shf_tls : bald_elf_types.SHF_TLS = ok 1024#u64 := by unfold bald_elf_types.SHF_TLS; exact bit64 _ _ (by decide) (by decide)
theorem shf_compressed : bald_elf_types.SHF_COMPRESSED = ok 2048#u64 := by unfold bald_elf_types.SHF_COMPRESSED; exact bit64 _ _ (by decide) (by decide)
theorem alloc_bit : bald_section_hints.ALLOC = ok 2147483648#u32 := by unfold bald_section_hints.ALLOC; exact bit32 _ _ (by decide) (by decide)
theorem tls_bit : bald_section_hints.TLS = ok 1073741824#u32 := by unfold bald_section_hints.TLS; exact bit32 _ _ (by decide) (by decide)

/-- A name's place, with the top bit for an allocated section and the next for a TLS one. -/
def word (place : Std.U32) (flags : Std.U64) : Std.U32 :=
  (place ||| (if flags &&& 2#u64 ≠ 0#u64 then 2147483648#u32 else 0#u32)) ||| (if flags &&& 1024#u64 ≠ 0#u64 then 1073741824#u32 else 0#u32)

theorem coded (r : Slice Std.U8) (b : Bytes × Std.U32) (m : b ∈ bases) (keep : Bool) (tail : Option Bytes) (h : r.val = output b.1 keep tail) :
    ∃ o, bald_section_hints.code r = ok o ∧ (o = none ∨ (r.val = b.1 ∧ o = some b.2)) := by
  have base : r.val = b.1 → ∃ o, bald_section_hints.code r = ok o ∧ (o = none ∨ (r.val = b.1 ∧ o = some b.2)) := by
    intro e
    simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact ⟨_,code_text r e,.inr ⟨e,rfl⟩⟩
    · exact ⟨_,code_large r e,.inr ⟨e,rfl⟩⟩
  unfold output at h
  cases k : (if keep then kept tail else none) with
  | none => rw [k] at h; exact base h
  | some c =>
    rw [k] at h
    have member : c ∈ stems := by
      cases keep with
      | false => simp at k
      | true =>
        cases tail with
        | none => simp [kept] at k
        | some t =>
          simp only [ite_true,kept,Option.bind_some] at k
          split at k
          · rename_i w; rw [← Option.some.inj k]; exact w
          · cases k
    refine ⟨none,code_kept r b.1 c ?_ member h,.inl rfl⟩
    simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl

private theorem flagged (c : Std.U32) (f : Std.U64) :
    (do
      let a ← if (f &&& 2#u64 != 0#u64) = true then ok 2147483648#u32 else ok 0#u32
      let t ← if (f &&& 1024#u64 != 0#u64) = true then ok 1073741824#u32 else ok 0#u32
      ok (c ||| a ||| t)) = (ok (word c f) : Result Std.U32) := by
  unfold word
  by_cases x : f &&& 2#u64 = 0#u64 <;> by_cases y : f &&& 1024#u64 = 0#u64 <;>
    simp only [x,y,bne_self_eq_false,bne_iff_ne,ne_eq,not_true_eq_false,not_false_eq_true,Bool.false_eq_true,ite_true,ite_false,bind_ok,bind_tc_ok]

private theorem differs (a b : Slice Std.U8) :
    core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) a b = ok (!decide (a.val = b.val)) := by
  simp only [core.cmp.impls.PartialEqShared.ne,Slice.Insts.CoreCmpPartialEqSlice,core.cmp.PartialEq.ne.default,slices,bind_ok,bind_tc_ok]
  cases decide (a.val = b.val) <;> rfl

theorem general (shdr : bald_elf_abi.Shdr) (s : Slice Std.U8) (machine : Std.U16) (obj : Str) (keep : Bool)
    (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (h : s.val = spell b.1 tail) :
    ∃ w, general_hint shdr s machine obj keep = ok w ∧ (w = 0#u32 ∨ (output b.1 keep tail = b.1 ∧ w = word b.2 shdr.sh_flags)) := by
  obtain ⟨r,run,val⟩ := orphan obj s b m tail keep h
  obtain ⟨c,o,cs⟩ := opened s b m tail h
  obtain ⟨k,krun,kval⟩ := coded r b m keep tail val
  rw [val] at kval
  have one : (1#usize).val = 1 := rfl
  have c1 : c ≠ 115#u8 := by rcases cs with rfl | rfl <;> decide
  have low : ∀ p : Bytes, (∃ x, p[1]? = some x ∧ x ≠ 116#u8 ∧ x ≠ 108#u8) → 2 ≤ p.length → p.isPrefixOf s.val = false := by
    rintro p ⟨x,e,n1,n2⟩ l
    refine o.plain p ?_ l
    rw [e]; intro q
    rcases cs with rfl | rfl
    · exact n1 (Option.some.inj q)
    · exact n2 (Option.some.inj q)
  have zero : ∀ p : Std.U32 → Prop, ∃ w, (ok 0#u32 : Result Std.U32) = ok w ∧ (w = 0#u32 ∨ p w) := fun _ => ⟨_,rfl,.inl rfl⟩
  have debug : (Array.make 7#usize [46#u8,122#u8,100#u8,101#u8,98#u8,117#u8,103#u8]).to_slice.val.isPrefixOf s.val = false := low _ ⟨122#u8,rfl,by decide,by decide⟩ (by decide)
  have gnu : (Array.make 5#usize [46#u8,103#u8,110#u8,117#u8,46#u8]).to_slice.val.isPrefixOf s.val = false := low _ ⟨103#u8,rfl,by decide,by decide⟩ (by decide)
  have frame : bald_layout_bin_names.is_eh_frame_section s = ok false := by
    have p : (Array.make 10#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8,46#u8]).to_slice.val.isPrefixOf s.val = false := low _ ⟨101#u8,rfl,by decide,by decide⟩ (by decide)
    have q : ¬ s.val = (Array.make 9#usize [46#u8,101#u8,104#u8,95#u8,102#u8,114#u8,97#u8,109#u8,101#u8]).val := by
      intro e
      have two := o.second
      rw [e] at two
      have := Option.some.inj (show some 101#u8 = some c from two)
      rcases cs with rfl | rfl <;> exact absurd this (by decide)
    unfold bald_layout_bin_names.is_eh_frame_section bald_input_types.is_eh_frame_section
    rw [arrays]
    simp only [q,decide_false,Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok,lift,starts,p]
  unfold general_hint
  simp only [shf_merge,shf_link,shf_compressed,shf_alloc,shf_tls,alloc_bit,tls_bit,lift,bind_ok,bind_tc_ok,byte,one,o.second,options,
    Option.some.injEq,c1,decide_false,Bool.false_eq_true,ite_false,starts,debug,gnu,frame,run,krun]
  split
  · exact zero _
  · have last : ∃ w, (match k with
        | none => ok 0#u32
        | some place => do
          let a ← if (shdr.sh_flags &&& 2#u64 != 0#u64) = true then ok 2147483648#u32 else ok 0#u32
          let t ← if (shdr.sh_flags &&& 1024#u64 != 0#u64) = true then ok 1073741824#u32 else ok 0#u32
          ok (place ||| a ||| t)) = ok w ∧ (w = 0#u32 ∨ (output b.1 keep tail = b.1 ∧ w = word b.2 shdr.sh_flags)) := by
      rcases kval with rfl | ⟨e,rfl⟩
      · exact zero _
      · exact ⟨_,flagged _ _,.inr ⟨e,rfl⟩⟩
    have whole : ∀ q : Bool, ∃ w, (if q = true then ok 0#u32 else if (shdr.sh_flags &&& 2#u64 != 0#u64) = true then
          (match k with
            | none => ok 0#u32
            | some place => do
              let a ← if (shdr.sh_flags &&& 2#u64 != 0#u64) = true then ok 2147483648#u32 else ok 0#u32
              let t ← if (shdr.sh_flags &&& 1024#u64 != 0#u64) = true then ok 1073741824#u32 else ok 0#u32
              ok (place ||| a ||| t))
        else do
          let d ← core.cmp.impls.PartialEqShared.ne (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) r s
          if d = true then ok 0#u32 else
            (match k with
            | none => ok 0#u32
            | some place => do
              let a ← if (shdr.sh_flags &&& 2#u64 != 0#u64) = true then ok 2147483648#u32 else ok 0#u32
              let t ← if (shdr.sh_flags &&& 1024#u64 != 0#u64) = true then ok 1073741824#u32 else ok 0#u32
              ok (place ||| a ||| t))) = ok w ∧ (w = 0#u32 ∨ (output b.1 keep tail = b.1 ∧ w = word b.2 shdr.sh_flags)) := by
      intro q
      rw [differs]
      split
      · exact zero _
      · cases z : (shdr.sh_flags &&& 2#u64 != 0#u64) with
        | true => simp only [z,ite_true] at last ⊢; exact last
        | false =>
          simp only [z,bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false] at last ⊢
          split
          · exact zero _
          · exact last
    split
    · simp only [bind_ok,bind_tc_ok,ite_true]; exact whole _
    · simp only [bind_ok,bind_tc_ok,ite_true]; exact whole _
    · simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false]; exact zero _

private theorem call (s p : Slice Std.U8) :
    plain_hint.closure.Insts.CoreOpsFunctionFnTupleShared3SliceU8Bool.call s p = ok (under p.val s.val) := by
  unfold plain_hint.closure.Insts.CoreOpsFunctionFnTupleShared3SliceU8Bool.call
  have len : (Slice.len p).val = p.val.length := by simp [Slice.length]
  rw [starts,under_eq]
  cases p.val.isPrefixOf s.val with
  | false => simp only [bind_ok,bind_tc_ok,Bool.false_eq_true,ite_false,Bool.false_and]
  | true =>
    simp only [ite_true,byte,len,bind_ok,bind_tc_ok,Bool.true_and]
    cases s.val[p.val.length]? <;> rfl

private theorem no_tls (f : Std.U64) (h : f &&& ~~~ (2#u64 ||| 1#u64 ||| 4#u64) = 0#u64) : f &&& 1024#u64 = 0#u64 := by
  have e : (1024#u64 : Std.U64) = ~~~ (2#u64 ||| 1#u64 ||| 4#u64) &&& 1024#u64 := by decide
  rw [e]
  have a : f &&& (~~~ (2#u64 ||| 1#u64 ||| 4#u64) &&& 1024#u64) = (f &&& ~~~ (2#u64 ||| 1#u64 ||| 4#u64)) &&& 1024#u64 :=
    congrArg UScalar.mk (BitVec.and_assoc _ _ _).symm
  rw [a,h]; decide

private theorem asked (s : Slice Std.U8) (tail : Option Bytes) (h : s.val = spell text tail) :
    ∃ rest, core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize) core.cmp.PartialEqU8 s
        (Array.make 6#usize [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8]) = ok rest ∧
      core.option.Option.is_some_and plain_hint.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool rest () = ok (kept tail).isSome := by
  cases tail with
  | none => exact ⟨none,unstripped _ _ (by rw [h]; decide),rfl⟩
  | some r =>
    obtain ⟨rest,run,val⟩ := stripped s (Array.make 6#usize [46#u8,116#u8,101#u8,120#u8,116#u8,46#u8]) r (by rw [h]; rfl)
    refine ⟨some rest,run,?_⟩
    simp only [core.option.Option.is_some_and,plain_hint.closure_1.Insts.CoreOpsFunctionFnOnceTupleShared2SliceU8Bool.call_once,group_exact,val,bind_ok,bind_tc_ok]
    by_cases m : part r ∈ stems
    · simp [kept,m,group_kept _ m]
    · simp [kept,m,group_zero _ m]

theorem plain (shdr : bald_elf_abi.Shdr) (s : Slice Std.U8) (machine : Std.U16) (keep : Bool)
    (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (h : s.val = spell b.1 tail) :
    ∃ q, plain_hint shdr s machine keep = ok q ∧ (q = none ∨ (output b.1 keep tail = b.1 ∧ q = some (word b.2 shdr.sh_flags))) := by
  have none_ : ∀ p : Option Std.U32 → Prop, ∃ q, (ok none : Result (Option Std.U32)) = ok q ∧ (q = none ∨ p q) := fun _ => ⟨_,rfl,.inl rfl⟩
  have one : (1#usize).val = 1 := rfl
  unfold plain_hint
  simp only [shf_write,shf_alloc,shf_exec,alloc_bit,lift,bind_ok,bind_tc_ok,byte,one,call]
  split
  · exact none_ _
  split
  · exact none_ _
  rename_i live
  split
  · exact none_ _
  rename_i few
  have two : word 1#u32 shdr.sh_flags = 1#u32 ||| 2147483648#u32 := by
    have q : shdr.sh_flags &&& ~~~ (2#u64 ||| 1#u64 ||| 4#u64) = 0#u64 := by simpa only [bne_iff_ne,ne_eq,Classical.not_not] using few
    unfold word
    rw [ite_eq_left live,ite_eq_right (fun n => n (no_tls _ q))]
    decide
  simp only [bases,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · obtain ⟨t,e⟩ := spelled text _ _ _ rfl tail
    have o := opens s _ _ t (h.trans e)
    have it : (Array.make 5#usize [46#u8,116#u8,101#u8,120#u8,116#u8]).to_slice.val = text := rfl
    have fits : under text s.val = true := by rw [h]; exact spell_under _ _
    rw [o.second]
    split
    · change ∃ q, (if under _ _ = true then _ else ok none) = ok q ∧ _
      have plus := add 1#u32 0#u32 1#u32 rfl
      have wrap : Std.U32.wrapping_add 1#u32 0#u32 = 1#u32 := by decide
      obtain ⟨rest,run,asked⟩ := asked s tail h
      simp only [it,fits,ite_true,run,bind_ok,bind_tc_ok,asked,plus,wrap]
      cases keep with
      | false =>
        simp only [Bool.false_eq_true,ite_false]
        exact ⟨_,rfl,.inr ⟨rfl,by rw [two]⟩⟩
      | true =>
        simp only [ite_true]
        cases k : kept tail with
        | some c => exact none_ _
        | none =>
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false]
          exact ⟨_,rfl,.inr ⟨by simp only [output,ite_true,k,spell],by rw [two]⟩⟩
    · exact none_ _
    · exact none_ _
  · obtain ⟨t,e⟩ := spelled large _ _ _ rfl tail
    have o := opens s _ _ t (h.trans e)
    rw [o.second]
    split
    · exact none_ _
    · exact none_ _
    · exact none_ _

/-- For the same names, with any header, a hint always exists. It is either absent, or
it says the base, which is then the output, with the allocation and TLS bits of the section. -/
theorem hint_exact (shdr : bald_elf_abi.Shdr) (s : Slice Std.U8) (machine : Std.U16) (obj : Str) (keep : Bool)
    (b : Bytes × Std.U32) (m : b ∈ bases) (tail : Option Bytes) (h : s.val = spell b.1 tail) :
    ∃ w, hint shdr s machine obj keep = ok w ∧ (w = 0#u32 ∨ (output b.1 keep tail = b.1 ∧ w = word b.2 shdr.sh_flags)) := by
  obtain ⟨q,run,val⟩ := plain shdr s machine keep b m tail h
  unfold hint
  rw [run]
  rcases val with rfl | ⟨e,rfl⟩
  · simp only [bind_ok,bind_tc_ok]; exact general shdr s machine obj keep b m tail h
  · simp only [bind_ok,bind_tc_ok]; exact ⟨_,rfl,.inr ⟨e,rfl⟩⟩
#print axioms hint_exact

end KeptText
