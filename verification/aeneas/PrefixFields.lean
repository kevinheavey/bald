import LtoControl
import Straight
import CliText

/-! Native plugin options: a prefix replacement takes the complete three fields of the record after it,
and only a nonempty third field asks for a module list. -/
open Aeneas Aeneas.Std Result
open core.str.pattern CliText
namespace bald_lto_control
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
attribute [local implicit_reducible] Str

/-- What follows a literal at the start of a word. -/
def after (word literal : Str) : Option Str :=
  if bytes literal <+: bytes word then some (Str.dropBytes word (bytes literal).length) else none

def named : Str := toStr "thinlto-prefix-replace"
def replace : Str := toStr "thinlto-prefix-replace="
def companion : Str := toStr "bald-thinlto-native-prefix="

/-- An ordinary option, cut at its first equals sign. -/
def plain (w : Str) : native.LinkerOption :=
  let size := ((bytes w).takeWhile (· != 61#u8)).length
  if 61#u8 ∈ bytes w then ⟨w,Str.takeBytes w size,some (Str.dropBytes w (size + 1))⟩ else ⟨w,w,none⟩

def decode : List Str → List native.LinkerOption
  | [] => []
  | [w] => [match after w replace with | some gold => ⟨w,named,some gold⟩ | none => plain w]
  | w :: next :: rest =>
    match after w replace with
    | none => plain w :: decode (next :: rest)
    | some gold =>
      match after next companion with
      | some fields => ⟨w,named,some fields⟩ :: decode rest
      | none => ⟨w,named,some gold⟩ :: decode (next :: rest)

theorem strip (w l : Str) : core.str.Str.strip_prefix PatternStr w l = ok (after w l) := by
  simp only [core.str.Str.strip_prefix,after,width,List.find?_cons,List.find?_nil]
  by_cases h : bytes l <+: bytes w
  · have t : (Slice.val l).isPrefixOf (Slice.val w) = true := List.isPrefixOf_iff_prefix.mpr h
    simp [t,h,bytes]
  · have t : (Slice.val l).isPrefixOf (Slice.val w) = false := by
      rw [Bool.eq_false_iff]; exact fun c => h (List.isPrefixOf_iff_prefix.mp c)
    simp [t,h,bytes]

theorem cut (w : Str) : core.str.Str.split_once PatternChar w '=' =
    ok (if 61#u8 ∈ bytes w then some (Str.takeBytes w ((bytes w).takeWhile (· != 61#u8)).length,
      Str.dropBytes w (((bytes w).takeWhile (· != 61#u8)).length + 1)) else none) := by
  have eq : character '=' = [61#u8] := by decide +kernel
  obtain ⟨p,h,spec⟩ := CliText.split w '=' 61#u8 eq
  rw [h]
  unfold partition at spec
  split
  · rename_i found
    simp only [found,ite_true] at spec
    cases p with
    | none => contradiction
    | some pair =>
      rcases pair with ⟨l,r⟩
      have h := Prod.mk.inj (Option.some.inj spec)
      have joined : (bytes w).takeWhile (· != 61#u8) ++ (bytes w).dropWhile (· != 61#u8) = bytes w := List.takeWhile_append_dropWhile
      have left := congrArg (List.take ((bytes w).takeWhile (· != 61#u8)).length) joined
      have rest := congrArg (List.drop (((bytes w).takeWhile (· != 61#u8)).length+1)) joined
      rw [List.take_left] at left
      rw [List.drop_length_add_append] at rest
      congr 3
      · rw [same,h.1]; simpa [Str.takeBytes,bytes] using left
      · rw [same,h.2]; simpa [Str.dropBytes,bytes] using rest
  · rename_i absent
    simp [absent] at spec
    rw [spec]

/-- Of Bald's controls, only the companion record parses as a native prefix. -/
theorem parse (w : Str) : ∃ c, Control.parse w = ok c ∧
    match after w companion with
    | some fields => c = some (.NativePrefix fields)
    | none => ∀ fields, c ≠ some (.NativePrefix fields) := by
  have other (s : Str) (h : after s companion = none) (e : w = s) : after w companion = none := e ▸ h
  have is : NATIVE_PREFIX = companion := by unfold NATIVE_PREFIX; rfl
  cases found : after w companion with
  | some fields =>
    have pre : bytes companion <+: bytes w := by
      unfold after at found; by_contra no; simp [no] at found
    have bald : core.str.Str.starts_with PatternStr w (toStr "bald-") = ok true := by
      rw [starts]
      have : bytes (toStr "bald-") <+: bytes companion := by decide +kernel
      rw [List.isPrefixOf_iff_prefix.mpr (this.trans pre)]
    have n1 : w ≠ toStr "bald-lld-emit-asm" := fun e => by simp [other _ (by decide +kernel) e] at found
    have n2 : w ≠ toStr "bald-lld-emit-llvm" := fun e => by simp [other _ (by decide +kernel) e] at found
    have n3 : w ≠ toStr "bald-thinlto-emit-index-files" := fun e => by simp [other _ (by decide +kernel) e] at found
    have n4 : w ≠ toStr "bald-lld-section-policy" := fun e => by simp [other _ (by decide +kernel) e] at found
    refine ⟨_,?_,rfl⟩
    unfold Control.parse
    simp [bald,core.str.traits.PartialEqStr.eq,n1,n2,n3,n4,strip,is,found]
  | none =>
    unfold Control.parse
    rw [starts]
    refine Exists.imp (fun c (h : _ = ok c ∧ _) => ⟨(Straight.pass rfl _).trans h.1,h.2⟩) ?_
    simp only [core.str.traits.PartialEqStr.eq,strip,is,found,bind_ok]
    split
    · split; · exact ⟨_,rfl,by simp⟩
      split; · exact ⟨_,rfl,by simp⟩
      split; · exact ⟨_,rfl,by simp⟩
      split; · exact ⟨_,rfl,by simp⟩
      cases after w UNIFIED_LTO with
      | some mode =>
        simp only [LtoMode.parse,core.str.traits.PartialEqStr.eq,bind_ok]
        by_cases a : mode = toStr "full"
        · exact ⟨some (.UnifiedLto .Full),by simp [a,core.option.Try.branch],by simp⟩
        · by_cases b : mode = toStr "thin"
          · refine ⟨some (.UnifiedLto .Thin),?_,by simp⟩
            rw [decide_eq_false a,decide_eq_true b]
            simp only [ite_true,Bool.false_eq_true,ite_false,bind_ok,core.option.Try.branch]
          · refine ⟨none,?_,by simp⟩
            simp only [a,b,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false,bind_ok,core.option.Try.branch,
              core.option.FromResidual.from_residual]
      | none =>
        cases after w USED_SECTION with
        | some part => exact ⟨_,rfl,by simp⟩
        | none =>
          cases after w SAVE_TEMPS with
          | some stage => exact ⟨some (.SaveTemps stage),by simp [core.option.Try.branch],by simp⟩
          | none => exact ⟨none,by simp [core.option.Try.branch,core.option.FromResidual.from_residual],by simp⟩
    · exact ⟨_,rfl,by simp⟩

section Drain
variable {I : Type} (inst : core.iter.traits.iterator.Iterator I Str)

/-- The words that a peekable iterator still gives. -/
def Ready (p : core.iter.adapters.peekable.Peekable I Str) (words : List Str) : Prop :=
  match p.peeked with
  | none => inst.Yields p.iter words
  | some none => words = []
  | some (some w) => ∃ rest, words = w :: rest ∧ inst.Yields p.iter rest

theorem advance {p : core.iter.adapters.peekable.Peekable I Str} {words : List Str} (h : Ready inst p words) :
    ∃ q, core.iter.adapters.peekable.Peekable.next inst p = ok (words.head?,q) ∧
      (words ≠ [] → q.peeked = none ∧ inst.Yields q.iter words.tail) := by
  obtain ⟨i,o⟩ := p
  rcases o with _ | _ | w
  · cases h with
    | @nil _ t stop => exact ⟨⟨t,none⟩,by simp [core.iter.adapters.peekable.Peekable.next,show inst.next i = _ from stop],by simp⟩
    | @cons _ t _ _ step rest => exact ⟨⟨t,none⟩,by simp [core.iter.adapters.peekable.Peekable.next,show inst.next i = _ from step],fun _ => ⟨rfl,rest⟩⟩
  · obtain rfl : words = [] := h
    exact ⟨⟨i,none⟩,rfl,by simp⟩
  · obtain ⟨rest,rfl,y⟩ := h
    exact ⟨⟨i,none⟩,rfl,fun _ => ⟨rfl,y⟩⟩

theorem look {i : I} {words : List Str} (h : inst.Yields i words) :
    ∃ q, core.iter.adapters.peekable.Peekable.peek inst ⟨i,none⟩ = ok (words.head?,q) ∧ Ready inst q words := by
  cases h with
  | @nil _ t stop => exact ⟨⟨t,some none⟩,by simp [core.iter.adapters.peekable.Peekable.peek,stop],rfl⟩
  | @cons _ t x _ step rest => exact ⟨⟨t,some (some x)⟩,by simp [core.iter.adapters.peekable.Peekable.peek,step],_,rfl,rest⟩

/-- The options that at most `n` calls give. -/
def drain : Nat → core.iter.adapters.peekable.Peekable I Str → Result (List native.LinkerOption)
  | 0, _ => ok []
  | n + 1, p => do
    let (o,q) ← native.next_option inst p
    match o with
    | none => ok []
    | some x => do
      let xs ← drain n q
      ok (x :: xs)

theorem next_plain {p : core.iter.adapters.peekable.Peekable I Str} {w : Str} {rest : List Str}
    (h : Ready inst p (w :: rest)) (no : after w replace = none) :
    ∃ q, native.next_option inst p = ok (some (plain w),q) ∧ Ready inst q rest := by
  obtain ⟨q,run,left⟩ := advance inst h
  obtain ⟨fresh,y⟩ := left (by simp)
  refine ⟨q,?_,by simpa [Ready,fresh] using y⟩
  unfold native.next_option
  rw [run]
  have no : after w (toStr "thinlto-prefix-replace=") = none := no
  by_cases e : 61#u8 ∈ bytes w <;> simp [core.option.Try.branch,strip,no,cut,plain,e]

theorem next_gold {p : core.iter.adapters.peekable.Peekable I Str} {w gold : Str} {rest : List Str}
    (h : Ready inst p (w :: rest)) (yes : after w replace = some gold) :
    ∃ q, native.next_option inst p = ok (some ⟨w,named,some (((rest.head?).bind (after · companion)).getD gold)⟩,q) ∧
      Ready inst q (if ((rest.head?).bind (after · companion)).isSome then rest.tail else rest) := by
  obtain ⟨q,run,left⟩ := advance inst h
  obtain ⟨fresh,y⟩ := left (by simp)
  obtain ⟨i,o⟩ := q
  obtain rfl : o = none := fresh
  obtain ⟨r,seen,ready⟩ := look inst y
  have yes : after w (toStr "thinlto-prefix-replace=") = some gold := yes
  unfold native.next_option
  rw [run]
  cases rest with
  | nil =>
    refine ⟨r,?_,by simpa using ready⟩
    have seen : core.iter.adapters.peekable.Peekable.peek inst ⟨i,none⟩ = ok (none,r) := seen
    simp [core.option.Try.branch,strip,yes,seen,core.option.Option.copied,core.option.Option.and_then,named]
  | cons next rest =>
    have seen : core.iter.adapters.peekable.Peekable.peek inst ⟨i,none⟩ = ok (some next,r) := seen
    obtain ⟨c,parsed,is⟩ := parse next
    cases found : after next companion with
    | some fields =>
      rw [found] at is
      obtain rfl : c = some (.NativePrefix fields) := is
      obtain ⟨t,took,left⟩ := advance inst ready
      obtain ⟨fresh,z⟩ := left (by simp)
      refine ⟨t,?_,by simpa [found,Ready,fresh] using z⟩
      simp [core.option.Try.branch,strip,yes,seen,core.option.Option.copied,core.option.Option.and_then,
        P.Insts.CoreOpsFunctionFnOnceTupleSharedAStrOptionControl.call_once,parsed,took,found,named]
    | none =>
      rw [found] at is
      refine ⟨r,?_,by simpa [found] using ready⟩
      rcases c with _ | c
      · simp [core.option.Try.branch,strip,yes,seen,core.option.Option.copied,core.option.Option.and_then,
          P.Insts.CoreOpsFunctionFnOnceTupleSharedAStrOptionControl.call_once,parsed,found,named]
      · cases c with
        | NativePrefix fields => exact absurd rfl (is fields)
        | _ =>
          simp [core.option.Try.branch,strip,yes,seen,core.option.Option.copied,core.option.Option.and_then,
            P.Insts.CoreOpsFunctionFnOnceTupleSharedAStrOptionControl.call_once,parsed,found,named]

/-- Reading any list of words gives one option for each word, except that a companion record right after a
prefix replacement is that replacement's operand. -/
theorem companions_join_their_replacement (words : List Str) (i : I) (n : Nat)
    (h : inst.Yields i words) (enough : words.length < n) :
    drain inst n ⟨i,none⟩ = ok (decode words) := by
  suffices all : ∀ n words p, Ready inst p words → words.length < n → drain inst n p = ok (decode words) from
    all n words _ h enough
  intro n
  induction n with
  | zero => intro words p _ enough; simp at enough
  | succ n ih =>
    intro words p ready enough
    match words with
    | [] =>
      obtain ⟨q,run,_⟩ := advance inst ready
      simp [drain,native.next_option,run,core.option.Try.branch,core.option.FromResidual.from_residual,decode]
    | w :: rest =>
      cases r : after w replace with
      | none =>
        obtain ⟨q,run,ready⟩ := next_plain inst ready r
        have tail := ih rest q ready (by simpa using enough)
        cases rest <;> simp [drain,run,tail,decode,r]
      | some gold =>
        obtain ⟨q,run,ready⟩ := next_gold inst ready r
        have tail := ih _ q ready (by
          have : rest.length < n := by simpa using enough
          split
          · rw [List.length_tail]; omega
          · exact this)
        cases rest with
        | nil => simp at run tail; simp [drain,run,tail,decode,r]
        | cons next rest =>
          cases f : after next companion <;> simp [f] at run tail <;> simp [drain,run,tail,decode,r,f]

end Drain

/-- The text that must follow once some semicolons were seen. -/
def Wanted : Nat → List Std.U8 → Prop
  | 0, xs => ∃ old new third, xs = old ++ 59#u8 :: new ++ 59#u8 :: third ∧ 59#u8 ∉ old ∧ 59#u8 ∉ new ∧ third ≠ []
  | 1, xs => ∃ new third, xs = new ++ 59#u8 :: third ∧ 59#u8 ∉ new ∧ third ≠ []
  | _, xs => xs ≠ []

theorem wanted_cons (k : Nat) (hk : k < 2) (b : Std.U8) (xs : List Std.U8) :
    Wanted k (b :: xs) ↔ if b = 59#u8 then Wanted (k + 1) xs else Wanted k xs := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · split
    · rename_i e; subst e
      constructor
      · rintro ⟨old,new,third,e,a,b,c⟩
        cases old with
        | nil => exact ⟨new,third,by simpa using e,b,c⟩
        | cons x old => exact absurd (List.cons.inj e).1 (fun e => a (by simp [← e]))
      · rintro ⟨new,third,rfl,b,c⟩
        exact ⟨[],new,third,by simp,by simp,b,c⟩
    · rename_i e
      constructor
      · rintro ⟨old,new,third,h,a,b,c⟩
        cases old with
        | nil => simp at h; exact absurd h.1 e
        | cons x old => simp at h a; exact ⟨old,new,third,by simpa using h.2,a.2,b,c⟩
      · rintro ⟨old,new,third,rfl,a,b',c⟩
        exact ⟨b :: old,new,third,by simp,fun h => (List.mem_cons.mp h).elim (fun h => e h.symm) a,b',c⟩
  · split
    · rename_i e; subst e
      constructor
      · rintro ⟨new,third,e,b,c⟩
        cases new with
        | nil => simp at e; subst e; exact c
        | cons x new => exact absurd (List.cons.inj e).1 (fun e => b (by simp [← e]))
      · intro h
        exact ⟨[],xs,by simp,by simp,h⟩
    · rename_i e
      constructor
      · rintro ⟨new,third,h,b,c⟩
        cases new with
        | nil => simp at h; exact absurd h.1 e
        | cons x new => simp at h b; exact ⟨new,third,by simpa using h.2,b.2,c⟩
      · rintro ⟨new,third,rfl,b',c⟩
        exact ⟨b :: new,third,by simp,fun h => (List.mem_cons.mp h).elim (fun h => e h.symm) b',c⟩

theorem scan (s : Slice Std.U8) (xs : List Std.U8) : ∀ (at_ : Nat) (k : Std.I32), s.val.drop at_ = xs →
    (k = 0#i32 ∨ k = 1#i32 ∨ k = 2#i32) →
    ∃ b, native.needs_module_list_loop ⟨s,at_⟩ k = ok b ∧ (b = true ↔ Wanted k.toNat xs) := by
  induction xs with
  | nil =>
    intro i k left ks
    have past : ¬ i < s.val.length := by have := congrArg List.length left; simp at this; omega
    have step : native.needs_module_list_loop.body ⟨s,i⟩ k = ok (.done false) := by
      simp [native.needs_module_list_loop.body,core.slice.iter.IteratorSliceIter.next,past]
    refine ⟨false,?_,?_⟩
    · unfold native.needs_module_list_loop; rw [loop.eq_def]; simp only [step,bind_ok]
    · rcases ks with rfl | rfl | rfl
      · simp [Wanted]
      · change _ ↔ Wanted 1 []; simp [Wanted]
      · change _ ↔ Wanted 2 []; simp [Wanted]
  | cons x xs ih =>
    intro i k left ks
    have inside : i < s.val.length := by have := congrArg List.length left; simp at this; omega
    have both : s.val[i] = x ∧ s.val.drop (i + 1) = xs := by
      rw [List.drop_eq_getElem_cons inside] at left; exact List.cons.inj left
    have next : core.slice.iter.IteratorSliceIter.next (⟨s,i⟩ : core.slice.iter.Iter Std.U8) = ok (some x,⟨s,i + 1⟩) := by
      simp [core.slice.iter.IteratorSliceIter.next,inside]
      exact both.1
    by_cases last : k = 2#i32
    · subst last
      have step : native.needs_module_list_loop.body ⟨s,i⟩ 2#i32 = ok (.done true) := by
        unfold native.needs_module_list_loop.body; rw [next]; simp
      refine ⟨true,?_,?_⟩
      · unfold native.needs_module_list_loop; rw [loop.eq_def]; simp only [step,bind_ok]
      · change _ ↔ Wanted 2 _; simp [Wanted]
    · have small : k.toNat < 2 := by rcases ks with rfl | rfl | rfl <;> first | decide | exact absurd rfl last
      by_cases semi : x = 59#u8
      · obtain ⟨m,more,ms,mv⟩ : ∃ m, (native.needs_module_list_loop.body ⟨s,i⟩ k = ok (.cont (⟨s,i + 1⟩,m))) ∧
            (m = 0#i32 ∨ m = 1#i32 ∨ m = 2#i32) ∧ m.toNat = k.toNat + 1 := by
          rcases ks with rfl | rfl | rfl
          · refine ⟨1#i32,?_,by simp,rfl⟩
            unfold native.needs_module_list_loop.body; rw [next]
            have : ¬ (0#i32 = 2#i32) := by decide
            refine (Straight.pass rfl _).trans ?_
            simp only [semi,this,ite_true,ite_false]
            exact Straight.pass (x := 1#i32) (by first | rfl | (rw [Straight.addI _ _ (by decide) (by decide)]; rfl)) _
          · refine ⟨2#i32,?_,by simp,rfl⟩
            unfold native.needs_module_list_loop.body; rw [next]
            have : ¬ (1#i32 = 2#i32) := by decide
            refine (Straight.pass rfl _).trans ?_
            simp only [semi,this,ite_true,ite_false]
            exact Straight.pass (x := 2#i32) (by first | rfl | (rw [Straight.addI _ _ (by decide) (by decide)]; rfl)) _
          · exact absurd rfl last
        obtain ⟨b,run,is⟩ := ih (i + 1) m both.2 ms
        refine ⟨b,?_,?_⟩
        · unfold native.needs_module_list_loop at run ⊢; rw [loop.eq_def]; simp only [more,bind_ok]; exact run
        · rw [is,mv,wanted_cons _ small]; simp [semi]
      · have step : native.needs_module_list_loop.body ⟨s,i⟩ k = ok (.cont (⟨s,i + 1⟩,k)) := by
          unfold native.needs_module_list_loop.body; rw [next]; simp [semi,last]
        obtain ⟨b,run,is⟩ := ih (i + 1) k both.2 ks
        refine ⟨b,?_,?_⟩
        · unfold native.needs_module_list_loop at run ⊢; rw [loop.eq_def]; simp only [step,bind_ok]; exact run
        · rw [is,wanted_cons _ small]; simp [semi]

/-- A module list is needed exactly when text follows the second semicolon. -/
theorem third_field_needs_a_list (p : Slice Std.U8) :
    ∃ b, native.needs_module_list p = ok b ∧
      (b = true ↔ ∃ old new third, p.val = old ++ 59#u8 :: new ++ 59#u8 :: third ∧ 59#u8 ∉ old ∧ 59#u8 ∉ new ∧ third ≠ []) := by
  obtain ⟨b,run,is⟩ := scan p p.val 0 0#i32 rfl (.inl rfl)
  exact ⟨b,(Straight.pass rfl _).trans run,is⟩

#print axioms companions_join_their_replacement
#print axioms third_field_needs_a_list
end bald_lto_control
