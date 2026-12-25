import CommandNamed
import CommandNumbers

/-! `--build-id=0x...`: Bald's `identity::bytes` reads the ID as the reference does. -/
open Aeneas Aeneas.Std Result ControlFlow
open LinkReference.Command bald_args CommandWords CommandOptions CommandRead CommandNumbers CommandNamed CommandInputs
open LinkFinish (hexPairs hexBytes readBuildId)
open bald_args_words.identity
-- The two builds of Bald need different branches of `first`.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace CommandIdentity
variable {σ : Type} [Foreign σ]

theorem nibble_ok {c : Char} {d : Std.U8} (same : d.val = c.toNat) (h : hexes.idxOf c.toLower < 16) :
    ∃ lo hi, nibble d = ok (some (lo,hi)) ∧ lo.val = hexes.idxOf c.toLower ∧ hi.val = 16 * hexes.idxOf c.toLower := by
  have small := (digit_same h).1
  have table : ∀ n < 128, hexes.idxOf (Char.ofNat n).toLower < 16 →
      n ∈ [48,49,50,51,52,53,54,55,56,57,65,66,67,68,69,70,97,98,99,100,101,102] := by decide +kernel
  have found := table c.toNat small (by rw [Char.ofNat_toNat]; exact h)
  have back : c = Char.ofNat d.val := by rw [same,Char.ofNat_toNat]
  rw [← same] at found
  clear table small same h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at found
  have whole : ∀ n (lt : n < 256), d.val = n → d = ⟨BitVec.ofNat 8 n⟩ := fun n lt e =>
    UScalar.eq_of_val_eq (e.trans (Nat.mod_eq_of_lt lt).symm)
  rcases found with e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e | e
  all_goals
    obtain rfl := whole _ (by decide) e
    subst back
    exact ⟨_,_,rfl,by decide +kernel,by decide +kernel⟩

theorem joined_digits : ∀ h < 16, ∀ l < 16, 16 * h ||| l = 16 * h + l := by decide +kernel

/-- `hexPairs` takes only digits and separators. -/
theorem pairs_small : ∀ {cs : List Char} {bs}, hexPairs cs = some bs → ∀ c ∈ cs, c.toNat < 128
  | [],_,_ => nofun
  | [c],_,h => by
    unfold hexPairs at h
    split at h
    · rename_i e
      intro d m
      obtain rfl := List.mem_singleton.mp m
      simp only [Bool.or_eq_true,beq_iff_eq] at e
      rcases e with rfl | rfl <;> decide
    · cases h
  | c::d::cs,_,h => by
    unfold hexPairs at h
    split at h
    · rename_i e
      have rest := pairs_small h
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · simp only [Bool.or_eq_true,beq_iff_eq] at e
        rcases e with rfl | rfl <;> decide
      · exact rest x m
    · simp only at h
      split at h
      · cases h
      rename_i digits
      obtain ⟨bs,more,_⟩ := Option.map_eq_some_iff.mp h
      have rest := pairs_small more
      have top (c : Char) (ne : hexes.idxOf c.toLower ≠ 16) : c.toNat < 128 := by
        have : hexes.idxOf c.toLower ≤ hexes.length := List.idxOf_le_length
        have len : hexes.length = 16 := by decide +kernel
        exact (digit_same (by omega)).1
      simp only [Bool.or_eq_true,beq_iff_eq,not_or] at digits
      intro x m
      rcases List.mem_cons.mp m with rfl | m
      · exact top _ digits.1
      rcases List.mem_cons.mp m with rfl | m
      · exact top _ digits.2
      · exact rest x m

/-- The bytes of a vector. -/
def spelt (v : alloc.vec.Vec Std.U8) : List UInt8 := v.val.map (·.val.toUInt8)

theorem loop_ok (digits : Slice Std.U8) : ∀ (cs : List Char) {bs} (out : alloc.vec.Vec Std.U8) (k : Std.Usize),
    (digits.val.drop k.val).map (·.val) = cs.map Char.toNat → k.val ≤ digits.val.length → hexPairs cs = some bs →
    out.val.length ≤ k.val → spelt out ++ bs ≠ [] →
    ∃ v, bytes_loop digits out k = ok (some v) ∧ spelt v = spelt out ++ bs := by
  have max := digits.length_ineq
  have item {k : Std.Usize} {b : Std.U8} {rest} (at_ : digits.val.drop k.val = b::rest) :
      Slice.index_usize digits k = ok b ∧ k.val < digits.val.length ∧ digits.val.drop (k.val+1) = rest := by
    have lt : k.val < digits.val.length := by
      by_contra no
      rw [List.drop_eq_nil_iff.mpr (by omega)] at at_
      cases at_
    obtain ⟨x,made,is⟩ := Straight.result (Slice.index_usize_spec digits k (by simpa using lt))
    have two := List.drop_eq_getElem_cons lt
    rw [at_] at two
    obtain ⟨one,two⟩ := List.cons.inj two
    exact ⟨by rw [made,is,one],lt,two.symm⟩
  intro cs
  induction h : cs.length using Nat.strongRecOn generalizing cs with
  | _ n ih =>
  intro bs out k at_ le pairs room full
  subst h
  cases cs with
  | nil =>
    simp only [hexPairs,Option.some.injEq] at pairs
    subst pairs
    have done_ : ¬ k < Slice.len digits := by
      have : digits.val.drop k.val = [] := by simpa using at_
      have := List.drop_eq_nil_iff.mp this
      scalar_tac
    have some_ : out.val ≠ [] := by
      intro e
      simp [spelt,e] at full
    refine ⟨out,?_,(List.append_nil _).symm⟩
    rw [bytes_loop,loop.eq_def]
    simp [bytes_loop.body,done_,alloc.vec.Vec.is_empty,some_]
  | cons c cs =>
    obtain ⟨b,rest,at_',eb,er⟩ := List.map_eq_cons_iff.mp at_
    obtain ⟨here,lt,tail⟩ := item at_'
    have go_ : k < Slice.len digits := by scalar_tac
    by_cases sep : (c == '-' || c == ':') = true
    · obtain ⟨m,sum,sum',mv⟩ := Straight.plusSize k 1#usize (by scalar_tac)
      have pairs : hexPairs cs = some bs := by
        unfold hexPairs at pairs
        rwa [ite_eq_left sep] at pairs
      have mark : b = 45#u8 ∨ b = 58#u8 := by
        simp only [Bool.or_eq_true,beq_iff_eq] at sep
        rcases sep with rfl | rfl
        · exact .inl (UScalar.eq_of_val_eq (eb.trans (by decide)))
        · exact .inr (UScalar.eq_of_val_eq (eb.trans (by decide)))
      have one : m.val = k.val + 1 := mv
      obtain ⟨v,run,is⟩ := ih cs.length (by simp) cs rfl out m (by rw [one,tail]; exact er) (by omega) pairs (by omega) full
      refine ⟨v,?_,is⟩
      rw [bytes_loop] at run ⊢
      rw [loop.eq_def]
      have body : bytes_loop.body digits out k = ok (cont (out,m)) := by
        unfold bytes_loop.body
        refine (ite_eq_left go_).trans (go here ?_)
        rcases mark with rfl | rfl
        · exact (ite_eq_left rfl).trans (go (x := m) (by first | exact sum | exact congrArg ok sum') rfl)
        · exact (ite_eq_right (by decide)).trans ((ite_eq_left rfl).trans
            (go (x := m) (by first | exact sum | exact congrArg ok sum') rfl))
      simp only [body,bind_ok]
      exact run
    · cases cs with
      | nil =>
        unfold hexPairs at pairs
        rw [ite_eq_right sep] at pairs
        cases pairs
      | cons d cs =>
        unfold hexPairs at pairs
        rw [ite_eq_right sep] at pairs
        simp only at pairs
        split at pairs
        · cases pairs
        rename_i digit
        simp only [Bool.or_eq_true,beq_iff_eq,not_or] at digit
        obtain ⟨more,pairs',rfl⟩ := Option.map_eq_some_iff.mp pairs
        have len : hexes.length = 16 := by decide +kernel
        have c16 : hexes.idxOf c.toLower < 16 :=
          Nat.lt_of_le_of_ne (len ▸ List.idxOf_le_length) digit.1
        have d16 : hexes.idxOf d.toLower < 16 :=
          Nat.lt_of_le_of_ne (len ▸ List.idxOf_le_length) digit.2
        obtain ⟨b2,rest,rfl,eb2,er⟩ := List.map_eq_cons_iff.mp er
        obtain ⟨m,sum,sum',mv⟩ := Straight.plusSize k 1#usize (by scalar_tac)
        have one : m.val = k.val + 1 := mv
        obtain ⟨here2,lt2,tail2⟩ := item (k := m) (by rw [one]; exact tail)
        obtain ⟨m2,sum2,sum2',mv2⟩ := Straight.plusSize k 2#usize (by scalar_tac)
        have two : m2.val = k.val + 2 := mv2
        obtain ⟨_,hi,n1,_,hv⟩ := nibble_ok eb c16
        obtain ⟨lo,_,n2,lv,_⟩ := nibble_ok eb2 d16
        obtain ⟨out',pushed,val⟩ := Straight.result (alloc.vec.Vec.push_spec out (hi ||| lo) (by scalar_tac))
        have byte_ : (hi ||| lo).val.toUInt8 = (16 * hexes.idxOf c.toLower + hexes.idxOf d.toLower).toUInt8 := by
          rw [UScalar.val_or,hv,lv,joined_digits _ c16 _ d16]
        have grown_ : spelt out' = spelt out ++ [(16 * hexes.idxOf c.toLower + hexes.idxOf d.toLower).toUInt8] := by
          simp only [spelt,val,List.map_append,List.map_cons,List.map_nil,byte_]
        obtain ⟨v,run,is⟩ := ih cs.length (by simp) cs rfl out' m2
          (by rw [two,show k.val + 2 = m.val + 1 by omega,tail2]; exact er) (by omega) pairs'
          (by rw [val,List.length_append,List.length_singleton]; omega) (by rw [grown_]; simp)
        refine ⟨v,?_,by rw [is,grown_,List.append_assoc]; rfl⟩
        rw [bytes_loop] at run ⊢
        rw [loop.eq_def]
        have n45 : b ≠ 45#u8 ∧ b ≠ 58#u8 := by
          simp only [Bool.or_eq_true,beq_iff_eq,not_or] at sep
          constructor
          · rintro rfl
            exact sep.1 (Char.toNat_inj.mp (eb.symm.trans (by decide)))
          · rintro rfl
            exact sep.2 (Char.toNat_inj.mp (eb.symm.trans (by decide)))
        have ne : m ≠ Slice.len digits := by scalar_tac
        have body : bytes_loop.body digits out k = ok (cont (out',m2)) := by
          unfold bytes_loop.body
          refine (ite_eq_left go_).trans (go here ((ite_eq_right n45.1).trans ((ite_eq_right n45.2).trans ?_)))
          refine go (x := m) (by first | exact sum | exact congrArg ok sum') ((ite_eq_right ne).trans ?_)
          refine go n1 ?_
          -- The build without overflow checks adds one again.
          first
            | refine go here2 ?_
            | refine go (x := m) (congrArg ok sum') (go here2 ?_)
          refine go n2 (go (x := hi ||| lo) rfl (go pushed ?_))
          exact go (x := m2) (by first | exact sum2 | exact congrArg ok sum2') rfl
        simp only [body,bind_ok]
        exact run

/-- Bald reads each ID that the reference accepts. -/
theorem bytes_ok {v : Str} {x : String} {id : ByteArray} (t : Text v ("0x" ++ x)) (h : hexBytes x = .ok id) :
    ∃ out, bald_args_words.identity.bytes v = ok (some out) ∧ (⟨(spelt out).toArray⟩ : ByteArray) = id := by
  unfold hexBytes at h
  split at h
  · cases h
  · cases h
  rename_i bs some_ pairs
  cases h
  obtain ⟨p,cutting,tp⟩ := stripped (by rw [U32.max_eq]; decide +kernel) t
  have values := text_values tp (pairs_small pairs)
  obtain ⟨out,run,is⟩ := loop_ok p x.toList (alloc.vec.Vec.new Std.U8) 0#usize (by simpa using values) (by simp) pairs
    (by simp) (by simpa [spelt] using fun e => some_ e)
  refine ⟨out,?_,by rw [is]; simp [spelt]⟩
  unfold bald_args_words.identity.bytes
  refine go (by rw [toStr_str]; exact cutting) (go (m := core.option.Try.branch (some p)) rfl ?_)
  exact go (m := core.str.Str.as_bytes p) rfl run

/-- Other values have no such start. -/
theorem no_bytes {v : Str} {x : String} (t : Text v x) (h : x.toByteArray.data.toList.head? ≠ some 48) :
    bald_args_words.identity.bytes v = ok none := by
  have start : (str "0x").val.isPrefixOf v.val = false := by
    rw [Bool.eq_false_iff,marks_.1]
    intro front
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp front
    apply h
    rw [t.bytes,← e,List.cons_append,List.map_cons,List.head?_cons]
    decide
  simp only [bald_args_words.identity.bytes,toStr_str,strip_eq,start,Bool.false_eq_true,↓reduceIte,bind_ok,
    core.option.Try.branch]
  rfl

theorem read_identity (s : State) (x : String) (rest : List String) {id : ByteArray} (h : hexBytes x = .ok id) :
    parse s (("--build-id" ++ "=" ++ ("0x" ++ x))::rest) =
      parse ((noted s "build-id").finishing ({· with buildId := some (.bytes id)})) rest := by
  have long : longName ("--build-id" ++ "=" ++ ("0x" ++ x)) = some ("build-id" ++ "=" ++ ("0x" ++ x)) := by
    unfold longName
    rw [ite_eq_left (by simp)]
    simp only [Option.some.injEq]
    exact String.toList_inj.mp (by simp)
  refine (read_joined rest long (cut_joined _ (by decide +kernel)) (by decide +kernel) rfl).trans ?_
  have front : ("0x" ++ x).startsWith "0x" = true := by simp
  have tail : (("0x" ++ x).drop 2).toString = x := String.toList_inj.mp (by simp)
  have other (w : String) (ne : w.toList.head? ≠ some '0') : "0x" ++ x ≠ w := by
    rintro rfl
    exact ne (by simp)
  have made : readBuildId ("0x" ++ x) = .ok (some (.bytes id)) := by
    unfold readBuildId
    split
    all_goals first
      | (rename_i e; exact (other _ (by decide +kernel) e).elim)
      | (simp only [front,↓reduceIte,tail,h]; rfl)
  simp only [apply,made]
  rfl

/-- Bald's `choice::set` keeps the two alike. -/
theorem set_identity {v : Str} {x : String} {id : ByteArray} (t : Text v ("0x" ++ x)) (read : hexBytes x = .ok id) {s : State}
    {b : Bald σ} (h : Carries s b) : ∃ layout,
      bald_args_tables.choice.set (str "--build-id") v b.input b.common b.layout b.link = ok (true,b.input,b.common,layout,b.link) ∧
      Carries (s.finishing ({· with buildId := some (.bytes id)})) {b with layout} ∧
      ∀ {m} k, Spare b k m → Spare {b with layout} k m := by
  have old := h.more
  have finish := h.finish
  obtain ⟨out,made,is⟩ := bytes_ok t read
  refine ⟨{b.layout with build_id := .Selected (.Hex out)},?_,settled% h ?_ h.loader (kept% old),
    fun _ r => ⟨r.inputs,r.dirs,r.forced,r.plugins,r.names⟩⟩
  · simp only [bald_args_tables.choice.set,core.str.traits.PartialEqStr.eq,toStr_str,bind_ok,decide_true,↓reduceIte,made]
  · simp only [State.finishing,State.link,finish,finishing,identity,← is]
    rfl

#print axioms bytes_ok
#print axioms read_identity
#print axioms set_identity
end CommandIdentity
