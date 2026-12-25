import CommandRows
import Batteries.Tactic.OpenPrivate
/-! What the reference takes as the value of an option or after `-z`, the tables of Bald's word reader have too. -/
open private unresolved from LinkReferenceOptions
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings CommandSpelled
open LinkReference.Equivalence (unshared plugins)
open CommandOptions (then_ok)
open CommandInputs (invalid_not)
namespace CommandComplete

/-- What the claim asks of the options that a command ends with. -/
structure Plain (t : State) : Prop where
  given : ∀ o ∈ t.job.given, o ∉ unshared
  definitions : ∀ d ∈ t.job.loading.definitions, d.target = none
  zstd : "--compress-debug-sections=zstd" ∉ t.job.given

theorem Plain.before {s t : State} (h : Plain t) (g : Grows s t) : Plain s :=
  ⟨fun o m => h.given o (g.given.subset m),fun d m => h.definitions d (g.definitions.subset m),fun m => h.zstd (g.given.subset m)⟩

theorem left_not {t : State} (h : Plain t) {n : String} (m : "--" ++ n ∈ t.job.given) : left n = false := by
  cases e : left n with
  | false => rfl
  | true => exact (h.given _ m (List.contains_iff_mem.mp e)).elim

/-! ## Values -/

theorem plain_letter (c : Char) (h : (c.isAlphanum || "_.$".toList.contains c) = true) :
    String.utf8EncodeChar c = [c.toNat.toUInt8] ∧ c.toNat < 128 ∧ CommandRequests.letter c.toNat = true ∧
      (c.isDigit = false → ¬ (48 ≤ c.toNat ∧ c.toNat ≤ 57)) := by
  have small : c.toNat < 128 ∧ CommandRequests.letter c.toNat = true := by
    simp only [Char.isAlphanum,Char.isAlpha,Char.isUpper,Char.isLower,Char.isDigit,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      show "_.$".toList = ['_','.','$'] from rfl,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false,
      UInt32.le_iff_toNat_le,ge_iff_le] at h
    simp only [CommandRequests.letter,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    have e : c.toNat = c.val.toNat := rfl
    rcases h with (h | h) | rfl | rfl | rfl
    · have h' : 65 ≤ c.val.toNat ∧ c.val.toNat ≤ 90 ∨ 97 ≤ c.val.toNat ∧ c.val.toNat ≤ 122 := h
      omega
    · have h' : 48 ≤ c.val.toNat ∧ c.val.toNat ≤ 57 := h
      omega
    all_goals decide
  refine ⟨?_,small.1,small.2,fun no is => ?_⟩
  · have : c.val.toNat ≤ 127 := by have := small.1; change c.val.toNat < 128 at this; omega
    simp only [String.utf8EncodeChar,this,ite_true]
    rfl
  · have : c.isDigit = true := by
      simp only [Char.isDigit,Bool.and_eq_true,decide_eq_true_eq,UInt32.le_iff_toNat_le,ge_iff_le]
      exact is
    rw [this] at no; cases no

theorem plain_ordinary {s : String} (h : plainName s = true) : CommandRequests.ordinary s = true := by
  simp only [plainName,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,bne_iff_ne] at h
  obtain ⟨⟨⟨some_,all⟩,front⟩,_⟩ := h
  have bytes : s.toByteArray.data.toList.map UInt8.toNat = s.toList.map Char.toNat := by
    have e : s.toByteArray.data.toList = s.toList.flatMap String.utf8EncodeChar := by
      have := CommandArchives.encoded_text s.toList
      rw [String.ofList_toList] at this
      exact this
    rw [e]
    clear e some_ front
    revert all
    generalize s.toList = cs
    intro all
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨one,small,_⟩ := plain_letter c (all c (by simp))
      rw [List.flatMap_cons,List.map_append,ih (fun d m => all d (by simp [m])),one]
      simp only [List.map_cons,List.map_nil,List.singleton_append,List.cons.injEq,and_true]
      simp only [Nat.toUInt8,UInt8.toNat_ofNat']
      omega
  unfold CommandRequests.ordinary
  simp only [bytes,Bool.and_eq_true,Bool.not_eq_true']
  cases l : s.toList with
  | nil =>
    have : s = "" := String.toList_inj.mp (by simpa using l)
    subst this
    simp at some_
  | cons c cs =>
    have first : s.front = c := by rw [String.front_eq,String.front?_eq,l]; rfl
    rw [first] at front
    refine ⟨⟨rfl,?_⟩,?_⟩
    · rw [List.all_map,List.all_eq_true]
      exact fun d m => (plain_letter d (all d (by rw [l]; exact m))).2.2.1
    · have := (plain_letter c (all c (by rw [l]; simp))).2.2.2 front
      simp only [List.map_cons,List.headD_cons,Bool.and_eq_false_iff,decide_eq_false_iff_not]
      omega

theorem defines_of {x : String} {d} (h : definition x = .ok d) (own : d.target = none) : CommandRequests.defines x = true := by
  unfold definition at h
  dsimp only at h
  generalize parts : cut x = p at h
  obtain ⟨key,_ | value⟩ := p <;> dsimp only at h
  · exact (invalid_not h).elim
  obtain ⟨_,_,h⟩ := then_ok h
  split at h
  swap
  · exact (invalid_not h).elim
  rename_i ordinary
  unfold CommandRequests.defines
  rw [parts]
  simp only [plain_ordinary ordinary,Bool.true_and]
  cases number : numeral value with
  | ok n => rfl
  | error e =>
    exfalso
    simp only [number] at h
    split at h
    · exact (invalid_not h).elim
    split at h
    · obtain ⟨_,bad,_⟩ := then_ok h
      cases bad
    revert h
    generalize Option.getD _ _ = made
    intro h
    split at h
    · rename_i target
      cases h
      rw [own] at target
      cases target
    · exact (invalid_not h).elim


theorem error_not {α : Type} {e : String} {a : α} (h : (throw e : LinkObjects.ResultOf α) = .ok a) : False := by cases h

/-- The style of a build ID, if the reference takes it. -/
theorem identity_of {x : String} {id} (h : LinkFinish.readBuildId x = .ok id) :
    (choice "--build-id" x).isSome = true ∨ ∃ y id, x = "0x" ++ y ∧ LinkFinish.hexBytes y = .ok id := by
  unfold LinkFinish.readBuildId at h
  split at h
  repeat exact .inl (by decide +kernel)
  split at h
  · rename_i front
    obtain ⟨id,read,_⟩ := then_ok h
    obtain ⟨r,e,d⟩ := front_text front
    rw [show (x.drop 2).toString = r from d] at read
    exact .inr ⟨r,id,e,read⟩
  · cases h

/-- If the reference takes the value of an option, it is one of those that the tables have. -/
theorem fits_of {n x : String} {f} (known : valued n = some f) {v u : State} (ok : f v x = .ok u) (gnu : v.job.options.flavor ≠ some .lld)
    (h : Plain u) (in_ : left n = false) : Fits n x := by
  have lld : (v.job.options.flavor == some .lld) = false := by simpa using gnu
  have same {a b : String} (e : "--" ++ a = "--" ++ b) : a = b := by
    have := congrArg String.toList e
    simp only [String.toList_append,List.append_cancel_left_eq] at this
    exact String.toList_inj.mp this
  refine ⟨fun m => ?_,fun _ => ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩,fun some_ => ?_⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
    · cases known
      simp only [lld,Bool.false_eq_true,↓reduceIte] at ok
      obtain ⟨a,read,_⟩ := then_ok ok
      exact ⟨a,read⟩
    · cases known
      obtain ⟨a,read,_⟩ := then_ok ok
      exact ⟨a,read⟩
  · obtain rfl := same (b := "defsym") e
    cases known
    obtain ⟨d,read,ok⟩ := then_ok ok
    refine defines_of read ?_
    dsimp only at ok
    split at ok
    · cases ok
      exact h.definitions d (by simp [State.asking,State.loading,State.link])
    · obtain ⟨_,_,ok⟩ := then_ok ok
      cases ok
      exact h.definitions d (by simp [State.options,State.loading,State.link])
  · obtain rfl | rfl := e.imp (same (b := "gpsize")) (same (b := "max-cache-size"))
    all_goals
      cases known
      obtain ⟨a,read,_⟩ := then_ok ok
      rw [read]; rfl
  · obtain rfl := same (b := "hash-size") e
    cases known
    obtain ⟨a,read,ok⟩ := then_ok ok
    rw [read]
    split at ok
    · exact (invalid_not ok).elim
    · rename_i no
      simpa [Except.toOption] using no
  · obtain ⟨rows,row⟩ := Option.isSome_iff_exists.mp some_
    have m := lookup_mem row
    simp only [choices,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at m
    rcases m with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩
    · obtain rfl := same (b := "icf") e
      cases known
      dsimp only at ok
      split at ok
      repeat exact .inl (by decide +kernel)
      exact (invalid_not ok).elim
    · obtain rfl := same (b := "hash-style") e
      cases known
      dsimp only at ok
      split at ok
      repeat exact .inl (by decide +kernel)
      obtain ⟨_,bad,_⟩ := then_ok ok
      cases bad
    · obtain rfl := same (b := "orphan-handling") e
      cases known
      dsimp only at ok
      split at ok
      repeat exact .inl (by decide +kernel)
      obtain ⟨_,bad,_⟩ := then_ok ok
      cases bad
    · obtain rfl := same (b := "unresolved-symbols") e
      cases known
      delta unresolved at ok
      dsimp only at ok
      split at ok
      repeat exact .inl (by decide +kernel)
      exact (invalid_not ok).elim
    · obtain rfl := same (b := "build-id") e
      cases known
      obtain ⟨_,read,_⟩ := then_ok ok
      exact (identity_of read).imp id fun h => ⟨rfl,h⟩
    · obtain rfl := same (b := "compress-debug-sections") e
      cases known
      dsimp only at ok
      split at ok
      · cases ok
        exact (h.zstd (by simp [State.link])).elim
      · obtain ⟨_,read,_⟩ := then_ok ok
        unfold LinkFinish.compression at read
        split at read
        repeat exact .inl (by decide +kernel)
        all_goals cases read
    · obtain rfl := same (b := "pack-dyn-relocs") e
      cases known
      dsimp only at ok
      split at ok
      repeat exact .inl (by decide +kernel)
      exact (invalid_not ok).elim
    · obtain rfl := same (b := "demangle") e
      cases known
      dsimp only at ok
      split at ok
      · rename_i m
        have all : ∀ x ∈ ["none","auto","gnu-v3","java","gnat","dlang","rust"], (choice "--demangle" x).isSome = true := by decide +kernel
        exact .inl (all x (List.contains_iff_mem.mp m))
      · exact (invalid_not ok).elim
    · obtain rfl := same (b := "sort-common") e
      cases known
      simp only [lld,Bool.or_false] at ok
      split at ok
      · rename_i m
        have all : ∀ x ∈ ["ascending","descending"], (choice "--sort-common" x).isSome = true := by decide +kernel
        exact .inl (all x (List.contains_iff_mem.mp m))
      · exact (invalid_not ok).elim
    · obtain rfl := same (b := "sort-section") e
      exact absurd in_ (by decide +kernel)
    · obtain rfl := same (b := "package-metadata") e
      exact absurd in_ (by decide +kernel)

/-- `Keyword` has every word after `-z` that the reference takes and the claim is about. -/
theorem keyword_of {v u : State} {x : String} (ok : keyword v x = .ok u) (gnu : v.job.options.flavor ≠ some .lld) (h : Plain u) : ∃ k, Keyword x k := by
  have lld : (v.job.options.flavor == some .lld) = false := by simpa using gnu
  have listed (some_ : (keywords.lookup x).isSome = true) : ∃ k, Keyword x k := by
    obtain ⟨k,row⟩ := Option.isSome_iff_exists.mp some_
    exact ⟨k,.listed (lookup_mem row)⟩
  have given : "-z " ++ (cut x).1 ∈ u.job.given := by
    have g : ∀ {s : State}, "-z " ++ (cut x).1 ∈ s.job.given → Grows s u → "-z " ++ (cut x).1 ∈ u.job.given := fun m g => g.given.subset m
    unfold keyword at ok
    generalize cut x = c at ok g
    obtain ⟨key,value⟩ := c
    dsimp only at ok g ⊢
    refine g (s := v.link fun j => {j with given := j.given ++ ["-z " ++ key]}) (by simp [State.link]) ?_
    generalize (v.link fun j => {j with given := j.given ++ ["-z " ++ key]}) = s at ok
    cases value <;> dsimp only at ok <;> ways ok
  have inerts : ∀ w ∈ inertKeywords, w = "start-stop-visibility=hidden" ∨ (cut w).2 = none ∧ ((keywords.lookup w).isSome = true ∨ "-z " ++ w ∈ unshared) := by
    decide +kernel
  unfold keyword at ok
  generalize parts : cut x = c at ok given
  obtain ⟨key,value⟩ := c
  dsimp only at ok given
  cases value with
  | some value =>
    dsimp only at ok
    split at ok
    · obtain ⟨size,read,ok⟩ := then_ok ok
      split at ok
      · rename_i good
        simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at good
        rw [of_cut parts]
        exact ⟨_,.page read good.1.1 good.1.2 good.2⟩
      · exact (invalid_not ok).elim
    · obtain ⟨size,read,ok⟩ := then_ok ok
      split at ok
      · rename_i good
        have flavor : ∀ f, (State.link v f).job.options.flavor = (f v.job).options.flavor := fun _ => rfl
        simp only [flavor,lld,Bool.or_false,decide_eq_true_eq] at good
        rw [of_cut parts]
        exact ⟨_,.stack read good⟩
      · exact (invalid_not ok).elim
    · split at ok
      · rename_i good
        rcases Bool.or_eq_true_iff.mp good with m | m
        · refine (h.given _ given ?_).elim
          simp only [unshared,List.mem_append]
          exact .inr (List.mem_map_of_mem (List.contains_iff_mem.mp m))
        · rcases inerts x (List.contains_iff_mem.mp m) with rfl | ⟨no,_⟩
          · exact ⟨_,.hidden⟩
          · rw [parts] at no; cases no
      · exact (invalid_not ok).elim
  | none =>
    obtain rfl := whole_cut parts
    dsimp only at ok
    split at ok
    repeat exact listed (by decide +kernel)
    split at ok
    · rename_i m
      rcases inerts _ (List.contains_iff_mem.mp m) with rfl | ⟨_,some_ | out⟩
      · exact ⟨_,.hidden⟩
      · exact listed some_
      · exact (h.given _ given out).elim
    · exact (invalid_not ok).elim

theorem emulation_of : ∀ r ∈ emulations, (targets.lookup r.1).isSome = true := by decide +kernel

#print axioms fits_of
#print axioms keyword_of
end CommandComplete
