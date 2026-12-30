import MachoWordsLibraries

/-! Options with their value in the same word, and options that make no difference to the output. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText
open bald_args_state bald_args_common bald_args_macho
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem beyond {p x : String} {names : List String} (some_ : x ≠ "") (h : ∀ n ∈ names, p.toList.isPrefixOf n.toList = false ∨ n = p) : p ++ x ∉ names := by
  intro m
  rcases h _ m with h | h
  · rw [String.toList_append,List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at h
    cases h
  · refine some_ (String.toList_inj.mp ?_)
    have := congrArg String.toList h
    simpa using this

theorem directory_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} (some_ : x ≠ "") {a : Str} (t : Text a ("-L" ++ x))
    {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 { o with libraries := o.libraries ++ [x] } ws r := by
  have apart_ : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes "-L") = false ∧ (bytes "-L").isPrefixOf (bytes p) = false := by decide +kernel
  obtain ⟨q,e,rfl⟩ := ran_joined it i d s t (dashes (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel))
    (optimize_skips t rfl (by decide +kernel) (by decide +kernel) _ _) (not_library (q := "-L") t rfl apart_) run
  obtain ⟨z,c1,c2⟩ := cut (p := "-L") (h := small (by decide +kernel)) t rfl
  unfold joined at e
  simp only [c1,c2.path,bind_ok,bind_tc_ok] at e
  peel e with v p
  rw [← given e]
  exact .inl ⟨rfl,{ M with libraries := by simp only [Out.state,pushed p,M.libraries,List.map_append,List.map_cons,List.map_nil] },c⟩

theorem framework_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} (some_ : x ≠ "") {a : Str} (t : Text a ("-F" ++ x))
    {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 { o with frameworks := o.frameworks ++ [x] } ws r := by
  have apart_ : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes "-F") = false ∧ (bytes "-F").isPrefixOf (bytes p) = false := by decide +kernel
  obtain ⟨q,e,rfl⟩ := ran_joined it i d s t (dashes (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel)) (beyond some_ (by decide +kernel))
    (optimize_skips t rfl (by decide +kernel) (by decide +kernel) _ _) (not_library (q := "-F") t rfl apart_) run
  obtain ⟨z,c1,c2⟩ := cut (p := "-F") (h := small (by decide +kernel)) t rfl
  unfold joined at e
  simp only [uncut t rfl (p := "-L") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),c1,bind_ok,bind_tc_ok] at e
  peel e with y ye
  obtain ⟨v',p,q1,q2⟩ := frameworks_ok c2 ye
  rw [← given e]
  rw [q1]
  exact .inl ⟨rfl,{ M with frameworks := by simp only [Out.state,p,M.frameworks,List.map_append,List.map_cons,List.map_nil], wanted := q2 ▸ M.wanted },c⟩

/-- A number of threads that Bald can't read is left to its other handlers. -/
theorem threads_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} {a : Str} (t : Text a ("--threads=" ++ x))
    {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 o ws r ∨ r.1 = .Ok false := by
  have apart_ : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes "--threads=") = false ∧ (bytes "--threads=").isPrefixOf (bytes p) = false := by decide +kernel
  have never {names : List String} (h : ∀ n ∈ names, "--threads=".toList.isPrefixOf n.toList = false) : "--threads=" ++ x ∉ names := by
    intro m
    have := h _ m
    rw [String.toList_append,List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at this
    cases this
  obtain ⟨q,e,rfl⟩ := ran_joined it i d s t (dashes (by decide +kernel)) (never (by decide +kernel)) (never (by decide +kernel)) (never (by decide +kernel)) (never (by decide +kernel))
    (optimize_skips t rfl (by decide +kernel) (by decide +kernel) _ _) (not_library (q := "--threads=") t rfl apart_) run
  obtain ⟨z,c1,c2⟩ := cut (p := "--threads=") (h := small (by decide +kernel)) t rfl
  have old : core.str.Str.starts_with core.str.pattern.PatternStr a (toStr "-lazy" (small (by decide +kernel))) = ok false := by
    have := uncut t rfl (p := "-lazy") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    rw [strip] at this
    rw [CliText.starts]
    split at this
    · exact absurd (given this) (by simp)
    · rename_i no; exact congrArg ok (Bool.not_eq_true _ ▸ no)
  have hidden : ¬ a = toStr "-load_hidden" (small (by decide +kernel)) := by
    have := t.not (never (names := ["-load_hidden"]) (by decide +kernel))
    exact this _ (by simp) _
  unfold joined at e
  simp only [uncut t rfl (p := "-L") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),
    uncut t rfl (p := "-F") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),
    uncut t rfl (p := "-l") (h := small (by decide +kernel)) (by decide +kernel) (by decide +kernel),old,c1,bind_ok,bind_tc_ok,↓eq_bind,hidden] at e
  simp at e
  peel e with y1 e1
  peel e with y2 e2
  peel e with y3 e3
  peel e with y4 e4
  rw [← given e]
  cases y4 with
  | true => exact .inl (.inl ⟨rfl,{ M with },c⟩)
  | false => exact .inr rfl

theorem level_word {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} (nat : (MachoLink.Read.decimal x.toList).isSome = true) {a : Str} (t : Text a ("-O" ++ x))
    {ws : List String} (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) : Reads it m0 o ws r := by
  have never {names : List String} (h : ∀ n ∈ names, "-O".toList.isPrefixOf n.toList = false ∨ n = "-ObjC") : "-O" ++ x ∉ names := by
    intro m
    rcases h _ m with h | h
    · rw [String.toList_append,List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)] at h
      cases h
    · have : x = "bjC" := by
        apply String.toList_inj.mp
        have := congrArg String.toList h
        simpa using this
      subst this
      exact absurd nat (by decide +kernel)
  obtain ⟨z,c1,c2⟩ := cut (p := "-O") (h := small (by decide +kernel)) t rfl
  have full : core.str.Str.is_empty z = ok false := c2.full (by rintro rfl; exact absurd nat (by decide +kernel))
  have other : ¬ a = toStr "-ObjC" (small (by decide +kernel)) := by
    have := t.not (never (names := ["-ObjC"]) (by decide +kernel))
    exact this _ (by simp) _
  have set : ∃ n, bald_args_macho_settings.setting.optimize a s.common s.macho = ok (true,{ s.macho with optimize := n }) := by
    obtain ⟨b,f,g⟩ := asBytes z
    unfold bald_args_macho_settings.setting.optimize
    simp only [c1,f,full,bind_ok,bind_tc_ok,↓eq_bind,other,bald_args_macho.MachoArgs.uses_macho_options,M.syntax_]
    by_cases l : Slice.len b = 1#usize
    · have : ∃ y, Slice.index_usize b 0#usize = ok y := by
        have : b.val.length = 1 := by have := congrArg UScalar.val l; simpa [Slice.len] using this
        exact ⟨b.val[0],by simp [Slice.index_usize,this]⟩
      obtain ⟨y,e⟩ := this
      by_cases p : 48#u8 ≤ y
      · by_cases q : y ≤ 57#u8
        · obtain ⟨m,m1,m2,m3⟩ := subs y 48#u8 p
          have m2 : Std.U8.wrapping_sub y 48#u8 = m := m2
          exact ⟨m,by simp only [l,e,p,q,m1,m2,lift,bind_ok,bind_tc_ok,↓reduceIte]⟩
        · exact ⟨1#u8,by
            have q : ¬ y.val ≤ 57 := by simpa using q
            simp [l,e,q]⟩
      · have p : ¬ 48 ≤ y.val := by simpa using p
        exact ⟨1#u8,by simp [l,e,p]⟩
    · exact ⟨1#u8,by simp [l]⟩
  obtain ⟨n,set⟩ := set
  rw [word_setting it i d s t (dashes (by decide +kernel)) (never (by decide +kernel)) (never (by decide +kernel)) (i' := i) (c := s.common) (m := { s.macho with optimize := n })
    (by rw [setting_skips it i a _ _ (t.not (never (by decide +kernel))),set]; simp only [bind_ok,bind_tc_ok]; rfl)] at run
  rw [← given run]
  exact .inl ⟨rfl,{ M with },c⟩
#print axioms level_word
end bald_args_macho_words
