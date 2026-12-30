import MachoWordsQuiet
import MachoWordsRest
import MachoWordsFlags
import MachoWordsStart
import LoopRounds

/-! Bald reads the words of an ld64 command line as the Lean linker does. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open bald_args_state bald_args_common bald_args_macho
open bald_args_parse_macho.dylib_versions (DylibVersions)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

/-- The options that name a file with a list of symbols. Bald's reader stops at these. -/
def listNames : List String := ["-exported_symbols_list","-unexported_symbols_list","-reexported_symbols_list","-alias_list"]

section
variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem list_word {w : String} (k : w ∈ listNames) {a : Str} (t : Text a w) {r : Out σ I} (run : s.on it a i d = ok r) : r.1 = .Ok false := by
  simp only [listNames,List.mem_cons,List.not_mem_nil,or_false] at k
  have go (q : String) (e : w = q ++ "") (opt : Option_ w) (h1 : w ∉ sharedNames) (h2 : w ∉ versionNames)
      (h3 : w ∉ switchNames ++ ownNames ++ minimumNames ++ ignoredNames ++ refusedNames)
      (apart_ : ∀ p ∈ ["-O","-L","-F","-lazy","-l","--threads="], (bytes p).isPrefixOf (bytes q) = false ∧ (bytes q).isPrefixOf (bytes p) = false)
      (z : w ≠ "-load_hidden") (no : bald_args_parse_macho.library.take it a i s.input s.macho = ok (.Ok false,s.input,i,s.macho)) : r.1 = .Ok false := by
    obtain ⟨q',e',rfl⟩ := ran_last it i d s t opt h1 h2 h3 (optimize_skips t e (apart_ _ (by simp)).1 (apart_ _ (by simp)).2 _ _) no run
    have cuts (p : String) (m : p ∈ ["-O","-L","-F","-lazy","-l","--threads="]) (h) :
        core.str.Str.strip_prefix core.str.pattern.PatternStr a (toStr p h) = ok none := uncut t e (apart_ p m).1 (apart_ p m).2
    have old (h) : core.str.Str.starts_with core.str.pattern.PatternStr a (toStr "-lazy" h) = ok false := by
      have := cuts "-lazy" (by simp) h
      rw [strip] at this
      rw [CliText.starts]
      split at this
      · exact absurd (given this) (by simp)
      · rename_i no; exact congrArg ok (Bool.not_eq_true _ ▸ no)
    have hidden (h) : ¬ a = toStr "-load_hidden" h := by
      rintro rfl
      exact z (t.eq (text_iff.mpr (toStr_bytes _ _)))
    unfold joined at e'
    simp only [cuts "-L" (by simp),cuts "-F" (by simp),cuts "-l" (by simp),cuts "--threads=" (by simp),old,bind_ok,bind_tc_ok,↓eq_bind,hidden] at e'
    simp at e'
    rw [← e']
  have free (q : String) (e : w = q ++ "") (h : w ∉ libraryNames)
      (apart_ : ∀ p ∈ ["-weak","-needed","-reexport","-upward","-hidden"], (bytes p).isPrefixOf (bytes q) = false ∧ (bytes q).isPrefixOf (bytes p) = false) :
      bald_args_parse_macho.library.take it a i s.input s.macho = ok (.Ok false,s.input,i,s.macho) := library_skips it i a s (t.not h) (not_library t e apart_)
  rcases k with rfl | rfl | rfl | rfl
  · exact go "-exported_symbols_list" (String.append_empty).symm (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
      (free "-exported_symbols_list" (String.append_empty).symm (by decide) (by decide +kernel))
  · exact go "-unexported_symbols_list" (String.append_empty).symm (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
      (free "-unexported_symbols_list" (String.append_empty).symm (by decide) (by decide +kernel))
  · refine go "-reexported_symbols_list" (String.append_empty).symm (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel) (by decide) ?_
    -- `-reexport` is how options for libraries start.
    obtain ⟨z,c1,c2⟩ := parse_use (p := "-reexport") (x := "ed_symbols_list") (how := .Reexport) (by simp) t rfl
    word_is c2
    word_is t
    unfold bald_args_parse_macho.library.take
    have bare : core.str.Str.strip_prefix core.str.pattern.PatternStr (toStr "ed_symbols_list" (small (by decide +kernel))) (toStr "-l" (small (by decide +kernel))) = ok none :=
      uncut c2 (String.append_empty).symm (by decide +kernel) (by decide +kernel)
    simp [↓eq_bind,LiteralText.toStr_inj,c1,bare]
  · exact go "-alias_list" (String.append_empty).symm (option (by decide +kernel)) (by decide) (by decide) (by decide) (by decide +kernel) (by decide)
      (free "-alias_list" (String.append_empty).symm (by decide) (by decide +kernel))

/-- One option. `r.1` is something else than `.Ok true` where Bald stops. -/
theorem option_ok {m0 : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (M : Means m0 s o) {w : String} {ws ws' : List String} (k : MachoLink.Options.Takes o w ws o' ws')
    {a : Str} (t : Text a w) (c : Sees it i ws) {r : Out σ I} (run : s.on it a i d = ok r) :
    r.1 = .Ok true ∧ Means m0 r.state o' ∧ Sees it r.2.2.2.2.1 ws' ∨ r.1 ≠ .Ok true := by
  have so {o' ws'} (h : Reads it m0 o' ws' r) : r.1 = .Ok true ∧ Means m0 r.state o' ∧ Sees it r.2.2.2.2.1 ws' ∨ r.1 ≠ .Ok true := by
    rcases h with h | ⟨e,h⟩
    · exact .inl h
    · exact .inr (by rw [h]; simp)
  cases k with
  | file n h => exact so (file_word it i d s M n h t c run)
  | quiet k => exact so (quiet_word it i d s M k t c run)
  | flag k => exact so (flag_ok it i d s M k t c run)
  | value k v =>
    by_cases g : w ∈ kept
    · exact so (kept_ok it i d s M k g v t c run)
    by_cases g : w ∈ parsed
    · exact so (parsed_ok it i d s M k g v t c run)
    by_cases g : w ∈ listNames
    · exact .inr (by rw [list_word it i d s g t run]; simp)
    obtain ⟨b,j,n,u,c⟩ := c
    have all : w ∈ MachoLink.Options.values.map Prod.fst := List.mem_map.mpr ⟨_,k,rfl⟩
    have all : w = "-force_load" ∨ w ∈ ["-dylib_current_version","-current_version"] ∨ w ∈ ["-dylib_compatibility_version","-compatibility_version"] := by
      have rest_ : ∀ w ∈ MachoLink.Options.values.map Prod.fst, w ∈ kept ∨ w ∈ parsed ∨ w ∈ listNames ∨ w = "-force_load" ∨
          w ∈ ["-dylib_current_version","-current_version"] ∨ w ∈ ["-dylib_compatibility_version","-compatibility_version"] := by decide +kernel
      have := rest_ w all
      tauto
    simp only [List.mem_cons,List.not_mem_nil,or_false] at all
    rcases all with rfl | (rfl | rfl) | (rfl | rfl) <;>
      simp only [MachoLink.Options.values,List.mem_cons,Prod.mk.injEq,String.reduceEq,false_and,false_or,or_false,true_and,List.not_mem_nil] at k <;> subst k
    · cases v
      exact so (force_load it i d s M t ⟨b,j,n,u,c⟩ run)
    · obtain ⟨m,z,rfl⟩ := gives v
      exact so ((version_option it i d s M z t n u c run).1 (by simp))
    · obtain ⟨m,z,rfl⟩ := gives v
      exact so ((version_option it i d s M z t n u c run).1 (by simp))
    · obtain ⟨m,z,rfl⟩ := gives v
      exact so ((version_option it i d s M z t n u c run).2 (by simp))
    · obtain ⟨m,z,rfl⟩ := gives v
      exact so ((version_option it i d s M z t n u c run).2 (by simp))
  | pair k => exact so (pair_word it i d s M k t c run)
  | platform p v => exact so (platform_word it i d s M p v t c run)
  | «alias» => exact so (alias_word it i d s M t c run)
  | library k => exact so (library_word it i d s M k t c run)
  | joined k n1 n2 n3 => exact so (named_word it i d s M k n1 n2 n3 t c run)
  | directory n => exact so (directory_word it i d s M n t c run)
  | framework n => exact so (framework_word it i d s M n t c run)
  | level n => exact so (level_word it i d s M n t c run)
  | threads =>
    rcases threads_word it i d s M t c run with h | h
    · exact so h
    · exact .inr (by rw [h]; simp)
end

/-- The words of a command. -/
def Spelled (s : Slice Str) (ws : List String) : Prop := List.Forall₂ Text s.val ws

variable (copy : core.marker.Copy Str) (d : bald_args_diagnostics.Diagnostics (σ := σ))

/-- `Rest` gives the words of a command. -/
def rest : core.iter.traits.iterator.Iterator (Rest Str) Str := { next := Rest.Insts.CoreIterTraitsIteratorIterator.next copy }

def placed : Place (Rest Str) := { place := Rest.Insts.Bald_args_macho_wordsPlace.place }

theorem at_word (words : Slice Str) (k : Std.Usize) (h : k.val < words.val.length) : Slice.index_usize words k = ok words.val[k.val] := by
  simp [Slice.index_usize,h]

theorem next_place (words : Slice Str) (k : Std.Usize) (h : k.val < words.val.length) :
    ∃ m : Std.Usize, (do let i ← k + 1#usize; ok (some words.val[k.val],({ words := words, «at» := i } : Rest Str))) = ok (some words.val[k.val],⟨words,m⟩) ∧ m.val = k.val+1 := by
  have := words.property
  obtain ⟨m,m1,m2,m3⟩ := adds k 1#usize (by have := words.property; scalar_tac)
  exact ⟨m,by first | simp only [m1,bind_ok,bind_tc_ok] | simp only [lift,Std.Usize.wrapping_add,m2,bind_ok,bind_tc_ok],m3⟩

theorem sees (words : Slice Str) : ∀ (ws : List String) (k : Std.Usize), k.val ≤ words.val.length → List.Forall₂ Text (words.val.drop k.val) ws →
    @Sees _ ⟨fun i => i.words = words ∧ i.at.val = words.val.length⟩ (rest copy) ⟨words,k⟩ ws := by
  intro ws
  induction ws with
  | nil => 
    intro k le h
    have e : words.val.drop k.val = [] := List.forall₂_nil_right_iff.mp h
    have := List.drop_eq_nil_iff.mp e
    refine ⟨⟨rfl,by show k.val = _; omega⟩,⟨words,k⟩,?_⟩
    have : ¬ k < Slice.len words := by simp [Slice.len]; omega
    simp [rest,Rest.Insts.CoreIterTraitsIteratorIterator.next,this]
  | cons w ws step => 
    intro k le h
    cases e : words.val.drop k.val with
    | nil => rw [e] at h; cases h
    | cons a more =>
      rw [e] at h
      cases h with
      | cons t h =>
        have inside : k.val < words.val.length := by
          by_contra out; rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
        have at_ : a = words.val[k.val] ∧ more = words.val.drop (k.val+1) := by
          rw [List.drop_eq_getElem_cons inside,List.cons.injEq] at e
          exact ⟨e.1.symm,e.2.symm⟩
        obtain ⟨m,m1,m2⟩ := next_place words k inside
        refine ⟨a,⟨words,m⟩,?_,t,step m (by omega) (by rw [m2,← at_.2]; exact h)⟩
        have : k < Slice.len words := by simp [Slice.len]; omega
        simp only [rest,Rest.Insts.CoreIterTraitsIteratorIterator.next,this,↓reduceIte,at_word words k inside,bind_ok,bind_tc_ok,m1]
        rw [at_.1]

/-- How far the iterator is. -/
theorem seen {words : Slice Str} : ∀ {ws : List String} {i : Rest Str}, @Sees _ ⟨fun i => i.words = words ∧ i.at.val = words.val.length⟩ (rest copy) i ws →
    i.words = words ∧ i.at.val + ws.length = words.val.length
  | [], i, h => ⟨h.1.1,by simpa using h.1.2⟩
  | w::ws, i, h => by
    obtain ⟨a,j,n,_,h⟩ := h
    obtain ⟨e1,e2⟩ := seen h
    simp only [rest,Rest.Insts.CoreIterTraitsIteratorIterator.next] at n
    split at n
    · rename_i less
      have inside : i.at.val < i.words.val.length := by simpa [Slice.len] using less
      obtain ⟨m,m1,m2⟩ := next_place i.words i.at inside
      simp only [at_word _ _ inside,bind_ok,bind_tc_ok] at n
      cases given (m1.symm.trans n)
      refine ⟨e1,?_⟩
      simp only at e2
      simp only [List.length_cons]
      omega
    · cases given n

theorem words_ok {words : Slice Str} {ws : List String} (spelled : Spelled words ws) {s : State σ} {o o' : MachoLink.Options} {m0 : MachoArgs (σ := σ)} (M : Means m0 s o)
    (accepted : o.from_ ws.length ws = .ok o') {q} (run : read (rest copy) placed ⟨words,0#usize⟩ d s.input s.common s.link s.dynamic s.macho s.versions = ok q)
    (whole : q.1 = Slice.len words) : Means m0 ⟨q.2.1,q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.2.2.2.2.2.2,q.2.2.2.1⟩ o' := by
  let _ : Ends (Rest Str) := ⟨fun i => i.words = words ∧ i.at.val = words.val.length⟩
  have go : ∀ (n : Nat) (ws : List String) (i : Rest Str) (k : Std.Usize) (s : State σ) (o : MachoLink.Options), Sees (rest copy) i ws → (k.val = i.at.val) →
      Means m0 s o → o.from_ n ws = .ok o' → ∀ {z}, read_loop (rest copy) placed i d s.input s.common s.link s.dynamic s.macho s.versions k = ok z →
      z.2.2.2.2.2.2 = Slice.len words → Means m0 ⟨z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2.1⟩ o' := by
    intro n
    induction n with
    | zero =>
      intro ws i k s o c at_ M acc z run whole
      cases ws with
      | cons => cases acc
      | nil =>
        cases acc
        obtain ⟨_,j,n⟩ := c
        unfold read_loop at run
        rw [LoopRounds.last (y := (s.input,s.common,s.link,s.dynamic,s.macho,s.versions,k)) (by simp only [read_loop.body,n,bind_ok,bind_tc_ok]; rfl)] at run
        rw [← given run]
        exact M
    | succ n step =>
      intro ws i k s o c at_ M acc z run whole
      cases ws with
      | nil =>
        cases acc
        obtain ⟨_,j,n⟩ := c
        unfold read_loop at run
        rw [LoopRounds.last (y := (s.input,s.common,s.link,s.dynamic,s.macho,s.versions,k)) (by simp only [read_loop.body,n,bind_ok,bind_tc_ok]; rfl)] at run
        rw [← given run]
        exact M
      | cons w ws =>
        obtain ⟨⟨o1,ws1⟩,taken_,acc⟩ := reads (m := o.step w ws) acc
        have far := (seen copy c).2
        obtain ⟨a,j,nx,t,c⟩ := c
        unfold read_loop at run
        rw [loop.eq_1] at run
        peel run with b be
        simp only [read_loop.body,nx,bind_ok,bind_tc_ok] at be
        peel be with r e
        have next_ := option_ok (rest copy) j d s M (MachoLink.Options.step_takes taken_) t c e
        obtain ⟨r1,r2,r3,r4,r5,r6,r7,r8⟩ := r
        -- Bald stops before the last word.
        have stop (no : r1 ≠ .Ok true) : z.2.2.2.2.2.2 = k := by
          rcases r1 with y | e'
          · cases y with
            | true => exact absurd rfl no
            | false =>
              simp at be
              subst be
              simp at run; rw [← run]
          · simp at be
            subst be
            simp at run; rw [← run]
        rcases next_ with ⟨y,M,c⟩ | no
        · simp only at y
          subst y
          simp [placed,Rest.Insts.Bald_args_macho_wordsPlace.place] at be
          subst be
          exact step ws1 r5 r5.at ⟨r2,r3,r6,r7,r8,r4⟩ o1 c rfl M acc run whole
        · have := stop no
          rw [this] at whole
          have := congrArg UScalar.val whole
          simp [Slice.len] at this
          simp only [List.length_cons] at far
          omega
  unfold read at run
  peel run with z ze
  rw [← given run] at whole ⊢
  exact go _ _ _ _ _ _ (sees copy words ws 0#usize (Nat.zero_le _) (by show List.Forall₂ Text (words.val.drop 0) ws; rw [List.drop_zero]; exact spelled)) rfl M accepted ze whole
#print axioms words_ok

/-- The same from the state that the parser begins with. `common'` has the settings that the parser changes before the first word. -/
theorem command_ok {words : Slice Str} {ws : List String} (spelled : Spelled words ws) {input : InputState} {common common' : CommonState (σ := σ)} {link : ElfLinkState}
    {dynamic : ElfDynamicState (σ := σ)} {macho : MachoArgs (σ := σ)} {versions : DylibVersions}
    (h1 : InputState.Insts.CoreDefaultDefault.default = ok input) (h2 : CommonState.Insts.CoreDefaultDefault.default = ok common)
    (h3 : ElfDynamicState.Insts.CoreDefaultDefault.default = ok dynamic) (h4 : MachoArgs.Insts.CoreDefaultDefault.default = ok macho)
    (h5 : DylibVersions.Insts.CoreDefaultDefault.default = ok versions) (args : common'.args = common.args) (mode : common'.mode = common.mode)
    {o : MachoLink.Options} (accepted : ({} : MachoLink.Options).from_ ws.length ws = .ok o) {q}
    (run : read (rest copy) placed ⟨words,0#usize⟩ d input common' link dynamic { macho with ld64_syntax := true } versions = ok q) (whole : q.1 = Slice.len words) :
    Means { macho with ld64_syntax := true } ⟨q.2.1,q.2.2.1,q.2.2.2.2.1,q.2.2.2.2.2.1,q.2.2.2.2.2.2,q.2.2.2.1⟩ o :=
  words_ok copy d spelled (start_ok h1 h2 h3 h4 h5 args mode) accepted run whole
#print axioms command_ok

end bald_args_macho_words
