import MachoLinkBaldStubMeans

/-! The Lean linker makes the same library of a stub's tree as Bald. -/
namespace MachoLink.Bald.Stub
open CoreLink Read Yaml
set_option linter.unusedSimpArgs false

/-- The link that Bald reads for is the one that the Lean linker reads for. -/
structure Fitting (want : Wanted) (a : Aim) : Prop where
  cpu : a.cpu = archName want.arch
  platform : platformNames.lookup a.platform = some want.platform

/-! Targets -/

theorem lookup_mem {α} {k : String} {v : α} : ∀ {rows : List (String × α)}, rows.lookup k = some v → (k,v) ∈ rows
  | (k',v')::rows, h => by
    rw [List.lookup_cons] at h
    cases e : (k == k') with
    | true => rw [e] at h; cases h; rw [show k = k' by simpa using e]; exact List.mem_cons_self
    | false => rw [e] at h; exact List.mem_cons_of_mem _ (lookup_mem h)

theorem platform_is {p q : String} {n : Nat} (h : platformNames.lookup p = some n) : ((platformNames.lookup q).getD 0 == n) = (q == p) := by
  have one : ∀ x ∈ platformNames, ∀ y ∈ platformNames, x.2 = y.2 → x = y := by decide +kernel
  have zero : ∀ x ∈ platformNames, x.2 ≠ 0 := by decide +kernel
  have m := lookup_mem h
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · cases e : platformNames.lookup q with
    | none => intro x; exact absurd x.symm (zero _ m)
    | some k => intro x; exact congrArg Prod.fst (one _ (lookup_mem e) _ m x)
  · rintro rfl; rw [h]; rfl

theorem cpu_is {arch : Arch} {w : String} : (family arch).contains (archOf w) = hasCpu (archName arch) w := by
  unfold hasCpu
  generalize archOf w = x
  apply Bool.eq_iff_iff.mpr
  cases arch <;> simp only [family,archName,familyOf,List.contains_cons,List.contains_nil,Bool.or_false,Bool.or_eq_true,beq_iff_eq]
  all_goals
    by_cases h1 : x = "arm64e"
    · subst h1; decide
    by_cases h2 : x = "arm64e.x1"
    · subst h2; decide
    by_cases h3 : x = "x86_64h"
    · subst h3; decide
    simp [h1,h2,h3]

theorem ok_require {b : Bool} {m} {x : Unit} (h : require b m = .ok x) : b = true := by
  unfold require at h
  cases b with
  | true => rfl
  | false => cases h

theorem while_all {p : Char → Bool} : ∀ {l : List Char}, (∀ c ∈ l, p c = true) → l.takeWhile p = l
  | [], _ => rfl
  | c::l, h => by rw [List.takeWhile_cons,h c List.mem_cons_self,while_all fun c m => h c (List.mem_cons_of_mem _ m)]; rfl

theorem target_is {w : String} {t : Read.Slice} (h : readTarget w = .ok t) : t = (archOf w,(platformNames.lookup (platformOf w)).getD 0) ∧ w.toList.contains '-' = true := by
  unfold readTarget at h
  simp only at h
  obtain ⟨_,h1,h⟩ := ok_split h
  obtain ⟨_,_,h⟩ := ok_split h
  cases h
  refine ⟨rfl,?_⟩
  have h1 := ok_require h1
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.isEmpty_eq_false_iff] at h1
  have h2 := h1.2
  refine Decidable.byContradiction fun no => h2 ?_
  have all : w.toList.takeWhile (· != '-') = w.toList := by
    refine while_all fun c m => ?_
    simp only [List.contains_iff_mem] at no
    simp only [bne_iff_ne]
    rintro rfl; exact no m
  rw [all]; simp

/-- Whether something for one target is for the link. -/
theorem runs_is {want a} (fit : Fitting want a) {implicit : Bool} {st : Read.Stub} {w : String} {t : Read.Slice} (h : readTarget w = .ok t) :
    st.runs want implicit t = (isExact a.cpu a.platform implicit w || hasCpu a.cpu w && exemptName st.installName) := by
  obtain ⟨rfl,dash⟩ := target_is h
  unfold Stub.runs isExact exemptName
  have c : ((want.platform == 6) = (a.platform == "maccatalyst")) := by
    have := platform_is (p := "maccatalyst") (q := a.platform) (n := 6) (by decide +kernel)
    rw [fit.platform] at this; exact this
  have e : (a.platform == "") = false := by
    cases x : (a.platform == "") with
    | false => rfl
    | true => have := fit.platform; rw [show a.platform = "" by simpa using x] at this; rw [show platformNames.lookup "" = none by decide +kernel] at this; cases this
  rw [cpu_is,fit.cpu]
  simp only
  rw [platform_is fit.platform,platform_is (p := "macos") (n := 1) (by decide +kernel),c,dash,e]
  cases hasCpu (archName want.arch) w <;> cases (platformOf w == a.platform) <;> cases implicit <;> cases (platformOf w == "macos") <;> cases (a.platform == "maccatalyst") <;> simp

/-! Lists -/

theorem mapM_nil {α β : Type} {f : α → Result β} : [].mapM f = Except.ok [] := rfl

theorem mapM_cons_ok {α β : Type} {f : α → Result β} {x : α} {xs : List α} {ys : List β} (h : (x::xs).mapM f = .ok ys) : ∃ y zs, f x = .ok y ∧ xs.mapM f = .ok zs ∧ ys = y::zs := by
  rw [List.mapM_cons] at h
  obtain ⟨y,e,h⟩ := ok_split h
  obtain ⟨zs,e',h⟩ := ok_split h
  cases h
  exact ⟨y,zs,e,e',rfl⟩

theorem mapM_mem {α β : Type} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys → (∀ y ∈ ys, ∃ x ∈ xs, f x = .ok y) ∧ ∀ x ∈ xs, ∃ y ∈ ys, f x = .ok y
  | [], ys, h => by cases h; simp
  | x::xs, ys, h => by
    obtain ⟨y,zs,e,e',rfl⟩ := mapM_cons_ok h
    obtain ⟨i,j⟩ := mapM_mem e'
    constructor
    · intro y' m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨x,List.mem_cons_self,e⟩
      · obtain ⟨x',m,e⟩ := i y' m; exact ⟨x',List.mem_cons_of_mem _ m,e⟩
    · intro x' m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨y,List.mem_cons_self,e⟩
      · obtain ⟨y',m,e⟩ := j x' m; exact ⟨y',List.mem_cons_of_mem _ m,e⟩

/-- The texts of a list that may be missing. -/
def wordsOf (v : Option Node) : List String := (v.bind texts).getD []

theorem words_is {key : String} : ∀ {xs : List Node} {ws}, xs.mapM (Node.string key) = Except.ok ws → texts (.list xs) = some ws := by
  intro xs
  unfold texts
  induction xs with
  | nil => intro ws h; cases h; rfl
  | cons x xs ih =>
    intro ws h
    obtain ⟨w,zs,e,e',rfl⟩ := mapM_cons_ok h
    cases x with
    | text t => cases e; have := ih e'; simp only [List.mapM_cons] at this ⊢; rw [this]; rfl
    | list => cases e
    | table => cases e

theorem items_is {rows : List (String × Node)} {key : String} {xs} (h : (Node.table rows).items key = .ok xs) :
    xs = [] ∧ (rows.lookup key = none ∨ rows.lookup key = some (.text "")) ∨ rows.lookup key = some (.list xs) := by
  unfold Node.items at h
  simp only [Node.get?] at h
  split at h
  · cases h; exact .inl ⟨rfl,.inl (by assumption)⟩
  · cases h; exact .inl ⟨rfl,.inr (by assumption)⟩
  · cases h; exact .inr (by assumption)
  · cases h

theorem strings_is {rows : List (String × Node)} {key : String} {ws} (h : (Node.table rows).strings key = .ok ws) : ws = wordsOf (rows.lookup key) := by
  unfold Node.strings at h
  obtain ⟨xs,e,h⟩ := ok_split h
  rcases items_is e with ⟨rfl,e | e⟩ | e
  · cases h; rw [e]; rfl
  · cases h; rw [e]; rfl
  · rw [e]; unfold wordsOf; rw [Option.bind_some,words_is h]; rfl

theorem mem_lookup {rows : List (String × Node)} (d : Distinct rows) {k v} : (k,v) ∈ rows ↔ rows.lookup k = some v := by
  refine ⟨fun m => ?_,lookup_mem⟩
  induction rows with
  | nil => cases m
  | cons r rows ih =>
    obtain ⟨k',v'⟩ := r
    unfold Distinct at d ih
    rw [List.map_cons,List.nodup_cons] at d
    rcases List.mem_cons.mp m with e | m
    · cases e; exact look_same
    · rw [look_other (by rintro rfl; exact d.1 (List.mem_map.mpr ⟨_,m,rfl⟩))]; exact ih d.2 m

theorem each_known {allowed : List String} : ∀ {keys : List String}, (forIn keys PUnit.unit fun key _ => do
      let _ ← require (allowed.contains key) s!"unknown key {key}"
      pure (ForInStep.yield PUnit.unit) : Result PUnit) = Except.ok PUnit.unit → ∀ k ∈ keys, k ∈ allowed
  | [], _, _, m => by cases m
  | k0::keys, h, k, m => by
    rw [List.forIn_cons] at h
    obtain ⟨x,e,h⟩ := ok_split h
    obtain ⟨_,r,e⟩ := ok_split e
    cases e
    rcases List.mem_cons.mp m with rfl | m
    · simpa using ok_require r
    · exact each_known h k m

theorem known_is {rows : List (String × Node)} {allowed} {u : Unit} (h : known (.table rows) allowed = .ok u) {k v} (m : (k,v) ∈ rows) : k ∈ allowed := by
  unfold known at h
  obtain ⟨keys,e,h⟩ := ok_split h
  cases e
  obtain ⟨_,h,_⟩ := ok_split h
  exact each_known h k (List.mem_map_of_mem (f := Prod.fst) m)

/-! Entries -/

theorem aims_is {key : String} (i : isAim key) : ∀ {e : List (String × Node)}, (∀ k v, (k,v) ∈ e → isAim k → k = key) → aims e = (e.lookup key).map fun v => (texts v).getD []
  | [], _ => rfl
  | (k,v)::e, h => by
    have ih := aims_is i (e := e) fun k v m => h k v (List.mem_cons_of_mem _ m)
    unfold aims at ih ⊢
    rw [List.findSome?_cons]
    by_cases x : isAim k
    · obtain rfl := h k v List.mem_cons_self x
      rw [look_same]
      simp only [show (k = "targets" ∨ k = "archs") = True by simpa [isAim] using x,ite_true,Option.map_some]
    · rw [look_other (by rintro rfl; exact x i)]
      simp only [show (k = "targets" ∨ k = "archs") = False by simpa [isAim] using x,ite_false]
      exact ih

theorem kind_key {ver k kind} (h : kindOf ver k = some kind) : isAim k = false ∧ isLibraries k = false ∧ isClients k = false := by
  unfold kindOf at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | (rename_i e; subst e; decide)
    | (rename_i e _; subst e; decide)

theorem mem_words {rows : List (String × Node)} (d : Distinct rows) {k w} : w ∈ wordsOf (rows.lookup k) ↔ ∃ v ws, (k,v) ∈ rows ∧ texts v = some ws ∧ w ∈ ws := by
  unfold wordsOf
  constructor
  · intro m
    cases e : rows.lookup k with
    | none => rw [e] at m; cases m
    | some v =>
      rw [e] at m
      cases t : texts v with
      | none => simp only [Option.bind_some,t] at m; cases m
      | some ws => simp only [Option.bind_some,t] at m; exact ⟨v,ws,(mem_lookup d).mpr e,t,m⟩
  · rintro ⟨v,ws,m,t,i⟩
    rw [(mem_lookup d).mp m,Option.bind_some,t]; exact i

/-- What the symbols of an entry are. -/
theorem mem_symbols {rows : List (String × Node)} (d : Distinct rows) {ver N sec} (n1 : sec ∉ ignored) (n2 : sec ≠ "parent-umbrella") {x : String} :
    x ∈ rows.flatMap (fun (k,v) => symbols_ ver N sec k v) ↔ ∃ k kind w, kindOf ver k = some kind ∧ w ∈ wordsOf (rows.lookup k) ∧ x ∈ N kind w := by
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨k,v⟩,m,h⟩
    dsimp only at h
    unfold symbols_ at h
    split at h
    · cases h
    split at h
    · rename_i kind ws h1 h2
      obtain ⟨w,i,j⟩ := List.mem_flatMap.mp h
      exact ⟨k,kind,w,h1,(mem_words d).mpr ⟨v,ws,m,h2,i⟩,j⟩
    · cases h
  · rintro ⟨k,kind,w,h1,h2,j⟩
    obtain ⟨v,ws,m,t,i⟩ := (mem_words d).mp h2
    refine ⟨(k,v),m,?_⟩
    dsimp only
    unfold symbols_
    obtain ⟨a1,a2,a3⟩ := kind_key h1
    rw [ite_eq_right (by simp [n1,n2,a1,a2,a3]),h1,t]
    exact List.mem_flatMap.mpr ⟨w,i,j⟩

def weakKey (ver : Nat) : String := if ver = 4 then "weak-symbols" else "weak-def-symbols"

/-- The names that the Lean linker finds in an entry. -/
theorem names_is {rows : List (String × Node)} {weak : String} {objc : String → String} {xs} (h : names (.table rows) weak objc = .ok xs)
    (old : ∀ k ∈ ["global","thread_local","objc_class","objc_eh_type","objc_ivar"], rows.lookup k = none) :
    let L := fun k => wordsOf (rows.lookup k)
    xs = (L "symbols"++(L "objc-classes").map ("_OBJC_CLASS_$_"++objc ·)++(L "objc-classes").map ("_OBJC_METACLASS_$_"++objc ·)++(L "objc-eh-types").map ("_OBJC_EHTYPE_$_"++objc ·)++
      (L "objc-ivars").map ("_OBJC_IVAR_$_"++objc ·)).map (⟨·,false,false⟩)++(L weak).map (⟨·,true,false⟩)++(L "thread-local-symbols").map (⟨·,false,true⟩) := by
  unfold names at h
  have two {k k' : String} {z} (n : rows.lookup k' = none) (e : [k,k'].mapM (Node.table rows).strings = .ok z) : z.flatten = wordsOf (rows.lookup k) := by
    obtain ⟨y,zs,e1,e2,rfl⟩ := mapM_cons_ok e
    obtain ⟨y',zs',e3,e4,rfl⟩ := mapM_cons_ok e2
    cases e4
    rw [strings_is e1,strings_is e3,n]; simp [wordsOf]
  obtain ⟨z1,h1,h⟩ := ok_split h
  obtain ⟨z2,h2,h⟩ := ok_split h
  obtain ⟨z3,h3,h⟩ := ok_split h
  obtain ⟨z4,h4,h⟩ := ok_split h
  obtain ⟨z5,h5,h⟩ := ok_split h
  obtain ⟨z6,h6,h⟩ := ok_split h
  cases h
  dsimp only
  rw [two (old _ (by simp)) h1,two (old _ (by simp)) h2,two (old _ (by simp)) h3,two (old _ (by simp)) h4,two (old _ (by simp)) h5,strings_is h6]

theorem kinds {ver : Nat} (small : ver ≤ 4) {L : String → List String} (eh : ver < 3 → L "objc-eh-types" = []) {P : Kind → String → Prop} :
    (∃ k kind w, kindOf ver k = some kind ∧ w ∈ L k ∧ P kind w) ↔
      (∃ w ∈ L "symbols", P .plain w) ∨ (∃ w ∈ L "thread-local-symbols", P .thread w) ∨ (∃ w ∈ L "objc-classes", P .classes w) ∨ (∃ w ∈ L "objc-ivars", P .variables w) ∨
      (∃ w ∈ L "objc-eh-types", P .types w) ∨ ∃ w ∈ L (weakKey ver), P .weak w := by
  constructor
  · rintro ⟨k,kind,w,h,m,p⟩
    unfold kindOf at h
    split at h
    · rename_i e; subst e; cases h; exact .inl ⟨w,m,p⟩
    split at h
    · rename_i e; subst e; cases h; exact .inr (.inl ⟨w,m,p⟩)
    split at h
    · rename_i e; subst e; cases h; exact .inr (.inr (.inl ⟨w,m,p⟩))
    split at h
    · rename_i e; subst e; cases h; exact .inr (.inr (.inr (.inl ⟨w,m,p⟩)))
    split at h
    · rename_i e; subst e
      split at h
      · cases h; exact .inr (.inr (.inr (.inr (.inl ⟨w,m,p⟩))))
      · cases h
    refine .inr (.inr (.inr (.inr (.inr ?_))))
    split at h
    · rename_i e; subst e
      split at h
      · rename_i v; cases h; exact ⟨w,by unfold weakKey; rw [ite_eq_left v]; exact m,p⟩
      · cases h
    split at h
    · rename_i e; subst e
      split at h
      · rename_i v; cases h; exact ⟨w,by unfold weakKey; rw [ite_eq_right (by omega)]; exact m,p⟩
      · cases h
    · cases h
  · rintro (⟨w,m,p⟩ | ⟨w,m,p⟩ | ⟨w,m,p⟩ | ⟨w,m,p⟩ | ⟨w,m,p⟩ | ⟨w,m,p⟩)
    · exact ⟨_,_,w,by simp [kindOf],m,p⟩
    · exact ⟨_,_,w,by simp [kindOf],m,p⟩
    · exact ⟨_,_,w,by simp [kindOf],m,p⟩
    · exact ⟨_,_,w,by simp [kindOf],m,p⟩
    · have : 3 ≤ ver := by
        rcases Nat.lt_or_ge ver 3 with h | h
        · rw [eh h] at m; cases m
        · exact h
      exact ⟨_,_,w,by simp [kindOf,this],m,p⟩
    · refine ⟨_,_,w,?_,m,p⟩
      unfold weakKey
      split
      · rename_i e; simp [kindOf,e]
      · simp [kindOf,show ver < 4 by omega]

/-- An entry's names are the same for both. -/
theorem entry_names {rows : List (String × Node)} (d : Distinct rows) {ver : Nat} (small : ver ≤ 4) {xs} (h : names (.table rows) (weakKey ver) (bare ver) = .ok xs)
    (old : ∀ k ∈ ["global","thread_local","objc_class","objc_eh_type","objc_ivar"], rows.lookup k = none) (eh : ver < 3 → rows.lookup "objc-eh-types" = none)
    {sec} (n1 : sec ∉ ignored) (n2 : sec ≠ "parent-umbrella") :
    (∀ x, (∃ y ∈ xs, y.name = x) ↔ x ∈ rows.flatMap fun (k,v) => symbols_ ver (·.names ver) sec k v) ∧
    (∀ x, (∃ y ∈ xs, y.name = x ∧ y.weak = true) ↔ x ∈ rows.flatMap fun (k,v) => symbols_ ver (only .weak) sec k v) ∧
    (∀ x, (∃ y ∈ xs, y.name = x ∧ y.threadLocal = true) ↔ x ∈ rows.flatMap fun (k,v) => symbols_ ver (only .thread) sec k v) := by
  have xs_ := names_is h old
  have eh' : ver < 3 → wordsOf (rows.lookup "objc-eh-types") = [] := fun v => by rw [eh v]; rfl
  refine ⟨fun x => ?_,fun x => ?_,fun x => ?_⟩
  all_goals
    rw [mem_symbols d n1 n2,kinds small (L := fun k => wordsOf (rows.lookup k)) eh',xs_]
    simp only [List.mem_append,List.mem_map,Kind.names,only,List.mem_cons,List.not_mem_nil,or_false,ite_true,ite_false,reduceCtorEq,and_false,exists_false,or_false,false_or]
  · constructor
    · rintro ⟨y,(⟨z,((((m | m) | m) | m) | m),rfl⟩ | ⟨z,m,rfl⟩) | ⟨z,m,rfl⟩,rfl⟩
      · exact .inl ⟨_,m,rfl⟩
      · obtain ⟨w,m,rfl⟩ := m; exact .inr (.inr (.inl ⟨w,m,.inl rfl⟩))
      · obtain ⟨w,m,rfl⟩ := m; exact .inr (.inr (.inl ⟨w,m,.inr rfl⟩))
      · obtain ⟨w,m,rfl⟩ := m; exact .inr (.inr (.inr (.inr (.inl ⟨w,m,rfl⟩))))
      · obtain ⟨w,m,rfl⟩ := m; exact .inr (.inr (.inr (.inl ⟨w,m,rfl⟩)))
      · exact .inr (.inr (.inr (.inr (.inr ⟨_,m,rfl⟩))))
      · exact .inr (.inl ⟨_,m,rfl⟩)
    · rintro (⟨w,m,rfl⟩ | ⟨w,m,rfl⟩ | ⟨w,m,rfl | rfl⟩ | ⟨w,m,rfl⟩ | ⟨w,m,rfl⟩ | ⟨w,m,rfl⟩)
      · exact ⟨_,.inl (.inl ⟨_,.inl (.inl (.inl (.inl m))),rfl⟩),rfl⟩
      · exact ⟨_,.inr ⟨_,m,rfl⟩,rfl⟩
      · exact ⟨_,.inl (.inl ⟨_,.inl (.inl (.inl (.inr ⟨w,m,rfl⟩))),rfl⟩),rfl⟩
      · exact ⟨_,.inl (.inl ⟨_,.inl (.inl (.inr ⟨w,m,rfl⟩)),rfl⟩),rfl⟩
      · exact ⟨_,.inl (.inl ⟨_,.inr ⟨w,m,rfl⟩,rfl⟩),rfl⟩
      · exact ⟨_,.inl (.inl ⟨_,.inl (.inr ⟨w,m,rfl⟩),rfl⟩),rfl⟩
      · exact ⟨_,.inl (.inr ⟨_,m,rfl⟩),rfl⟩
  · constructor
    · rintro ⟨y,(⟨z,_,rfl⟩ | ⟨z,m,rfl⟩) | ⟨z,_,rfl⟩,rfl,w⟩
      · cases w
      · exact ⟨_,m,rfl⟩
      · cases w
    · rintro ⟨w,m,rfl⟩; exact ⟨_,.inl (.inr ⟨_,m,rfl⟩),rfl,rfl⟩
  · constructor
    · rintro ⟨y,(⟨z,_,rfl⟩ | ⟨z,_,rfl⟩) | ⟨z,m,rfl⟩,rfl,w⟩
      · cases w
      · cases w
      · exact ⟨_,m,rfl⟩
    · rintro ⟨w,m,rfl⟩; exact ⟨_,.inr ⟨_,m,rfl⟩,rfl,rfl⟩

/-! What is for the link -/

theorem any_runs {want a} (fit : Fitting want a) {implicit : Bool} {st : Read.Stub} : ∀ {ws : List String} {ts}, ws.mapM readTarget = .ok ts →
    ts.any (st.runs want implicit) = (ws.any (isExact a.cpu a.platform implicit) || ws.any (hasCpu a.cpu) && exemptName st.installName)
  | [], ts, h => by cases h; rfl
  | w::ws, ts, h => by
    obtain ⟨t,ts',e,e',rfl⟩ := mapM_cons_ok h
    rw [List.any_cons,List.any_cons,List.any_cons,any_runs fit e',runs_is fit e]
    cases isExact a.cpu a.platform implicit w <;> cases hasCpu a.cpu w <;> cases ws.any (isExact a.cpu a.platform implicit) <;> cases ws.any (hasCpu a.cpu) <;> cases exemptName st.installName <;> rfl

/-- What `applies` and `here` say. -/
theorem ladder {x y : Bool} {n : String} : ((if x then some true else if !y then some false else (some n).map exemptName) = some true) = ((x || y && exemptName n) = true) := by
  cases x <;> cases y <;> simp

theorem targets_is {rows : List (String × Node)} {o} (h : readTargets (.table rows) = .ok o) :
    rows.lookup "targets" = none ∧ o = none ∨ ∃ v ts, rows.lookup "targets" = some v ∧ o = some ts ∧ ((texts v).getD []).mapM readTarget = .ok ts := by
  unfold readTargets at h
  split at h
  · rename_i c
    cases h
    exact .inl ⟨by simpa [Node.get?] using c,rfl⟩
  · rename_i c
    obtain ⟨ws,h1,h⟩ := ok_split h
    obtain ⟨ts,h2,h⟩ := ok_split h
    cases h
    cases e : rows.lookup "targets" with
    | none => exact absurd (show ((Node.table rows).get? "targets").isNone = true by unfold Node.get?; dsimp only; rw [e]; rfl) c
    | some v =>
      rw [strings_is h1,e] at h2
      exact .inr ⟨v,ts,rfl,rfl,h2⟩

/-- An entry is for the link for both. -/
theorem on_four {want a} (fit : Fitting want a) {s : State} {st : Read.Stub} (named : s.name = some st.installName) {e : List (String × Node)} {o}
    (h : readTargets (.table e) = .ok o) (no : ∀ v, ("archs",v) ∉ e) (here : s.here a = some true) : s.on a (aims e) = o.all (·.any (st.runs want s.implicit)) := by
  have key_ : aims e = (e.lookup "targets").map fun v => (texts v).getD [] := aims_is (by decide) fun k v m i => by
    rcases (by simpa [isAim] using i : k = "targets" ∨ k = "archs") with h | h
    · exact h
    · subst h; exact absurd m (no v)
  rw [key_]
  unfold State.on
  rw [here]
  rcases targets_is h with ⟨h1,rfl⟩ | ⟨v,ts,h1,rfl,h2⟩
  · rw [h1]; rfl
  · rw [h1]
    simp only [Option.map_some,Option.all_some,decide_true,Bool.true_and]
    rw [any_runs fit h2]
    unfold State.applies
    rw [named]
    simp only [ladder]
    cases (_ || _ : Bool) <;> rfl

theorem here_four {want a} (fit : Fitting want a) {s : State} {st : Read.Stub} (named : s.name = some st.installName) (none_ : s.platform = none) {ws ts}
    (h : s.targets = some ws) (r : ws.mapM readTarget = .ok ts) : (s.here a = some true) = (ts.any (st.runs want s.implicit) = true) := by
  rw [any_runs fit r]
  unfold State.here
  rw [h,none_,named]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.all_none,Bool.and_true,ladder]

theorem anyone_four {e : List (String × Node)} {o} (h : readTargets (.table e) = .ok o) (no : ∀ v, ("archs",v) ∉ e) : anyone (aims e) = o.all (!·.isEmpty) := by
  have key_ : aims e = (e.lookup "targets").map fun v => (texts v).getD [] := aims_is (by decide) fun k v m i => by
    rcases (by simpa [isAim] using i : k = "targets" ∨ k = "archs") with h | h
    · exact h
    · subst h; exact absurd m (no v)
  rw [key_]
  rcases targets_is h with ⟨h1,rfl⟩ | ⟨v,ts,h1,rfl,h2⟩
  · rw [h1]; rfl
  · rw [h1]
    simp only [Option.map_some,Option.all_some,anyone]
    cases x : (texts v).getD [] with
    | nil => rw [x] at h2; cases h2; rfl
    | cons w ws => rw [x] at h2; obtain ⟨_,_,_,_,rfl⟩ := mapM_cons_ok h2; rfl

/-! Collections -/

theorem mem_distinct {α : Type} [BEq α] [Hashable α] [LawfulBEq α] [LawfulHashable α] {xs : List α} {x : α} : x ∈ Read.distinct xs ↔ x ∈ xs := by
  have go : ∀ (ys : List α) (seen : Std.HashSet α) (out : List α), (∀ y, y ∈ seen ↔ y ∈ out) →
      let r := (forIn ys ((seen,out) : Std.HashSet α × List α) fun x r =>
        if !r.fst.contains x then pure (ForInStep.yield (r.fst.insert x,x::r.snd)) else pure (ForInStep.yield (r.fst,r.snd)) : Id _).run
      ∀ y, y ∈ r.snd ↔ y ∈ out ∨ y ∈ ys := by
    intro ys
    induction ys with
    | nil => intro seen out h r y; simp [r]
    | cons z ys ih =>
      intro seen out h r y
      simp only [r]
      rw [List.forIn_cons]
      cases c : seen.contains z with
      | true =>
        simp only [c,Bool.not_true,Bool.false_eq_true,ite_false,pure_bind]
        rw [ih seen out h y]
        have : z ∈ out := (h z).mp (Std.HashSet.contains_iff_mem.mp c)
        constructor
        · rintro (m | m); exact .inl m; exact .inr (List.mem_cons_of_mem _ m)
        · rintro (m | m)
          · exact .inl m
          · rcases List.mem_cons.mp m with rfl | m
            · exact .inl this
            · exact .inr m
      | false =>
        simp only [c,Bool.not_false,ite_true,pure_bind]
        rw [ih (seen.insert z) (z::out) (fun w => by rw [Std.HashSet.mem_insert,h w,List.mem_cons,beq_iff_eq,eq_comm]) y]
        simp only [List.mem_cons]
        constructor
        · rintro ((m | m) | m); exact .inr (.inl m); exact .inl m; exact .inr (.inr m)
        · rintro (m | m | m); exact .inl (.inr m); exact .inl (.inl m); exact .inr m
  have := go xs {} [] (by simp) x
  simp only [List.not_mem_nil,false_or] at this
  rw [← this]
  unfold Read.distinct
  exact List.mem_reverse

theorem mem_pick {α : Type} {w : Read.Slice → Bool} {xs : List (For α)} {y : α} : y ∈ pick w xs ↔ ∃ z ∈ xs, z.targets.all (·.any w) = true ∧ y ∈ z.items := by
  unfold pick
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z,m,i⟩; exact ⟨z,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,i⟩
  · rintro ⟨z,m,h,i⟩; exact ⟨z,List.mem_filter.mpr ⟨m,h⟩,i⟩

theorem mem_gather {on f rows} {x : String} : x ∈ gather on f nothing rows ↔
    ∃ sec items e, (sec,.list items) ∈ rows ∧ .table e ∈ items ∧ on (aims e) = true ∧ x ∈ e.flatMap fun (k,v) => f sec k v := by
  unfold gather
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨⟨sec,v⟩,m,h⟩
    cases v with
    | text w => simp [ofRow,nothing] at h
    | table => cases h
    | list items =>
      obtain ⟨e,m',h⟩ := List.mem_flatMap.mp h
      cases e with
      | text => cases h
      | list => cases h
      | table e =>
        simp only [ofEntry] at h
        split at h
        · rename_i c; exact ⟨sec,items,e,by simpa using m,m',c,h⟩
        · cases h
  · rintro ⟨sec,items,e,m,m',c,h⟩
    exact ⟨_,List.mem_reverse.mpr m,List.mem_flatMap.mpr ⟨_,m',by simp only [ofEntry]; rw [ite_eq_left c]; exact h⟩⟩

theorem table_known {n : Node} {allowed u} (h : known n allowed = .ok u) : ∃ e, n = .table e := by
  unfold known at h
  obtain ⟨keys,h,_⟩ := ok_split h
  cases n with
  | table e => exact ⟨e,rfl⟩
  | text => cases h
  | list => cases h

theorem distinct_reversed {rows : List (String × Node)} : Distinct rows.reverse ↔ Distinct rows := by
  constructor
  · intro h; have := distinct_reverse h; rwa [List.reverse_reverse] at this
  · exact distinct_reverse

theorem look_reverse {rows : List (String × Node)} (d : Distinct rows) {k} : rows.reverse.lookup k = rows.lookup k := by
  apply Option.ext
  intro v
  rw [← mem_lookup d,← mem_lookup (distinct_reversed.mpr d),List.mem_reverse]

theorem mem_items {rows : List (String × Node)} (d : Distinct rows) {key : String} {xs} (h : (Node.table rows).items key = .ok xs) {x} :
    x ∈ xs ↔ ∃ ys, (key,.list ys) ∈ rows ∧ x ∈ ys := by
  rcases items_is h with ⟨rfl,e⟩ | e
  · constructor
    · intro m; cases m
    · rintro ⟨ys,m,_⟩
      rw [(mem_lookup d).mp m] at e
      rcases e with e | e <;> cases e
  · constructor
    · intro m; exact ⟨xs,(mem_lookup d).mpr e,m⟩
    · rintro ⟨ys,m,i⟩
      rw [(mem_lookup d).mp m] at e
      cases e; exact i

/-! Version 4 -/

def fourKeys : List String := ["tbd-version","targets","uuids","flags","install-name","current-version","compatibility-version",
  "swift-abi-version","parent-umbrella","allowable-clients","reexported-libraries","exports","reexports","undefineds"]
def symbolKeys : List String := ["targets","symbols","objc-classes","objc-eh-types","objc-ivars","weak-symbols","thread-local-symbols"]

def fourExport (e : Node) : Result (For LibraryExport) := do
  known e symbolKeys
  return ⟨← readTargets e,← names e "weak-symbols" id⟩
def fourUmbrella (e : Node) : Result (For String) := do
  known e ["targets","umbrella"]
  let some u := e.get? "umbrella" | throw "missing umbrella"
  return ⟨← readTargets e,[← u.string "umbrella"]⟩

/-- What the Lean linker takes from a stub of version 4. -/
structure Four (rows : List (String × Node)) (st : Read.Stub) : Prop where
  keys : ∀ k v, (k,v) ∈ rows → k ∈ fourKeys
  name_ : rows.lookup "install-name" = some (.text st.installName)
  current : version (.table rows) "current-version" = .ok st.current
  compatibility : version (.table rows) "compatibility-version" = .ok st.compatibility
  targets : ∃ ts, readTargets (.table rows) = .ok (some ts) ∧ st.targets = ts.map (·,0)
  exports : ∃ xs, ["exports","reexports"].mapM (Node.table rows).items = Except.ok xs ∧ xs.flatten.mapM fourExport = Except.ok st.exports
  umbrella : ∃ xs, (Node.table rows).items "parent-umbrella" = Except.ok xs ∧ xs.mapM fourUmbrella = Except.ok st.umbrella
  reexports : entries (.table rows) "reexported-libraries" "libraries" ["targets","libraries"] = .ok st.reexports
  clients : entries (.table rows) "allowable-clients" "clients" ["targets","clients"] = .ok st.clients
  runpaths : st.runpaths = []

theorem four_is {rows : List (String × Node)} {st : Read.Stub} (h : readFour (.table rows) = .ok st) : Four rows st := by
  unfold readFour at h
  obtain ⟨_,h1,h⟩ := ok_split h
  obtain ⟨xs,h3,h⟩ := ok_split h
  obtain ⟨es,h2,h⟩ := ok_split h
  cases n : rows.lookup "install-name" with
  | none => simp only [Node.get?,n] at h; cases h
  | some v =>
  simp only [Node.get?,n] at h
  obtain ⟨o,h4,h⟩ := ok_split h
  cases o with
  | none => cases h
  | some ts =>
  simp only at h
  obtain ⟨ys,h6,h⟩ := ok_split h
  obtain ⟨us,h5,h⟩ := ok_split h
  obtain ⟨name_,h7,h⟩ := ok_split h
  obtain ⟨cur,h8,h⟩ := ok_split h
  obtain ⟨com,h9,h⟩ := ok_split h
  obtain ⟨re,h10,h⟩ := ok_split h
  obtain ⟨cl,h11,h⟩ := ok_split h
  cases h
  cases v with
  | list => cases h7
  | table => cases h7
  | text w =>
  cases h7
  exact ⟨fun k v m => known_is h1 m,n,h8,h9,⟨ts,h4,rfl⟩,⟨xs,h3,h2⟩,⟨ys,h6,h5⟩,h10,h11,rfl⟩

/-- An entry of a list that the Lean linker reads: its keys come once and are all known. -/
theorem entry_at {rows : List (String × Node)} (neat : ∀ r ∈ rows, Neat r) {sec items e} (n : sec ∉ ignored) (m : (sec,.list items) ∈ rows) (i : .table e ∈ items) : Distinct e :=
  (neat _ m).resolve_left n _ rfl _ i

theorem no_kind {ver N sec} {e : List (String × Node)} (h : ∀ k v, (k,v) ∈ e → kindOf ver k = none) : (e.flatMap fun (k,v) => symbols_ ver N sec k v) = [] := by
  rw [List.flatMap_eq_nil_iff]
  rintro ⟨k,v⟩ m
  dsimp only
  unfold symbols_
  rw [h k v m]
  split <;> rfl

theorem texts_only {items : List Node} {key ws} (h : items.mapM (Node.string key) = Except.ok ws) {e} : Node.table e ∉ items := by
  intro m
  obtain ⟨_,_,x⟩ := (mapM_mem h).2 _ m
  cases x

/-- Only these have entries. -/
theorem sections_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (v : rows.lookup "tbd-version" = some (.text "4"))
    {sec items e} (m : (sec,.list items) ∈ rows) (i : .table e ∈ items) : sec ∈ ignored ∨ sec ∈ ["exports","reexports","parent-umbrella","allowable-clients","reexported-libraries"] := by
  have k := f.keys _ _ m
  have l := (mem_lookup d).mp m
  have ver {key n} (h : version (.table rows) key = .ok n) : sec ≠ key := by
    rintro rfl
    unfold version at h
    simp only [Node.get?,l] at h
    obtain ⟨_,h,_⟩ := ok_split h
    cases h
  simp only [fourKeys,List.mem_cons,List.not_mem_nil,or_false] at k
  rcases k with h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · subst h; rw [v] at l; cases l
  · subst h
    obtain ⟨ts,h,_⟩ := f.targets
    unfold readTargets at h
    split at h
    · cases h
    obtain ⟨ws,h,_⟩ := ok_split h
    unfold Node.strings at h
    obtain ⟨xs,h1,h⟩ := ok_split h
    rcases items_is h1 with ⟨_,x | x⟩ | x <;> rw [x] at l <;> cases l
    exact absurd i (texts_only h)
  · exact .inl (by rw [h]; decide)
  · exact .inl (by rw [h]; decide)
  · subst h; rw [f.name_] at l; cases l
  · exact absurd h (ver f.current)
  · exact absurd h (ver f.compatibility)
  · exact .inl (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inr (by rw [h]; decide)
  · exact .inl (by rw [h]; decide)

/-- What the first four sections of exports say. -/
theorem symbols_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r) (v : rows.lookup "tbd-version" = some (.text "4"))
    {on : Option (List String) → Bool} {w : Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all (·.any w))
    {N : Kind → String → List String} {Q : LibraryExport → Prop} {x : String}
    (rel : ∀ e xs sec, Distinct e → names (.table e) "weak-symbols" id = .ok xs → (∀ k v, (k,v) ∈ e → k ∈ symbolKeys) → sec ∉ ignored → sec ≠ "parent-umbrella" →
      ((∃ y ∈ xs, Q y) ↔ x ∈ e.flatMap fun (k,v) => symbols_ 4 N sec k v)) :
    x ∈ gather on (symbols_ 4 N) nothing rows ↔ ∃ y ∈ pick w st.exports, Q y := by
  obtain ⟨xs,h1,h2⟩ := f.exports
  obtain ⟨a,xs1,e1,h3,rfl⟩ := mapM_cons_ok h1
  obtain ⟨b,xs2,e2,h4,rfl⟩ := mapM_cons_ok h3
  cases h4
  have flat : (a::b::List.reverse []).flatten = a++b := by simp
  rw [flat] at h2
  -- Both read the same entry.
  have one {e z} (h : fourExport (.table e) = .ok z) : ∃ xs, readTargets (.table e) = .ok z.targets ∧ names (.table e) "weak-symbols" id = .ok xs ∧ z.items = xs ∧ ∀ k v, (k,v) ∈ e → k ∈ symbolKeys := by
    unfold fourExport at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    exact ⟨xs,t,n,rfl,fun _ _ m => known_is k m⟩
  rw [mem_gather]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    by_cases n1 : sec ∈ ignored
    · have := symbols_idle (v := 4) (names := N) sec n1
      simp only [this] at h
      obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
      cases h
    have use (key : String) (k : sec = key) {xs} (e1 : (Node.table rows).items key = .ok xs) (sub : ∀ y ∈ xs, y ∈ a++b) (n2 : key ≠ "parent-umbrella") : ∃ y ∈ pick w st.exports, Q y := by
      subst k
      obtain ⟨z,mz,hz⟩ := (mapM_mem h2).2 _ (sub _ ((mem_items d e1).mpr ⟨items,m,i⟩))
      obtain ⟨xs,r1,r2,r3,r4⟩ := one hz
      obtain ⟨y,my,q⟩ := (rel e xs sec (entry_at neat n1 m i) r2 r4 n1 n2).mpr h
      refine ⟨y,mem_pick.mpr ⟨z,mz,?_,r3 ▸ my⟩,q⟩
      rw [← same e _ r1 (fun v m => absurd (r4 _ _ m) (by decide))]; exact o
    have other {key what} {zs : List (For String)} (k : sec = key) (h' : entries (.table rows) key what ["targets",what] = .ok zs) (no : ∀ k ∈ ["targets",what], kindOf 4 k = none) (ne : (["targets",what] : List String).isEmpty = false) : False := by
      subst k
      unfold entries at h'
      obtain ⟨ys,h1,h'⟩ := ok_split h'
      obtain ⟨z,_,h'⟩ := (mapM_mem h').2 _ ((mem_items d h1).mpr ⟨items,m,i⟩)
      obtain ⟨_,k,_⟩ := ok_split (α := Unit) h'
      rw [no_kind fun k' v' m => no _ (known_is k m)] at h
      cases h
    rcases (sections_four f d v m i).resolve_left n1 |> (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ·) with k | k | k | k | k
    · exact use _ k e1 (fun y m => List.mem_append.mpr (.inl m)) (by decide)
    · exact use _ k e2 (fun y m => List.mem_append.mpr (.inr m)) (by decide)
    · subst k
      obtain ⟨⟨k,v⟩,_,h⟩ := List.mem_flatMap.mp h
      simp [symbols_] at h
    · exact (other k f.clients (by decide) rfl).elim
    · exact (other k f.reexports (by decide) rfl).elim
  · rintro ⟨y,my,q⟩
    obtain ⟨z,mz,o,i⟩ := mem_pick.mp my
    obtain ⟨n,mn,hz⟩ := (mapM_mem h2).1 _ mz
    have hz' := hz
    unfold fourExport at hz'
    obtain ⟨_,k,_⟩ := ok_split hz'
    obtain ⟨e,rfl⟩ := table_known k
    obtain ⟨xs,r1,r2,r3,r4⟩ := one hz
    have o' : on (aims e) = true := by rw [same e _ r1 (fun v m => absurd (r4 _ _ m) (by decide))]; exact o
    rcases List.mem_append.mp mn with m | m
    · obtain ⟨ys,m,i'⟩ := (mem_items d e1).mp m
      exact ⟨_,ys,e,m,i',o',(rel e xs "exports" (entry_at neat (by decide) m i') r2 r4 (by decide) (by decide)).mp ⟨y,r3 ▸ i,q⟩⟩
    · obtain ⟨ys,m,i'⟩ := (mem_items d e2).mp m
      exact ⟨_,ys,e,m,i',o',(rel e xs "reexports" (entry_at neat (by decide) m i') r2 r4 (by decide) (by decide)).mp ⟨y,r3 ▸ i,q⟩⟩

/-- What a part of an entry's keys lists. -/
structure Listed (f : Part) (g : String → Bool) : Prop where
  found : ∀ {sec k v x}, x ∈ f sec k v → sec ∉ ignored ∧ sec ≠ "parent-umbrella" ∧ g k = true ∧ ∃ ws, texts v = some ws ∧ x ∈ ws
  all : ∀ {sec k v ws x}, sec ∉ ignored → sec ≠ "parent-umbrella" → g k = true → texts v = some ws → x ∈ ws → x ∈ f sec k v

theorem listed_libraries : Listed libraries_ isLibraries := by
  constructor
  · intro sec k v x h
    unfold libraries_ at h
    split at h
    · cases h
    rename_i c
    cases t : texts v with
    | none => rw [t] at h; cases h
    | some ws => rw [t] at h; exact ⟨fun m => c (.inl m),fun m => c (.inr (.inl m)),by simpa using fun m => c (.inr (.inr (.inr m))),ws,rfl,h⟩
  · intro sec k v ws x n1 n2 g t m
    unfold libraries_
    have : isAim k = false := by
      cases a : isAim k with
      | false => rfl
      | true =>
        rcases (by simpa [isAim] using a : k = "targets" ∨ k = "archs") with rfl | rfl <;> cases g
    rw [ite_eq_right (by simp [n1,n2,g,this]),t]; exact m

theorem listed_clients : Listed clients_ isClients := by
  constructor
  · intro sec k v x h
    unfold clients_ at h
    split at h
    · cases h
    rename_i c
    cases t : texts v with
    | none => rw [t] at h; cases h
    | some ws => rw [t] at h; exact ⟨fun m => c (.inl m),fun m => c (.inr (.inl m)),by simpa using fun m => c (.inr (.inr (.inr (.inr m)))),ws,rfl,h⟩
  · intro sec k v ws x n1 n2 g t m
    unfold clients_
    have : isAim k = false ∧ isLibraries k = false := by
      rcases (by simpa [isClients] using g : k = "clients" ∨ k = "allowable-clients" ∨ k = "allowed-clients") with rfl | rfl | rfl <;> decide
    rw [ite_eq_right (by simp [n1,n2,g,this]),t]; exact m

/-- An entry of a list of libraries or clients. -/
def Named_ (what : String) (e : List (String × Node)) (z : For String) : Prop :=
  readTargets (.table e) = .ok z.targets ∧ z.items = wordsOf (e.lookup what) ∧ ∀ k v, (k,v) ∈ e → k ∈ ["targets",what]

theorem entries_is {rows : List (String × Node)} {key what} {zs : List (For String)} (h : entries (.table rows) key what ["targets",what] = .ok zs) :
    ∃ xs, (Node.table rows).items key = .ok xs ∧ (∀ z ∈ zs, ∃ e, .table e ∈ xs ∧ Named_ what e z) ∧ ∀ e, .table e ∈ xs → ∃ z ∈ zs, Named_ what e z := by
  unfold entries at h
  obtain ⟨xs,h1,h⟩ := ok_split h
  refine ⟨xs,h1,fun z m => ?_,fun e m => ?_⟩
  · obtain ⟨n,mn,h⟩ := (mapM_mem h).1 _ m
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    obtain ⟨e,rfl⟩ := table_known k
    exact ⟨e,mn,t,strings_is n,fun _ _ m => known_is k m⟩
  · obtain ⟨z,mz,h⟩ := (mapM_mem h).2 _ m
    simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false] at h
    obtain ⟨_,k,h⟩ := ok_split h
    obtain ⟨o,t,h⟩ := ok_split h
    obtain ⟨xs,n,h⟩ := ok_split h
    cases h
    exact ⟨_,mz,t,strings_is n,fun _ _ m => known_is k m⟩

/-- What a list of libraries or clients says. -/
theorem entries_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r) (v : rows.lookup "tbd-version" = some (.text "4"))
    {on : Option (List String) → Bool} {P : List Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all P)
    {part : Part} {g : String → Bool} (l : Listed part g) {key what} {zs : List (For String)} (h : entries (.table rows) key what ["targets",what] = .ok zs)
    (g1 : g what = true) (g2 : ∀ k ∈ symbolKeys, g k = false) (what_ : "archs" ∉ ["targets",what]) (kn : key ∉ ignored ∧ key ≠ "parent-umbrella")
    (g3 : key = "allowable-clients" ∧ g "libraries" = false ∨ key = "reexported-libraries" ∧ g "clients" = false) {x : String} :
    x ∈ gather on part nothing rows ↔ ∃ z ∈ zs, z.targets.all P = true ∧ x ∈ z.items := by
  have g0 : g "targets" = false := g2 _ (by decide)
  obtain ⟨xs,h1,i1,i2⟩ := entries_is h
  rw [mem_gather]
  constructor
  · rintro ⟨sec,items,e,m,i,o,h⟩
    obtain ⟨⟨k,w⟩,mk,h⟩ := List.mem_flatMap.mp h
    obtain ⟨n1,n2,gk,ws,t,mw⟩ := l.found h
    have refuse {ks : List String} (all : ∀ k v, (k,v) ∈ e → k ∈ ks) (no : ∀ k ∈ ks, g k = false) : False := by rw [no k (all _ _ mk)] at gk; cases gk
    have here (e0 : sec = key) : ∃ z ∈ zs, z.targets.all P = true ∧ x ∈ z.items := by
      subst e0
      obtain ⟨z,mz,t1,t2,t3⟩ := i2 e ((mem_items d h1).mpr ⟨items,m,i⟩)
      refine ⟨z,mz,by rw [← same e _ t1 fun v m => what_ (t3 _ _ m)]; exact o,?_⟩
      rw [t2]
      refine (mem_words (entry_at neat n1 m i)).mpr ⟨w,ws,?_,t,mw⟩
      have := t3 _ _ mk
      simp only [List.mem_cons,List.not_mem_nil,or_false] at this
      rcases this with rfl | rfl
      · rw [g0] at gk; cases gk
      · exact mk
    have other {key' what'} {zs' : List (For String)} (e0 : sec = key') (h' : entries (.table rows) key' what' ["targets",what'] = .ok zs') (no : g what' = false) : False := by
      subst e0
      obtain ⟨xs',h1',_,i2'⟩ := entries_is h'
      obtain ⟨z,mz,t1,t2,t3⟩ := i2' e ((mem_items d h1').mpr ⟨items,m,i⟩)
      exact refuse t3 (by simp [g0,no])
    have exports_ {key'} (e0 : sec = key') (k' : key' ∈ ["exports","reexports"]) : False := by
      subst e0
      obtain ⟨ys,h1',h2'⟩ := f.exports
      obtain ⟨zs',mz,e1⟩ := (mapM_mem h1').2 _ k'
      obtain ⟨z,_,h'⟩ := (mapM_mem h2').2 (.table e) (List.mem_flatten.mpr ⟨zs',mz,(mem_items d e1).mpr ⟨items,m,i⟩⟩)
      unfold fourExport at h'
      obtain ⟨_,k,_⟩ := ok_split h'
      exact refuse (fun _ _ m => known_is k m) g2
    rcases (sections_four f d v m i).resolve_left n1 |> (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using ·) with k | k | k | k | k
    · exact (exports_ k (by decide)).elim
    · exact (exports_ k (by decide)).elim
    · exact absurd k n2
    · rcases g3 with ⟨a,b⟩ | ⟨a,b⟩
      · exact here (k.trans a.symm)
      · exact (other k f.clients b).elim
    · rcases g3 with ⟨a,b⟩ | ⟨a,b⟩
      · exact (other k f.reexports b).elim
      · exact here (k.trans a.symm)
  · rintro ⟨z,mz,o,i⟩
    obtain ⟨e,m,t1,t2,t3⟩ := i1 z mz
    obtain ⟨ys,m,i'⟩ := (mem_items d h1).mp m
    rw [t2] at i
    obtain ⟨v,ws,mv,t,mw⟩ := (mem_words (entry_at neat kn.1 m i')).mp i
    exact ⟨key,ys,e,m,i',by rw [same e _ t1 fun v m => what_ (t3 _ _ m)]; exact o,List.mem_flatMap.mpr ⟨_,mv,l.all kn.1 kn.2 g1 t mw⟩⟩

theorem one_key {β : Type} {F : String × Node → List β} {k : String} : ∀ {rows : List (String × Node)}, Distinct rows → (∀ r ∈ rows, r.1 ≠ k → F r = []) →
    rows.flatMap F = match rows.lookup k with | some v => F (k,v) | none => []
  | [], _, _ => rfl
  | (k0,v)::rows, d, h => by
    unfold Distinct at d
    rw [List.map_cons,List.nodup_cons] at d
    rw [List.flatMap_cons]
    by_cases e : k0 = k
    · subst e
      rw [look_same]
      have : rows.flatMap F = [] := by
        rw [List.flatMap_eq_nil_iff]
        intro r m
        exact h r (List.mem_cons_of_mem _ m) fun e => d.1 (List.mem_map.mpr ⟨r,m,e⟩)
      rw [this,List.append_nil]
    · rw [look_other e,h _ List.mem_cons_self e,List.nil_append]
      exact one_key d.2 fun r m => h r (List.mem_cons_of_mem _ m)

theorem umbrella_four {rows : List (String × Node)} {st : Read.Stub} (f : Four rows st) (d : Distinct rows) (neat : ∀ r ∈ rows, Neat r)
    {on : Option (List String) → Bool} {w : Read.Slice → Bool} (same : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → on (aims e) = o.all (·.any w)) :
    gather on umbrella_ covers rows = pick w st.umbrella := by
  obtain ⟨xs,h1,h2⟩ := f.umbrella
  unfold gather
  rw [one_key (k := "parent-umbrella") (distinct_reversed.mpr d),look_reverse d]
  · have items_ : ∀ {xs : List Node} {us}, (∀ e, .table e ∈ xs → Distinct e) → xs.mapM fourUmbrella = Except.ok us → xs.flatMap (ofEntry on umbrella_ "parent-umbrella") = pick w us := by
      intro xs
      induction xs with
      | nil => intro us _ h; cases h; rfl
      | cons x xs ih =>
        intro us de h
        obtain ⟨z,zs,hz,h',e0⟩ := mapM_cons_ok h
        subst e0
        clear h
        unfold fourUmbrella at hz
        obtain ⟨_,k,h⟩ := ok_split hz
        clear hz
        obtain ⟨e,e0⟩ := table_known k
        subst e0
        rw [List.flatMap_cons,ih (fun e m => de e (List.mem_cons_of_mem _ m)) h']
        have ke : ∀ k v, (k,v) ∈ e → k ∈ ["targets","umbrella"] := fun _ _ m => known_is k m
        cases u : e.lookup "umbrella" with
        | none => simp only [Node.get?,u] at h; cases h
        | some v =>
        simp only [Node.get?,u] at h
        obtain ⟨o,t,h⟩ := ok_split h
        obtain ⟨ws,n,h⟩ := ok_split h
        cases h
        cases v with
        | list => cases n
        | table => cases n
        | text v =>
        cases n
        have all : e.flatMap (fun (k,v) => umbrella_ "parent-umbrella" k v) = [ws] := by
          rw [one_key (k := "umbrella") (de e List.mem_cons_self),u]
          · simp [umbrella_,isAim]
          · rintro ⟨k,v⟩ m n
            have := ke _ _ m
            simp only [List.mem_cons,List.not_mem_nil,or_false] at this
            rcases this with rfl | rfl
            · simp [umbrella_,isAim]
            · exact absurd rfl n
        unfold ofEntry pick
        simp only [all,same e _ t fun v m => absurd (ke _ _ m) (by decide),List.filter_cons]
        split <;> simp
    rcases items_is h1 with ⟨rfl,e | e⟩ | e
    · rw [e,← Except.ok.inj h2]; rfl
    · rw [e,← Except.ok.inj h2]; simp [ofRow,pick]
    · rw [e]; exact items_ (fun e' m => entry_at neat (by decide) ((mem_lookup d).mpr e) m) h2
  · rintro ⟨k,v⟩ _ n
    cases v with
    | table => rfl
    | text => simp [ofRow,covers,n]
    | list xs =>
      simp only [ofRow]
      rw [List.flatMap_eq_nil_iff]
      intro x _
      cases x with
      | table e => simp only [ofEntry]; split <;> simp [umbrella_,n]
      | _ => rfl

/-! The whole library -/

/-- The version that a text gives, or 1.0. -/
def Given (v : Option String) (n : Nat) : Prop := match v with | none => n = 0x10000 | some w => readVersion w = .ok n

/-- Bald and the Lean linker have found the same library. -/
structure Agrees (a : Aim) (s : State) (l : Library) : Prop where
  name_ : s.name = some l.installName
  current : Given s.current l.current
  compatibility : Given s.compatibility l.compatibility
  exports : ∀ x, x ∈ s.exports ↔ a.asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x
  weak : ∀ x, x ∈ s.weak ↔ ∃ y ∈ l.exports.toList, y.name = x ∧ y.weak = true
  threads : ∀ x, x ∈ s.threads ↔ a.asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x ∧ y.threadLocal = true
  reexports : ∀ x, x ∈ s.reexports ↔ x ∈ l.reexports
  clients : s.root = true → ∀ x, x ∈ s.clients ↔ x ∈ l.clients
  limited : l.clients ≠ [] → s.limited = true
  umbrella : s.root = true → s.umbrella = l.umbrella

theorem given {rows : List (String × Node)} {key n v} (h : version (.table rows) key = .ok n) (e : rows.lookup key = Option.map .text v) : Given v n := by
  unfold version at h
  simp only [Node.get?] at h
  cases v with
  | none => simp only [e,Option.map_none] at h; cases h; rfl
  | some w =>
    simp only [e,Option.map_some] at h
    obtain ⟨w',h1,h⟩ := ok_split h
    cases h1
    exact h

/-- A library that names a client is limited to those. -/
theorem limited_of {a s t x} (h : Says a s t) (m : x ∈ gather anyone clients_ nothing t.rows) : s.limited = true := by
  obtain ⟨sec,items,e,m,i,o,x⟩ := mem_gather.mp m
  obtain ⟨⟨k,v⟩,mk,x⟩ := List.mem_flatMap.mp x
  have y : "" ∈ gather anyone limits_ nothing t.rows := by
    refine mem_gather.mpr ⟨sec,items,e,m,i,o,List.mem_flatMap.mpr ⟨_,mk,?_⟩⟩
    simp only [clients_] at x
    simp only [limits_]
    split at x
    · cases x
    · rename_i c; rw [ite_eq_right c]; simp
  rw [h.limited]
  cases e : gather anyone limits_ nothing t.rows with
  | nil => rw [e] at y; cases y
  | cons => rfl

theorem bare_four : bare 4 = id := by
  funext s
  unfold bare
  split <;> rfl

theorem Four.turn {rows : List (String × Node)} {st : Read.Stub} (d : Distinct rows) (f : Four rows.reverse st) : Four rows st := by
  have get_ (k : String) : (Node.table rows.reverse).get? k = (Node.table rows).get? k := look_reverse d
  have items_ : (Node.table rows.reverse).items = (Node.table rows).items := by funext k; unfold Node.items; simp only [get_]
  have strings_ : (Node.table rows.reverse).strings = (Node.table rows).strings := by funext k; unfold Node.strings; rw [items_]
  have version_ {k} : version (.table rows.reverse) k = version (.table rows) k := by unfold version; rw [get_]
  have targets_ : readTargets (.table rows.reverse) = readTargets (.table rows) := by unfold readTargets; simp only [get_,strings_]
  have entries_ {k w a} : entries (.table rows.reverse) k w a = entries (.table rows) k w a := by unfold entries; rw [items_]
  exact ⟨fun k v m => f.keys k v (List.mem_reverse.mpr m),look_reverse d ▸ f.name_,version_ ▸ f.current,version_ ▸ f.compatibility,targets_ ▸ f.targets,items_ ▸ f.exports,items_ ▸ f.umbrella,
    entries_ ▸ f.reexports,entries_ ▸ f.clients,f.runpaths⟩

/-- The same library for a document of version 4. -/
theorem choose_four {want a} (fit : Fitting want a) {s : State} {t : Tree} (h : Says a s t) (dt : t.Distinct) (d : Distinct t.rows) (four : s.version = 4)
    (tag : t.rows.lookup "tbd-version" = some (.text "4")) {st : Read.Stub} (run : readFour (.table t.rows.reverse) = .ok st) (path : String) :
    (s.here a = some true ↔ (st.choose path want s.implicit).isSome = true) ∧ ∀ l, st.choose path want s.implicit = some l → Agrees a s l := by
  have f := (four_is run).turn d
  have neat := dt.neat
  have named : s.name = some st.installName := by
    have := h.name_.symm.trans f.name_
    cases x : s.name with
    | none => rw [x] at this; cases this
    | some w => rw [x] at this; cases this; rfl
  have none_ : s.platform = none := by
    cases x : s.platform with
    | none => rfl
    | some w =>
      have := h.platform
      rw [x] at this
      exact absurd (f.keys _ _ (lookup_mem this)) (by decide)
  obtain ⟨ts,ht,hs⟩ := f.targets
  have here_ : (s.here a = some true) = (ts.any (st.runs want s.implicit) = true) := by
    have aimed := h.targets
    unfold Aimed at aimed
    rcases targets_is ht with ⟨_,x⟩ | ⟨v,ts',h1,x,h2⟩
    · cases x
    cases x
    cases x : s.targets with
    | none => rw [x] at aimed; rw [aimed.1] at h1; cases h1
    | some ws =>
      rw [x] at aimed
      obtain ⟨v',tx,⟨l,_⟩ | ⟨_,l⟩⟩ := aimed
      · rw [l] at h1; cases h1
        rw [tx] at h2
        exact here_four fit named none_ x h2
      · rw [l] at h1; cases h1
  have mine : (st.targets.filter fun t => st.runs want s.implicit t.1).isEmpty = !ts.any (st.runs want s.implicit) := by
    rw [hs]
    clear hs here_ ht
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      rw [List.map_cons,List.filter_cons,List.any_cons]
      cases x : st.runs want s.implicit t with
      | true => simp [x]
      | false => simp only [x,Bool.false_eq_true,ite_false,Bool.false_or]; exact ih
  unfold Read.Stub.choose
  simp only
  rw [mine]
  cases any_ : ts.any (st.runs want s.implicit) with
  | false =>
    rw [any_] at here_
    simp only [Bool.not_false,ite_true,Option.isSome_none,Bool.false_eq_true,iff_false]
    exact ⟨fun x => by rw [here_] at x; exact absurd x (by decide),fun l x => absurd x (by simp)⟩
  | true =>
  rw [any_] at here_
  have here : s.here a = some true := by rw [here_]
  simp only [Bool.not_true,Bool.false_eq_true,ite_false,Option.isSome_some,iff_true]
  refine ⟨here,fun l e => ?_⟩
  cases e
  have on_ : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → s.on a (aims e) = o.all (·.any (st.runs want s.implicit)) := fun e o r n => on_four fit named r n here
  have any1 : ∀ e o, readTargets (.table e) = .ok o → (∀ v, ("archs",v) ∉ e) → anyone (aims e) = o.all (!·.isEmpty) := fun e o r n => anyone_four r n
  have names_ {e xs sec} (de : Distinct e) (n : names (.table e) "weak-symbols" id = .ok xs) (k : ∀ k v, (k,v) ∈ e → k ∈ symbolKeys) (n1 : sec ∉ ignored) (n2 : sec ≠ "parent-umbrella") :=
    entry_names de (ver := 4) (by decide) (show names (.table e) (weakKey 4) (bare 4) = .ok xs by rw [bare_four]; exact n)
      (fun k' m => by
        cases x : e.lookup k' with
        | none => rfl
        | some v =>
          have : ∀ k ∈ ["global","thread_local","objc_class","objc_eh_type","objc_ivar"], k ∉ symbolKeys := by decide
          exact absurd (k _ _ (lookup_mem x)) (this _ m)) (fun l => absurd l (by decide)) n1 n2
  have clients_ {x} : x ∈ gather anyone Stub.clients_ nothing t.rows ↔ x ∈ Read.distinct ((st.clients.filter fun x => x.targets.all (!·.isEmpty)).flatMap (·.items)) := by
    rw [entries_four f d neat tag any1 listed_clients f.clients (by decide) (by decide) (by decide) (by decide) (.inl ⟨rfl,by decide⟩),mem_distinct,List.mem_flatMap]
    constructor
    · rintro ⟨z,m,o,i⟩; exact ⟨z,List.mem_filter.mpr ⟨m,o⟩,i⟩
    · rintro ⟨z,m,i⟩; exact ⟨z,(List.mem_filter.mp m).1,(List.mem_filter.mp m).2,i⟩
  refine ⟨named,given f.current h.current,given f.compatibility h.compatibility,fun x => ?_,fun x => ?_,fun x => ?_,fun x => ?_,fun r x => ?_,fun l => ?_,fun r => ?_⟩
  · rw [h.exports,List.mem_filter,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).1 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.weak,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x ∧ y.weak = true) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).2.1 x]
    simp only [mem_distinct]
  · rw [h.threads,List.mem_filter,four,symbols_four f d neat tag on_ (Q := fun y => y.name = x ∧ y.threadLocal = true) fun e xs sec de n k n1 n2 => (names_ de n k n1 n2).2.2 x]
    simp only [mem_distinct]
    exact And.comm
  · rw [h.reexports,entries_four f d neat tag on_ listed_libraries f.reexports (by decide) (by decide) (by decide) (by decide) (.inr ⟨rfl,by decide⟩)]
    simp only [List.mem_mergeSort,mem_distinct,mem_pick]
  · rw [h.clients,r]; exact clients_
  · obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ l
    exact limited_of h (clients_.mpr m)
  · rw [h.umbrella,r,umbrella_four f d neat on_]; rfl

end MachoLink.Bald.Stub
