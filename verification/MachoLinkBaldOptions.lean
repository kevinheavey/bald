import MachoLinkOptions

/-! What the Lean linker does with one option of a command line, as cases for the proof about Bald's reader. -/
namespace MachoLink.Options

/-- One option, with the words after it. -/
inductive Takes (o : Options) : String → List String → Options → List String → Prop
  | file {arg rest} : arg ≠ "" → "-".toList.isPrefixOf arg.toList = false → Takes o arg rest (o.request (.path arg false .regular)) rest
  | quiet {arg rest} : arg ∈ quiet → Takes o arg rest o rest
  | flag {arg f rest} : (arg,f) ∈ flags → Takes o arg rest (f o) rest
  | value {arg f x o' rest} : (arg,f) ∈ values → f o x = .ok o' → Takes o arg (x::rest) o' rest
  | pair {arg x rest} : arg ∈ quietPair → Takes o arg (x::rest) o rest
  | platform {name minimum sdk p o' rest} : readPlatform name minimum sdk = .ok p → o.target p true = .ok o' →
      Takes o "-platform_version" (name::minimum::sdk::rest) o' rest
  | alias {target name rest} : Takes o "-alias" (target::name::rest) { o with aliases := o.aliases ++ [(CoreLink.named target,CoreLink.named name)] } rest
  | library {arg f x rest} : (arg,f) ∈ libraries_ → Takes o arg (x::rest) (o.request (f x)) rest
  | joined {word loading x rest} : (word,loading) ∈ joinedLibraries → word ++ x ∉ quietPair →
      ("-lazy".toList.isPrefixOf (word ++ x).toList = false) → word ++ x ≠ "-load_hidden" →
      Takes o (word ++ x) rest (o.request (.named x false loading)) rest
  | directory {x rest} : x ≠ "" → Takes o ("-L" ++ x) rest { o with libraries := o.libraries ++ [x] } rest
  | framework {x rest} : x ≠ "" → Takes o ("-F" ++ x) rest { o with frameworks := o.frameworks ++ [x] } rest
  | level {x rest} : (Read.decimal x.toList).isSome = true → Takes o ("-O" ++ x) rest o rest
  | threads {x rest} : Takes o ("--threads=" ++ x) rest o rest

theorem lookup_mem {α : Type} : ∀ {xs : List (String × α)} {k : String} {v : α}, xs.lookup k = some v → (k,v) ∈ xs
  | [], _, _, h => by simp at h
  | (a,b)::xs, k, v, h => by
    rw [List.lookup_cons] at h
    split at h
    · rename_i e; cases h; rw [eq_of_beq e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem after_some {p s x : String} (h : after p s = some x) : s = p ++ x := by
  unfold after at h
  split at h
  · rename_i e
    obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp e
    cases h
    apply String.toList_inj.mp
    rw [String.toList_append,String.toList_ofList,← e,List.drop_left]
  · cases h

theorem joined_takes {o o' : Options} {arg : String} {rest rest' : List String} (h : o.joined arg rest = .ok (o',rest'))
    (noPair : arg ∉ quietPair) (noL : arg ≠ "-L") (noF : arg ≠ "-F") : Takes o arg rest o' rest' := by
  have nonempty {p x : String} (n : arg ≠ p) (e : arg = p ++ x) : x ≠ "" := by
    rintro rfl; exact n (by rw [e,String.append_empty])
  unfold joined at h
  split at h
  · cases h
  · rename_i r e
    cases h
    unfold libraryOption at e
    split at e
    · rename_i f x rest'' found
      cases e; exact .library (lookup_mem found)
    · cases e
    · split at e
      · cases e
      rename_i old
      simp only [Bool.or_eq_true,not_or,Bool.not_eq_true,beq_eq_false_iff_ne] at old
      cases e' : List.findSome? _ joinedLibraries with
      | none => rw [e'] at e; cases e
      | some r =>
        rw [e'] at e; cases e
        obtain ⟨⟨word,loading⟩,m,at_⟩ := List.exists_of_findSome?_eq_some e'
        simp only [Option.map_eq_some_iff] at at_
        obtain ⟨x,found,e⟩ := at_
        cases e
        have e := after_some found
        subst e
        refine .joined m noPair ?_ old.2
        have := old.1
        unfold after at this
        split at this
        · cases this
        · rename_i no; exact Bool.not_eq_true _ ▸ no
  · split at h
    · rename_i x found
      cases h
      have e := after_some found
      have n := nonempty noL e
      subst e; exact .directory n
    · rename_i x _ found
      cases h
      have e := after_some found
      have n := nonempty noF e
      subst e; exact .framework n
    · split at h
      · rename_i g
        cases h
        rw [Bool.or_eq_true] at g
        rcases g with g | g
        · obtain ⟨x,found,n⟩ := Option.any_eq_true _ _ |>.mp g
          have e := after_some found
          subst e; exact .level n
        · obtain ⟨x,found⟩ := Option.isSome_iff_exists.mp g
          have e := after_some found
          subst e; exact .threads
      · cases h

theorem step_takes {o o' : Options} {arg : String} {rest rest' : List String} (h : o.step arg rest = .ok (o',rest')) :
    Takes o arg rest o' rest' := by
  unfold step at h
  split at h
  · cases h
  rename_i some_
  split at h
  · rename_i e; cases h; exact .file some_ (by simpa using e)
  split at h
  · rename_i e; cases h; exact .quiet e
  split at h
  · rename_i f _ e; cases h; exact .flag (lookup_mem e)
  · rename_i f x rest'' _ e
    cases v : f o x with
    | error => rw [v] at h; cases h
    | ok => rw [v] at h; cases h; exact .value (lookup_mem e) v
  · cases h
  · rename_i none_
    split at h
    · rename_i exact_
      split at h
      · rename_i name minimum sdk rest'' _ _ _
        cases p : readPlatform name minimum sdk with
        | error => rw [p] at h; cases h
        | ok p' =>
          rw [p] at h
          cases t : o.target p' true with
          | error => simp only [bind,Except.bind] at h; rw [t] at h; cases h
          | ok o'' => simp only [bind,Except.bind] at h; rw [t] at h; cases h; exact .platform p t
      · cases h
      · cases h; exact .alias
      · cases h
      · cases h
        exact .pair (exact_.resolve_right fun k => k.elim (by assumption) (by assumption))
      · cases h
    · rename_i others
      refine joined_takes h (fun m => others (.inl m)) ?_ ?_
      all_goals
        rintro rfl
        revert none_
        decide +kernel
#print axioms step_takes
end MachoLink.Options
