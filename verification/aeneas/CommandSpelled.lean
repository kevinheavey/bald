import CommandLine

/-! An option and its value in one word, such as `-L/usr/lib` or `--output=x`.
The reference reads it like two words. Bald's driver splits it before `step`. -/
open LinkReference.Command CommandWords CommandTables CommandOptions CommandLine CommandRead CommandSettings
namespace CommandSpelled

theorem cut_joined {n : String} (x : String) (plain : '=' ∉ n.toList) : cut (n ++ "=" ++ x) = (n,some x) := by
  have before : ∀ c ∈ n.toList, (c != '=') = true := fun c m => by
    simp only [bne_iff_ne,ne_eq]
    rintro rfl
    exact plain m
  unfold cut
  simp only [String.toList_append,show "=".toList = ['='] from rfl,List.append_assoc,
    List.takeWhile_append_of_pos before,List.dropWhile_append_of_pos before]
  simp

/-- A long option with its value after `=`. -/
theorem read_long {s : State} {w n : String} {f} (x : String) (rest : List String) (dash : w = "--" ++ n)
    (plain : '=' ∉ n.toList) (long : ¬ n.length < 2) (v : optionalValue.contains n = false) (k : valued n = some f)
    (h : longName w = some n) (c : cut n = (n,none)) :
    parse s ((w ++ "=" ++ x)::rest) = parse s (w::x::rest) := by
  subst dash
  have spelt : longName ("--" ++ n ++ "=" ++ x) = some (n ++ "=" ++ x) := by
    unfold longName
    rw [ite_eq_left (by simp [String.append_assoc])]
    simp only [String.append_assoc,Option.some.injEq]
    exact String.toList_inj.mp (by simp)
  rw [read_valued x rest h c long v k,parse]
  · simp only [spelt,cut_joined x plain,long,k]
    simp
  · intro e
    have := congrArg List.length (congrArg String.toList e)
    simp only [String.toList_append,List.length_append,show "=".toList = ['='] from rfl,List.length_cons] at this
    omega

/-- The same for a long option with one dash. -/
theorem read_dash {s : State} {w n : String} {f} (x : String) (rest : List String) (dash : w = "-" ++ n)
    (plain : '=' ∉ n.toList) (long : ¬ n.length < 2) (v : optionalValue.contains n = false) (k : valued n = some f)
    (h : longName w = some n) (c : cut n = (n,none)) (first : n.startsWith "-" = false)
    (free : (n.length < 2 || ["o","l"].any (n.startsWith ·)) = false) :
    parse s ((w ++ "=" ++ x)::rest) = parse s (w::x::rest) := by
  subst dash
  have spelt : longName ("-" ++ n ++ "=" ++ x) = some (n ++ "=" ++ x) := by
    have text : (("-" ++ n ++ "=" ++ x).drop 1).toString = n ++ "=" ++ x := String.toList_inj.mp (by simp)
    have two : ("-" ++ n ++ "=" ++ x).startsWith "--" = false := by
      cases l : n.toList with
      | nil => simp [← String.length_toList,l] at long
      | cons d ds =>
        have : d ≠ '-' := by
          rintro rfl
          simp only [String.startsWith_string_eq_false_iff,show "-".toList = ['-'] from rfl,l] at first
          exact first ⟨ds,rfl⟩
        simp only [String.startsWith_string_eq_false_iff,String.toList_append,l,show "-".toList = ['-'] from rfl,
          show "--".toList = ['-','-'] from rfl]
        rintro ⟨r,e⟩
        simp only [List.cons_append,List.nil_append,List.cons.injEq,true_and] at e
        exact this e.1.symm
    have one : ("-" ++ n ++ "=" ++ x).startsWith "-" = true := by simp [String.append_assoc]
    have size : ¬ ("-" ++ n ++ "=" ++ x).length < 3 := by
      simp only [String.length_append,show "-".length = 1 from rfl,show "=".length = 1 from rfl]; omega
    unfold longName
    simp only [text,two,one,size,cut_joined x plain,free]
    simp [k]
  rw [read_valued x rest h c long v k,parse]
  · simp only [spelt,cut_joined x plain,long,k]
    simp
  · intro e
    have := congrArg List.length (congrArg String.toList e)
    simp only [String.toList_append,List.length_append,show "=".toList = ['='] from rfl,show "-".toList = ['-'] from rfl,
      show "--".toList = ['-','-'] from rfl,List.length_cons,List.length_nil,String.length_toList] at this
    omega

/-- A short option with its value in the same word. -/
theorem read_attached {s : State} {w n : String} {d : Char} {f} (x : String) (rest : List String) (some_ : x ≠ "")
    (letters : w.toList = ['-',d]) (h : longName (w ++ x) = none) (dash : d ≠ '-') (o : d ≠ 'O')
    (c : shortNullary.lookup (w ++ x) = none) (b : short.lookup d = some n) (k : valued n = some f)
    (h' : longName w = none) (c' : shortNullary.lookup w = none) :
    parse s ((w ++ x)::rest) = parse s (w::x::rest) := by
  have one : "-".toList = ['-'] := rfl
  have two : "-O".toList = ['-','O'] := rfl
  have l : w.startsWith "-" = true := by simp [letters,one]
  have l' : (w ++ x).startsWith "-" = true := by simp [letters,one]
  have z : w.startsWith "-O" = false := by simp [letters,two,o.symm]
  have y : (w ++ x).startsWith "-O" = false := by simp [letters,two,o.symm]
  have size : w.length = 2 := by rw [← String.length_toList,letters]; rfl
  have more : 0 < x.length := by simpa [Nat.pos_iff_ne_zero] using some_
  have ne : w ≠ "-" := by rintro rfl; simp [one] at letters
  have ne' : w ++ x ≠ "-" := by
    intro e
    have := congrArg List.length (congrArg String.toList e)
    simp [letters,one] at this
  have rest_ : ((w ++ x).drop 2).toString = x := String.toList_inj.mp (by simp [letters])
  rw [read_short_valued x rest h' (by simp only [l,beq_eq_false_iff_ne.mpr ne]; rfl) z (by omega) c'
    (by simpa [letters] using b) k,parse]
  · simp only [h,l',c,y,beq_eq_false_iff_ne.mpr ne',String.toList_append,letters,List.cons_append,
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,b,k,rest_,String.length_append,size,
      show 2 + x.length > 2 by omega]
    simp
  · intro e
    have := congrArg String.toList e
    simp only [String.toList_append,letters,List.cons_append,List.nil_append,show "--".toList = ['-','-'] from rfl,
      List.cons.injEq] at this
    exact dash this.2.1

/-- The options of `choices` that also take the value from the next word. LLD and gold only know
`--icf=MODE`, and the value of `--build-id` is optional. -/
def separate : List String :=
  ["--hash-style","--orphan-handling","--unresolved-symbols","--compress-debug-sections","--pack-dyn-relocs"]

/-- Bald leaves a word such as `-library` or `-lto-O2` to its handlers of long names. GNU ld takes `-l`. -/
def clash (w x : String) : Bool := w == "-l" && ["ibrary","to-O","arge-address-aware"].any fun n =>
  n.toByteArray.data.toList.isPrefixOf x.toByteArray.data.toList

/-- The first line spells some options of the second, a covered one, with their value in the same word. -/
inductive Spelled : List String → List String → Prop
  | nil : Spelled [] []
  | file {w raw ws} : isFile w = true → Spelled raw ws → Spelled (w::raw) (w::ws)
  | scope {w o raw ws} : scopes.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | kept {w o raw ws} : sections.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | removal {w o raw ws} : removals.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | kind {w m raw ws} : kinds.lookup w = some m → Spelled raw ws → Spelled (w::raw) (w::ws)
  | value {w o x raw ws} : operands.lookup w = some o → Spelled raw ws → Spelled (w::x::raw) (w::x::ws)
  | keyword {w k raw ws} : (w,k) ∈ keywords → Spelled raw ws → Spelled ("-z"::w::raw) ("-z"::w::ws)
  | machine {w target raw ws} : targets.lookup w = some target → Spelled raw ws → Spelled ("-m"::w::raw) ("-m"::w::ws)
  | setting {w o raw ws} : settings.lookup w = some o → Spelled raw ws → Spelled (w::raw) (w::ws)
  | named {w o x raw ws} : names.lookup w = some o → full o x = true → Spelled raw ws → Spelled (w::x::raw) (w::x::ws)
  | choice {w x c raw ws} : choice w x = some c → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) ((w ++ "=" ++ x)::ws)
  | divided {w x c raw ws} : choice w x = some c → w ∈ separate → Spelled raw ws → Spelled (w::x::raw) ((w ++ "=" ++ x)::ws)
  | level {w raw ws} : w ∈ levels → Spelled raw ws → Spelled (w::raw) (w::ws)
  | plugin {x raw ws} : Spelled raw ws → Spelled ("-plugin"::x::raw) ("-plugin"::x::ws)
  | hint {x raw ws} : Spelled raw ws → Spelled (("-plugin-opt=" ++ x)::raw) (("-plugin-opt=" ++ x)::ws)
  | long {w o x raw ws} : operands.lookup w = some o → w ∈ ["--undefined","--output","--entry","--library-path","--library"] →
      Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
  | apart {w o x raw ws} : names.lookup w = some o → full o x = true → w ∈ attached → Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
  /-- A name such as `-undefined` is a long option with one dash. -/
  | short {w o x raw ws} : operands.lookup w = some o → w ∈ ["-L","-l"] → x ≠ "" → clash w x = false → longName (w ++ x) = none →
      Spelled raw ws → Spelled ((w ++ x)::raw) (w::x::ws)

theorem covered {raw ws : List String} (h : Spelled raw ws) : Covered ws := by
  induction h with
  | nil => exact .nil
  | file a _ ih => exact .file a ih
  | scope a _ ih => exact .scope a ih
  | kept a _ ih => exact .kept a ih
  | removal a _ ih => exact .removal a ih
  | kind a _ ih => exact .kind a ih
  | value a _ ih => exact .value a ih
  | keyword a _ ih => exact .keyword a ih
  | machine a _ ih => exact .machine a ih
  | setting a _ ih => exact .setting a ih
  | named a f _ ih => exact .named a f ih
  | choice a _ ih => exact .choice a ih
  | divided a _ _ ih => exact .choice a ih
  | apart a f _ _ ih => exact .named a f ih
  | level a _ ih => exact .level a ih
  | plugin _ ih => exact .plugin ih
  | hint _ ih => exact .hint ih
  | long a _ _ ih => exact .value a ih
  | short a _ _ _ _ _ ih => exact .value a ih

local macro "in_dash " n:term : tactic => `(tactic| exact read_dash (n := $n) _ _ rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
local macro "in_long " n:term : tactic => `(tactic| exact read_long (n := $n) _ _ rfl (by decide +kernel)
  (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel))

/-- The reference reads both lines alike. -/
theorem same_line {raw ws : List String} (h : Spelled raw ws) : ∀ s, parse s raw = parse s ws := by
  have none_ {w x : String} (two : w.length = 2) (some_ : x ≠ "") : shortNullary.lookup (w ++ x) = none := by
    have keys : ∀ r ∈ shortNullary, r.1.length = 2 := by decide +kernel
    cases e : shortNullary.lookup (w ++ x) with
    | none => rfl
    | some n =>
      have := keys _ (lookup_mem e)
      have more : x.length ≠ 0 := by simpa using some_
      simp only [String.length_append,two] at this
      omega
  induction h with
  | nil => exact fun _ => rfl
  | file a _ ih => intro s; rw [read_file _ a,read_file _ a,ih]
  | scope a _ ih => intro s; obtain ⟨n,read⟩ := read_scope (lookup_mem a); rw [read,read,funext ih]
  | kept a _ ih => intro s; obtain ⟨n,read⟩ := read_section (lookup_mem a); rw [read,read,ih]
  | removal a _ ih => intro s; obtain ⟨n,read⟩ := read_removal (lookup_mem a); rw [read,read,ih]
  | kind a _ ih => intro s; obtain ⟨n,read⟩ := read_kind (lookup_mem a); rw [read,read,funext ih]
  | value a _ ih => intro s; obtain ⟨n,read⟩ := read_value (lookup_mem a); rw [read,read,funext ih]
  | keyword a _ ih => intro s; rw [read_keyword a,read_keyword a,ih]
  | machine a _ ih => intro s; rw [read_machine (lookup_mem a),read_machine (lookup_mem a),ih]
  | setting a _ ih => intro s; obtain ⟨n,read⟩ := read_setting (lookup_mem a); rw [read,read,ih]
  | named a _ _ ih => intro s; obtain ⟨n,read⟩ := read_named (lookup_mem a); rw [read,read,funext ih]
  | choice a _ ih => intro s; obtain ⟨n,read⟩ := read_choice a; rw [read,read,funext ih]
  | divided o a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_choice o
    refine Eq.trans (Eq.symm ?_) (((read s _).trans (congrArg _ (funext ih))).trans (read s _).symm)
    simp only [separate,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl := a
    · in_long "hash-style"
    · in_long "orphan-handling"
    · in_long "unresolved-symbols"
    · in_long "compress-debug-sections"
    · in_long "pack-dyn-relocs"
  | apart o _ a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_named (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    simp only [attached,List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl := a
    · cases o
    · cases o
    · cases o
    · cases o
    · cases o
    · in_long "rpath"
    · in_dash "rpath"
    · in_long "rpath-link"
    · in_dash "rpath-link"
    · in_long "init"
    · in_dash "init"
    · in_long "fini"
    · in_dash "fini"
    · in_long "audit"
    · in_long "depaudit"
    · in_long "filter"
    · in_long "auxiliary"
    · in_long "sysroot"
    · in_long "ignore-unresolved-symbol"
    · in_long "require-defined"
    · in_long "keep-unique"
    · in_long "wrap"
    · in_long "soname"
    · in_dash "soname"
    · in_long "dependency-file"
    · in_dash "Map"
    · in_long "Map"
  | level a _ ih => intro s; rw [read_level a,read_level a,ih]
  | plugin _ ih => intro s; rw [read_plugin,read_plugin,ih]
  | hint _ ih => intro s; rw [read_hint,read_hint,ih]
  | long o a _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_value (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl | rfl | rfl | rfl := a
    · in_long "undefined"
    · in_long "output"
    · in_long "entry"
    · in_long "library-path"
    · in_long "library"
  | @short _ _ _ raw _ o a some_ _ other _ ih =>
    intro s
    obtain ⟨n,read⟩ := read_value (lookup_mem o)
    refine Eq.trans ?_ (((read s _ _).trans (congrArg _ (funext ih))).trans (read s _ _).symm)
    have at_once := fun n d letters dash plain b h c {f} (k : valued n = some f) =>
      read_attached (s := s) (n := n) (d := d) _ raw some_ letters other dash plain
        (none_ (by rw [← String.length_toList,letters]; rfl) some_) b k h c
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a
    obtain rfl | rfl := a
    · exact at_once "library-path" 'L' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
    · exact at_once "library" 'l' rfl (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

/-- The option in `choices` and its value, if the word is one of them. -/
def paired (w : String) : Option (String × String) :=
  (choices.flatMap fun r => r.2.map (r.1,·.1)).find? fun p => decide (p.1 ++ "=" ++ p.2 = w)

theorem of_paired {w n x} (h : paired w = some (n,x)) : w = n ++ "=" ++ x ∧ (choice n x).isSome = true := by
  have all : ∀ p ∈ choices.flatMap fun r => r.2.map (r.1,·.1), (choice p.1 p.2).isSome = true := by decide +kernel
  exact ⟨(by simpa using List.find?_some h : n ++ "=" ++ x = w).symm,all _ (List.mem_of_find?_eq_some h)⟩

/-- The option and the value in a word, if `Spelled` splits it. -/
def parts (w : String) : Option (String × String) :=
  match attached.find? fun n => (n ++ "=").toList.isPrefixOf w.toList with
  | some n =>
    let x := String.ofList (w.toList.drop (n.length + 1))
    if (names.lookup n).all (full · x) then some (n,x) else none
  | none => match ["-L","-l"].find? fun n => n.toList.isPrefixOf w.toList with
    | some n =>
      let x := String.ofList (w.toList.drop 2)
      if x ≠ "" ∧ clash n x = false ∧ longName (n ++ x) = none then some (n,x) else none
    | none => none

/-- The words of `Spelled`, if it covers the line. -/
def spell : List String → Option (List String)
  | [] => some []
  | w::raw =>
    if isFile w || (scopes.lookup w).isSome || (sections.lookup w).isSome || (removals.lookup w).isSome ||
        (kinds.lookup w).isSome || (settings.lookup w).isSome || w ∈ levels || "-plugin-opt=".toList.isPrefixOf w.toList ||
        (paired w).isSome then (spell raw).map (w::·)
    else match raw with
      | x::rest =>
        if (operands.lookup w).isSome || (names.lookup w).any (full · x) || w = "-plugin" || w = "-m" ∧ (targets.lookup x).isSome ||
            w = "-z" ∧ (keywords.lookup x).isSome then (spell rest).map fun ws => w::x::ws
        else if (choice w x).isSome ∧ w ∈ separate then (spell rest).map fun ws => (w ++ "=" ++ x)::ws
        else match parts w with
          | some (n,v) => (spell (x::rest)).map fun ws => n::v::ws
          | none => none
      | [] => (parts w).map fun (n,v) => [n,v]

theorem of_prefix {n w : String} (h : n.toList.isPrefixOf w.toList = true) :
    n ++ String.ofList (w.toList.drop n.length) = w := by
  obtain ⟨r,e⟩ := List.isPrefixOf_iff_prefix.mp h
  apply String.toList_inj.mp
  rw [String.toList_append,← e,← String.length_toList]
  simp

theorem of_parts {w n x : String} {raw ws} (h : parts w = some (n,x)) (rest : Spelled raw ws) :
    Spelled (w::raw) (n::x::ws) := by
  unfold parts at h
  split at h
  · rename_i m found
    simp only at h
    split at h
    swap
    · cases h
    rename_i whole_
    cases h
    have named := List.mem_of_find?_eq_some found
    have front := List.find?_some found
    have e := of_prefix front
    rw [String.length_append,show "=".length = 1 from rfl] at e
    conv => arg 1; rw [← e]
    have all : ∀ n ∈ attached, (names.lookup n).isSome = true ∨ (operands.lookup n).isSome = true ∧
        n ∈ ["--undefined","--output","--entry","--library-path","--library"] := by
      decide +kernel
    rcases all _ named with some_ | ⟨some_,long⟩
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact .apart look (by simpa [look] using whole_) named rest
    · obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      exact .long look long rest
  · split at h
    · rename_i m found
      have named := List.mem_of_find?_eq_some found
      have front := List.find?_some found
      have e := of_prefix front
      have all : ∀ n ∈ ["-L","-l"], (operands.lookup n).isSome ∧ n.length = 2 := by decide +kernel
      obtain ⟨some_,two⟩ := all _ named
      obtain ⟨o,look⟩ := Option.isSome_iff_exists.mp some_
      rw [two] at e
      simp only at h
      split at h
      · rename_i free
        cases h
        conv => arg 1; rw [← e]
        exact .short look named free.1 free.2.1 free.2.2 rest
      · cases h
    · cases h

theorem of_spell : ∀ {raw ws : List String}, spell raw = some ws → Spelled raw ws
  | [],_,h => by cases h; exact .nil
  | w::raw,_,h => by
    have get {α : Type} {o : Option α} (h : o.isSome = true) := Option.isSome_iff_exists.mp h
    rw [spell.eq_def] at h
    simp only at h
    split at h
    · rename_i one
      obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
      have rest := of_spell rest
      simp only [Bool.or_eq_true,decide_eq_true_eq] at one
      obtain (((((((one | one) | one) | one) | one) | one) | one) | one) | one := one
      · exact .file one rest
      · obtain ⟨_,e⟩ := get one; exact .scope e rest
      · obtain ⟨_,e⟩ := get one; exact .kept e rest
      · obtain ⟨_,e⟩ := get one; exact .removal e rest
      · obtain ⟨_,e⟩ := get one; exact .kind e rest
      · obtain ⟨_,e⟩ := get one; exact .setting e rest
      · exact .level one rest
      · rw [← of_prefix one]; exact .hint rest
      · obtain ⟨⟨n,x⟩,e⟩ := get one
        obtain ⟨rfl,some_⟩ := of_paired e
        obtain ⟨_,look⟩ := get some_
        exact .choice look rest
    · split at h
      · rename_i x rest
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          have rest := of_spell rest
          simp only [Bool.or_eq_true,decide_eq_true_eq] at two
          obtain (((two | two) | rfl) | ⟨rfl,two⟩) | ⟨rfl,two⟩ := two
          · obtain ⟨_,e⟩ := get two; exact .value e rest
          · obtain ⟨_,e,f⟩ := (Option.any_eq_true _ _).mp two; exact .named e f rest
          · exact .plugin rest
          · obtain ⟨_,e⟩ := get two; exact .machine e rest
          · obtain ⟨_,e⟩ := get two; exact .keyword (lookup_mem e) rest
        split at h
        · rename_i two
          obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨_,look⟩ := get two.1
          exact .divided look two.2 (of_spell rest)
        · split at h
          · rename_i split_
            obtain ⟨ws,rest,rfl⟩ := Option.map_eq_some_iff.mp h
            exact of_parts split_ (of_spell rest)
          · cases h
      · obtain ⟨⟨n,v⟩,split_,rfl⟩ := Option.map_eq_some_iff.mp h
        exact of_parts split_ .nil

local macro "spelled" : tactic => `(tactic| exact (Option.isSome_iff_exists.mp (by decide +kernel)).imp fun _ => of_spell)

/-- What Clang 18 runs on Ubuntu for `clang -static main.o`. -/
def clang : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-static","-o","a.out",
   "/lib/x86_64-linux-gnu/crt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginT.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","--start-group","-lgcc",
   "-lgcc_eh","-lc","--end-group","/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtend.o",
   "/lib/x86_64-linux-gnu/crtn.o"]

/-- The theorems cover it. -/
theorem clang_spelled : ∃ words, Spelled clang words := by spelled

/-- What the same Clang runs for `clang main.o`: a PIE that uses shared libraries. -/
def clang_pie : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-pie","-dynamic-linker",
   "/lib64/ld-linux-x86-64.so.2","-o","a.out","/lib/x86_64-linux-gnu/Scrt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","-lgcc","--as-needed",
   "-lgcc_s","--no-as-needed","-lc","-lgcc","--as-needed","-lgcc_s","--no-as-needed",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtendS.o","/lib/x86_64-linux-gnu/crtn.o"]

theorem clang_pie_spelled : ∃ words, Spelled clang_pie words := by spelled

/-- What GCC 13 runs on Ubuntu for `gcc main.o`. -/
def gcc_pie : List String :=
  ["-plugin","/usr/libexec/gcc/x86_64-linux-gnu/13/liblto_plugin.so",
   "-plugin-opt=/usr/libexec/gcc/x86_64-linux-gnu/13/lto-wrapper","-plugin-opt=-fresolution=/tmp/ccIpYLMJ.res",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_s","-plugin-opt=-pass-through=-lc",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_s","--build-id","--eh-frame-hdr","-m",
   "elf_x86_64","--hash-style=gnu","--as-needed","-dynamic-linker","/lib64/ld-linux-x86-64.so.2","-pie","-z","now",
   "-z","relro","-o","a.out","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/Scrt1.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crti.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/usr/lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu","-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../../lib",
   "-L/lib/x86_64-linux-gnu","-L/lib/../lib","-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../..","main.o","-lgcc","--push-state","--as-needed","-lgcc_s",
   "--pop-state","-lc","-lgcc","--push-state","--as-needed","-lgcc_s","--pop-state",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtendS.o","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crtn.o"]

theorem gcc_pie_spelled : ∃ words, Spelled gcc_pie words := by spelled

/-- What it runs for `gcc -static main.o`. -/
def gcc : List String :=
  ["-plugin","/usr/libexec/gcc/x86_64-linux-gnu/13/liblto_plugin.so",
   "-plugin-opt=/usr/libexec/gcc/x86_64-linux-gnu/13/lto-wrapper","-plugin-opt=-fresolution=/tmp/cc25kQEi.res",
   "-plugin-opt=-pass-through=-lgcc","-plugin-opt=-pass-through=-lgcc_eh","-plugin-opt=-pass-through=-lc","--build-id",
   "-m","elf_x86_64","--hash-style=gnu","--as-needed","-static","-z","relro","-o","a.out",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crt1.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crti.o",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtbeginT.o","-L/usr/lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu","-L/usr/lib/gcc/x86_64-linux-gnu/13/../../../../lib",
   "-L/lib/x86_64-linux-gnu","-L/lib/../lib","-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib",
   "-L/usr/lib/gcc/x86_64-linux-gnu/13/../../..","main.o","--start-group","-lgcc","-lgcc_eh","-lc","--end-group",
   "/usr/lib/gcc/x86_64-linux-gnu/13/crtend.o","/usr/lib/gcc/x86_64-linux-gnu/13/../../../x86_64-linux-gnu/crtn.o"]

theorem gcc_spelled : ∃ words, Spelled gcc words := by spelled

/-- What it runs for `rustc main.rs`, with shorter paths and three of the libraries of `std`. -/
def rust_debug : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-pie","-dynamic-linker",
   "/lib64/ld-linux-x86-64.so.2","-o","main","/lib/x86_64-linux-gnu/Scrt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/tmp/rustc/raw-dylibs",
   "-L/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","/tmp/rustc/symbols.o",
   "main.0.rcgu.o","main.1.rcgu.o","--as-needed","-Bstatic",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libstd.rlib",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcore.rlib",
   "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib/libcompiler_builtins.rlib","-Bdynamic","-lgcc_s","-lutil",
   "-lrt","-lpthread","-lm","-ldl","-lc","--eh-frame-hdr","-z","noexecstack","--gc-sections","-z","relro","-z",
   "now","/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtendS.o","/lib/x86_64-linux-gnu/crtn.o"]

theorem rust_debug_spelled : ∃ words, Spelled rust_debug words := by spelled

/-- `rustc -O` adds these after the libraries. -/
theorem rust_release_spelled : ∃ words, Spelled (rust_debug ++ ["-O1","--strip-debug"]) words := by spelled

#print axioms covered
#print axioms same_line
#print axioms clang_spelled
#print axioms clang_pie_spelled
#print axioms gcc_pie_spelled
#print axioms gcc_spelled
#print axioms rust_debug_spelled
#print axioms rust_release_spelled
end CommandSpelled
