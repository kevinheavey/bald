import CommandLine

/-! An option and its value in one word, such as `-L/usr/lib` or `--output=x`.
The reference reads it like two words. Bald's driver splits it before `step`. -/
open LinkReference.Command CommandWords CommandOptions CommandLine CommandRead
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
  | machine {raw ws} : Spelled raw ws → Spelled ("-m"::"elf_x86_64"::raw) ("-m"::"elf_x86_64"::ws)
  | long {w o x raw ws} : operands.lookup w = some o → w ∈ ["--undefined","--output","--entry","--library-path","--library"] →
      Spelled raw ws → Spelled ((w ++ "=" ++ x)::raw) (w::x::ws)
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
  | machine _ ih => exact .machine ih
  | long a _ _ ih => exact .value a ih
  | short a _ _ _ _ _ ih => exact .value a ih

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
  | kind a _ ih => intro s; obtain ⟨n,read⟩ := read_kind (lookup_mem a); rw [read,read,ih]
  | value a _ ih => intro s; obtain ⟨n,read⟩ := read_value (lookup_mem a); rw [read,read,funext ih]
  | keyword a _ ih => intro s; rw [read_keyword a,read_keyword a,ih]
  | machine _ ih => intro s; rw [read_machine,read_machine,ih]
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

/-- What Clang 18 runs on Ubuntu for `clang -static main.o`. -/
def clang : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-static","-o","a.out",
   "/lib/x86_64-linux-gnu/crt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginT.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","--start-group","-lgcc",
   "-lgcc_eh","-lc","--end-group","/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtend.o",
   "/lib/x86_64-linux-gnu/crtn.o"]

private theorem joined {j w x o raw ws} (e : j = w ++ x) (a : operands.lookup w = some o)
    (b : w ∈ ["-L","-l"]) (c : x ≠ "" ∧ clash w x = false) (d : longName (w ++ x) = none) (h : Spelled raw ws) :
    Spelled (j::raw) (w::x::ws) := e ▸ .short a b c.1 c.2 d h

/-- The theorems cover it. -/
theorem clang_spelled : ∃ words, Spelled clang words := ⟨_,
  .keyword (k := (.Relro,true)) (by simp [keywords]) <|
  .kept rfl <|
  .kept rfl <|
  .kept rfl <|
  .machine <|
  .kind rfl <|
  .value rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .file (by decide +kernel) <|
  .scope rfl <|
  joined (w := "-l") (x := "gcc") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "gcc_eh") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "c") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .scope rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .nil⟩

/-- What the same Clang runs for `clang main.o`: a PIE that uses shared libraries. -/
def clang_pie : List String :=
  ["-z","relro","--hash-style=gnu","--build-id","--eh-frame-hdr","-m","elf_x86_64","-pie","-dynamic-linker",
   "/lib64/ld-linux-x86-64.so.2","-o","a.out","/lib/x86_64-linux-gnu/Scrt1.o","/lib/x86_64-linux-gnu/crti.o",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtbeginS.o","-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13",
   "-L/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64","-L/lib/x86_64-linux-gnu","-L/lib/../lib64",
   "-L/usr/lib/x86_64-linux-gnu","-L/usr/lib/../lib64","-L/lib","-L/usr/lib","main.o","-lgcc","--as-needed",
   "-lgcc_s","--no-as-needed","-lc","-lgcc","--as-needed","-lgcc_s","--no-as-needed",
   "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/crtendS.o","/lib/x86_64-linux-gnu/crtn.o"]

theorem clang_pie_spelled : ∃ words, Spelled clang_pie words := ⟨_,
  .keyword (k := (.Relro,true)) (by simp [keywords]) <|
  .kept rfl <|
  .kept rfl <|
  .kept rfl <|
  .machine <|
  .kind rfl <|
  .value rfl <|
  .value rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .file (by decide +kernel) <|
  joined (w := "-l") (x := "gcc") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .scope rfl <|
  joined (w := "-l") (x := "gcc_s") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .scope rfl <|
  joined (w := "-l") (x := "c") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "gcc") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .scope rfl <|
  joined (w := "-l") (x := "gcc_s") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .scope rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .nil⟩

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

theorem rust_debug_spelled : ∃ words, Spelled rust_debug words := ⟨_,
  .keyword (k := (.Relro,true)) (by simp [keywords]) <|
  .kept rfl <|
  .kept rfl <|
  .kept rfl <|
  .machine <|
  .kind rfl <|
  .value rfl <|
  .value rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  joined (w := "-L") (x := "/tmp/rustc/raw-dylibs") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/rust/lib/rustlib/x86_64-unknown-linux-gnu/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/bin/../lib/gcc/x86_64-linux-gnu/13/../../../../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/x86_64-linux-gnu") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib/../lib64") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-L") (x := "/usr/lib") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .scope rfl <|
  .kind rfl <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .kind rfl <|
  joined (w := "-l") (x := "gcc_s") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "util") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "rt") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "pthread") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "m") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "dl") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  joined (w := "-l") (x := "c") (by decide +kernel) rfl (by decide) (by decide +kernel) (by decide +kernel) <|
  .kept rfl <|
  .keyword (k := (.ExecutableStack,false)) (by simp [keywords]) <|
  .kept rfl <|
  .keyword (k := (.Relro,true)) (by simp [keywords]) <|
  .keyword (k := (.Now,true)) (by simp [keywords]) <|
  .file (by decide +kernel) <|
  .file (by decide +kernel) <|
  .nil⟩

#print axioms covered
#print axioms same_line
#print axioms clang_spelled
#print axioms clang_pie_spelled
#print axioms rust_debug_spelled
end CommandSpelled
