import CommandState

/-! How the reference reads each spelling of the options in the tables. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions
namespace CommandRead

/-- The record of options that the reference keeps for its warnings. -/
def noted (s : State) (n : String) : State := s.link fun j => {j with given := j.given ++ ["--" ++ n]}

/-- The options of `modes` that both sides have, without `-Ur` and `--dll`. -/
def kinds : List (String × bald_args_spelling.link_mode.LinkMode) :=
  [("-static",.Static),("--static",.Static),
   ("-Bstatic",.Archive),("-dn",.Archive),("-non_shared",.Archive),
   ("-Bdynamic",.Dynamic),("-dy",.Dynamic),("-call_shared",.Dynamic),
   ("-pie",.Pie),("--pic-executable",.Pie),
   ("-no-pie",.Executable),("--no-pie",.Executable),("-nopie",.Executable),("--nopie",.Executable),
   ("-shared",.Shared false),("--shared",.Shared false),("-Bshareable",.Shared false),
   ("-r",.Relocatable false),("--relocatable",.Relocatable false),("-i",.Relocatable false)]

theorem text_str {w : String} (h : w.toByteArray.size ≤ U32.max) : Text (str w) w := by
  unfold Text str
  simp only [h,↓reduceDIte]
  unfold alloc.string.String.Insts.CoreConvertFromShared0Str.from toStr
  have key (l : List Std.U8) (e : l.map (fun b => b.val.toUInt8) = w.toByteArray.data.toList) :
      (⟨(l.map fun b => b.val.toUInt8).toArray⟩ : ByteArray) = w.toByteArray := by
    apply ByteArray.ext
    simp [e]
  have valid : String.fromUTF8? w.toByteArray = some w := by
    simp only [String.fromUTF8?,w.isValidUTF8,↓reduceDIte]
    rfl
  rw [key]
  · simp only [valid]
  · simp only [Slice.from_val,List.map_map,ByteArray.toList_eq_data]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    simp only [Function.comp,id]
    exact UInt8.ofNat_toNat

theorem pick_text {α : Type} {rows : List (String × α)} (short : ∀ r ∈ rows, r.1.toByteArray.size ≤ U32.max)
    {a : Str} {w : String} (h : Text a w) : pick rows a = rows.lookup w := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    obtain ⟨v,x⟩ := r
    have t := text_str (short (v,x) (by simp))
    have : a = str v ↔ w = v := by
      constructor
      · rintro rfl
        have : ok w = ok v := h.symm.trans t
        simpa using this
      · rintro rfl
        exact h.unique t
    simp only [pick,List.lookup,ih fun q m => short q (by simp [m])]
    by_cases e : w = v
    · simp [e,this.mpr e]
    · simp [e,this,show (w == v) = false from by simpa using e]

theorem lookup_mem {α : Type} {rows : List (String × α)} {w : String} {x : α} (h : rows.lookup w = some x) :
    (w,x) ∈ rows := by
  induction rows with
  | nil => cases h
  | cons r rows ih =>
    obtain ⟨v,y⟩ := r
    by_cases e : w = v
    · simp only [e,List.lookup,beq_self_eq_true,Option.some.injEq] at h
      simp [e,h]
    · simp only [List.lookup,show (w == v) = false from by simpa using e] at h
      simp [ih h]

theorem short_words : (∀ r ∈ scopes, r.1.toByteArray.size ≤ 64) ∧ (∀ r ∈ sections, r.1.toByteArray.size ≤ 64) ∧
    (∀ r ∈ modes, r.1.toByteArray.size ≤ 64) ∧ (∀ r ∈ operands, r.1.toByteArray.size ≤ 64) ∧
    ∀ r ∈ removals, r.1.toByteArray.size ≤ 64 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> simp only [scopes,sections,modes,operands,removals,List.forall_mem_cons] <;> decide +kernel

/-- The reference's name for the option in the goal. -/
local macro "long " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ => read_switch (n := $n) _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)

/-- The same for an option with a value. -/
local macro "apart " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ _ => read_valued (n := $n) _ _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)
local macro "joined " n:term : tactic => `(tactic| exact ⟨$n,fun _ _ _ => read_short_valued (n := $n) _ _ (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (by decide +kernel) rfl⟩)

theorem read_scope {w : String} {o} (h : (w,o) ∈ scopes) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = changed o (noted s n) >>= (parse · rest) := by
  simp only [scopes,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · long "as-needed"
  · long "no-as-needed"
  · long "whole-archive"
  · long "no-whole-archive"
  · long "push-state"
  · long "pop-state"
  · long "start-group"
  · exact ⟨"start-group",fun _ _ => read_short_switch (w := "-(") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "end-group"
  · exact ⟨"end-group",fun _ _ => read_short_switch (w := "-)") _ (by decide +kernel) (by decide +kernel) rfl rfl⟩
  · long "start-lib"
  · long "end-lib"

/-- What the reference does for the options in `sections`. -/
def kept (s : State) : _root_.CommandOptions.Section → State
  | .collect on => s.link ({· with gc := on})
  | .index on => s.link ({· with frameHeader := on})
  | .identity on => s.finishing ({· with buildId := if on then some .sha1 else none})

theorem read_section {w : String} {o} (h : (w,o) ∈ sections) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (kept (noted s n) o) rest := by
  simp only [sections,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · long "gc-sections"
  · long "no-gc-sections"
  · long "eh-frame-hdr"
  · long "no-eh-frame-hdr"
  · long "build-id"
  · long "no-build-id"

/-- What the reference does for the options in `removals`. -/
def gone (s : State) : Removal → State
  | .all => s.finishing ({· with strip := .all})
  | .debug => s.finishing ({· with strip := .debug})
  | .locals => s.finishing ({· with discard := .all})
  | .temporaries => s.finishing ({· with discard := .temporaries})
  | .nothing => s.finishing ({· with discard := .nothing})

/-- A short option without a value. -/
local macro "short " w:term : tactic => `(tactic| exact ⟨_,fun _ _ => read_short_switch (w := $w) _
  (by decide +kernel) (by decide +kernel) rfl rfl⟩)

theorem read_removal {w : String} {o} (h : (w,o) ∈ removals) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (gone (noted s n) o) rest := by
  simp only [removals,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · short "-s"
  · long "strip-all"
  · short "-S"
  · long "strip-debug"
  · short "-X"
  · long "discard-locals"
  · long "discard-locals"
  · long "discard-none"
  · short "-x"
  · long "discard-all"
  · long "discard-all"

theorem read_kind {w : String} {m} (h : (w,m) ∈ kinds) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = chosen m (noted s n) >>= (parse · rest) := by
  simp only [kinds,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · long "static"
  · long "static"
  · long "Bstatic"
  · long "dn"
  · long "non_shared"
  · long "Bdynamic"
  · long "dy"
  · long "call_shared"
  · long "pie"
  · long "pic-executable"
  · long "no-pie"
  · long "no-pie"
  · long "nopie"
  · long "nopie"
  · long "shared"
  · long "shared"
  · long "Bshareable"
  · short "-r"
  · long "relocatable"
  · short "-i"

theorem read_value {w : String} {o} (h : (w,o) ∈ operands) :
    ∃ n, ∀ (s : State) (x : String) (rest : List String), parse s (w::x::rest) = wanted o (noted s n) x >>= (parse · rest) := by
  simp only [operands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · joined "undefined"
  · apart "undefined"
  · apart "dynamic-linker"
  · apart "dynamic-linker"
  · joined "I"
  · joined "output"
  · apart "output"
  · joined "entry"
  · apart "entry"
  · joined "library-path"
  · apart "library-path"
  · joined "library"
  · apart "library"

/-- What the reference does for a covered keyword. -/
def keyed (s : State) (w : String) (k : Word) : State :=
  told k (s.link fun j => {j with given := j.given ++ ["-z " ++ (cut w).1]})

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
    (free : attaches n = false ∧ misread.contains n = false) :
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
    simp only [text,two,one,size,cut_joined x plain,free.1,free.2]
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
    (h' : longName w = none) (c' : shortNullary.lookup w = none) (one_ : abbreviates (w ++ x) = false) :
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
      List.getElem?_cons_succ,List.getElem?_cons_zero,Option.bind_some,b,k,rest_,one_,String.length_append,size,
      show 2 + x.length > 2 by omega]
    simp
  · intro e
    have := congrArg String.toList e
    simp only [String.toList_append,letters,List.cons_append,List.nil_append,show "--".toList = ['-','-'] from rfl,
      List.cons.injEq] at this
    exact dash this.2.1

/-- `cut` takes a word apart. -/
theorem of_cut {w n x : String} (h : cut w = (n,some x)) : w = n ++ "=" ++ x := by
  have whole := List.takeWhile_append_dropWhile (p := (· != '=')) (l := w.toList)
  unfold cut at h
  cases rest : w.toList.dropWhile (· != '=') with
  | nil => rw [rest] at h; cases h
  | cons c v =>
    rw [rest] at h whole
    cases h
    have : c = '=' := by
      have := List.head_dropWhile_not (p := (· != '=')) (l := w.toList) (by rw [rest]; simp)
      simpa [rest] using this
    subst this
    exact String.toList_inj.mp (by simpa using whole.symm)

theorem cut_page (x : String) : cut ("max-page-size=" ++ x) = ("max-page-size",some x) :=
  cut_joined (n := "max-page-size") x (by decide +kernel)

theorem cut_stack (x : String) : cut ("stack-size=" ++ x) = ("stack-size",some x) :=
  cut_joined (n := "stack-size") x (by decide +kernel)

theorem read_keyword {w k} (known : Keyword w k) (s : State) (rest : List String) :
    parse s ("-z"::w::rest) = parse (keyed (noted s "z") w k) rest := by
  refine (read_short_valued (n := "z") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl).trans ?_
  have go {α β : Type} (x : α) (f : α → LinkObjects.ResultOf β) : (Except.ok x >>= f) = f x := rfl
  cases known with
  | @page _ n size low top even =>
    have good : (decide (4096 ≤ n) && decide (n ≤ 2^30) && 2^n.log2 == n) = true := by simp only [low,top,even]; simp
    simp only [apply,keyword,cut_page,keyed,size,go,good,↓reduceIte,pure_bind,told]
    rfl
  | @stack _ n size top =>
    have few {b : Bool} : (decide (n < 2^63) || b) = true := by simp only [top]; simp
    simp only [apply,keyword,cut_stack,keyed,size,go,few,↓reduceIte,pure_bind,told]
    rfl
  | hidden => rfl
  | listed known =>
  have split_ : cut w = (w,none) := by
    have all : keywords.all (fun r => cut r.1 = (r.1,none)) = true := by decide +kernel
    simpa using List.all_eq_true.mp all _ known
  simp only [keyed,split_]
  simp only [apply,keyword,split_]
  simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := known
  all_goals first
    | rfl
    | (simp only [told,noted,State.link,State.loading]
       by_cases f : (s.job.options.flavor == some LinkObjects.Flavor.lld) = true <;> simp only [f,bne,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,↓reduceIte,Bool.false_eq_true] <;> rfl)

theorem read_machine {w : String} {arch bare} (known : (w,arch,bare) ∈ CommandTables.targets) (s : State)
    (rest : List String) : parse s ("-m"::w::rest) =
    parse ((noted s "m").link ({· with machine := some (code arch)})) rest := by
  refine (read_short_valued (n := "m") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl).trans ?_
  have all : ∀ r ∈ CommandTables.targets, emulations.lookup r.1 = some (code r.2.1) := by
    simp only [CommandTables.targets,List.forall_mem_cons]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,nofun⟩ <;> decide +kernel
  simp only [apply,all _ known]
  rfl

/-- No long name starts with this letter. -/
theorem no_level (x : String) : longName ("-O" ++ x) = none := by
  have raw : (("-O" ++ x).drop 1).toString = "O" ++ x := String.toList_inj.mp (by simp)
  obtain ⟨r,front⟩ : ∃ r, (cut ("O" ++ x)).1 = "O" ++ r := by
    refine ⟨String.ofList (x.toList.takeWhile (· != '=')),?_⟩
    apply String.toList_inj.mp
    unfold cut
    split <;> simp [show "O".toList = ['O'] from rfl]
  have all : ∀ n ∈ misread ++ ["orphan-handling","out-implib"], n.toList.head? ≠ some 'O' := by decide +kernel
  have no : ∀ n ∈ misread ++ ["orphan-handling","out-implib"], "O" ++ r ≠ n := by
    intro n m e
    exact all n m (by rw [← e,String.toList_append]; rfl)
  have m1 : misread.contains ("O" ++ r) = false := by
    simpa using fun m => no _ (List.mem_append_left _ m) rfl
  have m2 : ["orphan-handling","out-implib"].contains ("O" ++ r) = false := by
    simpa using ⟨no _ (by simp),no _ (by simp)⟩
  have start : ("O" ++ r).startsWith "O" = true := by simp
  have two : ("-O" ++ x).startsWith "--" = false := by simp [show "-O".toList = ['-','O'] from rfl,show "--".toList = ['-','-'] from rfl]
  simp only [longName,raw,front,m1,m2,attaches,two,List.any_cons,start]
  simp

/-- The reference only reads the number after `-O`. In GNU mode, Bald also merges strings after `-O0`. -/
theorem read_level {x : String} {n : Nat} (number : numeral x = .ok n) (s : State) (rest : List String) : parse s (("-O" ++ x)::rest) = parse s rest := by
  have one : ("-O" ++ x).startsWith "-" = true := by simp [show "-O".toList = ['-','O'] from rfl,show "-".toList = ['-'] from rfl]
  have o : ("-O" ++ x).startsWith "-O" = true := by simp
  have second : ∀ t ∈ ["-","--"] ++ shortNullary.map (·.1), t.toList[1]? ≠ some 'O' := by decide +kernel
  have no : ∀ t ∈ ["-","--"] ++ shortNullary.map (·.1), "-O" ++ x ≠ t := by
    intro t m e
    exact second t m (by rw [← e,String.toList_append]; rfl)
  have c : shortNullary.lookup ("-O" ++ x) = none := by
    rw [List.lookup_eq_none_iff]
    intro r m
    simpa using no _ (List.mem_append_right _ (List.mem_map_of_mem m))
  have rest_ : (("-O" ++ x).drop 2).toString = x := String.toList_inj.mp (by simp [show "-O".toList = ['-','O'] from rfl])
  have go {α β : Type} (x : α) (f : α → LinkObjects.ResultOf β) : (Except.ok x >>= f) = f x := rfl
  rw [parse]
  · simp only [no_level,one,beq_eq_false_iff_ne.mpr (no "-" (by simp)),c,o,rest_,number,go]
    simp
  · exact no _ (by simp)

theorem read_plugin (s : State) (x : String) (rest : List String) :
    parse s ("-plugin"::x::rest) = parse (noted s "plugin") rest :=
  (read_valued (n := "plugin") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl

theorem read_hint (s : State) (x : String) (rest : List String) :
    parse s (("-plugin-opt=" ++ x)::rest) = parse (noted s "plugin-opt") rest := by
  have named : cut ("plugin-opt=" ++ x) = ("plugin-opt",some x) := cut_joined (n := "plugin-opt") x (by decide +kernel)
  have long : longName ("-plugin-opt=" ++ x) = some ("plugin-opt=" ++ x) := by
    have text : (("-plugin-opt=" ++ x).drop 1).toString = "plugin-opt=" ++ x := String.toList_inj.mp (by simp)
    have two : ("-plugin-opt=" ++ x).startsWith "--" = false := by simp
    have one : ("-plugin-opt=" ++ x).startsWith "-" = true := by simp
    have size : ¬ ("-plugin-opt=" ++ x).length < 3 := by
      rw [String.length_append,show "-plugin-opt=".length = 12 by decide +kernel]; omega
    have known : attaches "plugin-opt" = false ∧ misread.contains "plugin-opt" = false ∧
        ((nullary "plugin-opt").isSome || (valued "plugin-opt").isSome) = true ∧ 1 < "plugin-opt".length := by decide +kernel
    unfold longName
    simp only [text,two,one,size,named,known.1,known.2.1]
    simp [known.2.2]
  exact (read_joined rest long named (by decide +kernel) rfl).trans rfl

end CommandRead
