import CommandOptions

/-! How the reference reads each spelling of the options in the tables. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command bald_args CommandWords CommandInputs CommandOptions
namespace CommandRead

/-- The record of options that the reference keeps for its warnings. -/
def noted (s : State) (n : String) : State := s.link fun j => {j with given := j.given ++ ["--" ++ n]}

/-- The options of `modes` that both sides have, without `-r` and `--dll`. -/
def kinds : List (String × bald_args_spelling.link_mode.LinkMode) :=
  [("-static",.Static),("--static",.Static),
   ("-Bstatic",.Archive),("-dn",.Archive),("-non_shared",.Archive),
   ("-Bdynamic",.Dynamic),("-dy",.Dynamic),("-call_shared",.Dynamic),
   ("-pie",.Pie),("--pic-executable",.Pie),
   ("-no-pie",.Executable),("--no-pie",.Executable),("-nopie",.Executable),("--nopie",.Executable),
   ("-shared",.Shared false),("--shared",.Shared false),("-Bshareable",.Shared false)]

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
  | .hash .Sysv => s.output' ({· with hashStyle := .sysv})
  | .hash .Gnu => s.output' ({· with hashStyle := .gnu})
  | .hash .Both => s.output' ({· with hashStyle := .both})

/-- The option of the goal, with its value after `=`. -/
local macro "equal " raw:term ", " n:term ", " x:term : tactic => `(tactic| exact ⟨$n,fun _ _ =>
  read_joined (raw := $raw) (n := $n) (x := $x) _ (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl⟩)

theorem read_section {w : String} {o} (h : (w,o) ∈ sections) :
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (kept (noted s n) o) rest := by
  simp only [sections,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · long "gc-sections"
  · long "no-gc-sections"
  · long "eh-frame-hdr"
  · long "no-eh-frame-hdr"
  · long "build-id"
  · long "no-build-id"
  · equal "hash-style=sysv", "hash-style", "sysv"
  · equal "hash-style=gnu", "hash-style", "gnu"
  · equal "hash-style=both", "hash-style", "both"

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
    ∃ n, ∀ (s : State) (rest : List String), parse s (w::rest) = parse (chosen m (noted s n)) rest := by
  simp only [kinds,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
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

theorem read_value {w : String} {o} (h : (w,o) ∈ operands) :
    ∃ n, ∀ (s : State) (x : String) (rest : List String), parse s (w::x::rest) = wanted o (noted s n) x >>= (parse · rest) := by
  simp only [operands,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at h
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := h
  · joined "undefined"
  · apart "undefined"
  · apart "dynamic-linker"
  · apart "dynamic-linker"
  · joined "output"
  · apart "output"
  · joined "entry"
  · apart "entry"
  · joined "library-path"
  · apart "library-path"
  · joined "library"
  · apart "library"

/-- No `=` from position `i` on, within `n` letters. -/
private def whole (w : String) : Nat → String.Pos.Raw → Bool
  | 0, _ => false
  | n+1, i => if i.atEnd w then String.Pos.Raw.extract w 0 i == w
    else !(i.get w == String.Pos.Raw.get "=" 0) && whole w n ((i.unoffsetBy 0).next w)

private theorem unsplit {w : String} : ∀ {n i}, whole w n i = true → String.splitOnAux w "=" 0 i 0 [] = [w]
  | 0, _, h => nomatch h
  | n+1, i, h => by
    unfold whole at h
    rw [String.splitOnAux]
    split at h
    · rename_i last
      have all : String.Pos.Raw.extract w 0 i = w := by simpa using h
      rw [ite_eq_left last]
      simp [all]
    · rename_i more
      obtain ⟨other,rest⟩ := Bool.and_eq_true_iff.mp h
      rw [ite_eq_right more,ite_eq_right (by simpa using other)]
      exact unsplit rest

/-- What the reference does for a covered keyword. -/
def keyed (s : State) (w : String) (k : bald_args_z_switches.Switch × Bool) : State :=
  (s.link fun j => {j with given := j.given ++ ["-z " ++ w]}).loading (told k)

theorem read_keyword {w k} (known : (w,k) ∈ keywords) (s : State) (rest : List String) :
    parse s ("-z"::w::rest) = parse (keyed (noted s "z") w k) rest := by
  have split_ : w.splitOn "=" = [w] := by
    refine (ite_eq_right (by decide)).trans (unsplit (n := 16) ?_)
    have all : ∀ r ∈ keywords, whole r.1 16 0 = true := by
      simp only [keywords,List.forall_mem_cons]
      decide +kernel
    exact all _ known
  refine (read_short_valued (n := "z") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl).trans ?_
  simp only [apply,keyword,split_]
  simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := known <;> rfl

/-- `Switch::parse` finds each covered keyword. -/
theorem keyword_found {a : Str} {w k} (h : Text a w) (known : (w,k) ∈ keywords) :
    bald_args_z_switches.Switch.parse a false = ok (some k) := by
  have short : ∀ r ∈ switches, r.1.toByteArray.size ≤ U32.max := by
    have max : 64 ≤ U32.max := by rw [U32.max_eq]; omega
    have : ∀ r ∈ switches, r.1.toByteArray.size ≤ 64 := by
      simp only [switches,List.forall_mem_cons]
      decide +kernel
    exact fun r m => (this r m).trans max
  rw [parse_switch,pick_text short h]
  simp only [keywords,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at known
  obtain ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ := known <;> rfl

theorem read_machine (s : State) (rest : List String) : parse s ("-m"::"elf_x86_64"::rest) =
    parse ((noted s "m").link ({· with machine := some 62})) rest := by
  refine (read_short_valued (n := "m") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rfl (by decide +kernel) rfl).trans ?_
  have known : emulations.lookup "elf_x86_64" = some 62 := by decide +kernel
  simp only [apply,known]
  rfl

/-- The levels of `-O` that keep Bald's default. The reference ignores them all. -/
def levels : List String := ["-O1","-O2","-O3"]

theorem read_level {w : String} (h : w ∈ levels) (s : State) (rest : List String) : parse s (w::rest) = parse s rest := by
  simp only [levels,List.mem_cons,List.not_mem_nil,or_false] at h
  have plain : longName w = none ∧ (!w.startsWith "-" || w == "-") = false ∧ shortNullary.lookup w = none ∧
      w.startsWith "-O" = true ∧ w ≠ "--" := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  obtain ⟨l,d,c,o,ne⟩ := plain
  rw [parse]
  · simp only [l,d,c,o]
    simp
  · exact ne

theorem read_plugin (s : State) (x : String) (rest : List String) :
    parse s ("-plugin"::x::rest) = parse (noted s "plugin") rest :=
  (read_valued (n := "plugin") _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl).trans rfl

theorem read_hint (s : State) (x : String) (rest : List String) :
    parse s (("-plugin-opt=" ++ x)::rest) = parse (noted s "plugin-opt") rest := by
  have named : cut ("plugin-opt=" ++ x) = ("plugin-opt",some x) := by
    unfold cut
    simp only [String.toList_append,show "plugin-opt=".toList = "plugin-opt".toList ++ ['='] from rfl,List.append_assoc]
    have before : ∀ c ∈ "plugin-opt".toList, (c != '=') = true := fun c m => by
      have plain : '=' ∉ "plugin-opt".toList := by decide +kernel
      simp only [bne_iff_ne,ne_eq]
      rintro rfl
      exact plain m
    rw [List.takeWhile_append_of_pos before,List.dropWhile_append_of_pos before]
    simp
  have long : longName ("-plugin-opt=" ++ x) = some ("plugin-opt=" ++ x) := by
    have text : (("-plugin-opt=" ++ x).drop 1).toString = "plugin-opt=" ++ x := String.toList_inj.mp (by simp)
    have two : ("-plugin-opt=" ++ x).startsWith "--" = false := by simp
    have one : ("-plugin-opt=" ++ x).startsWith "-" = true := by simp
    have size : ¬ ("-plugin-opt=" ++ x).length < 3 := by
      rw [String.length_append,show "-plugin-opt=".length = 12 by decide +kernel]; omega
    have known : ("plugin-opt".length < 2 || ["o","l"].any ("plugin-opt".startsWith ·)) = false ∧
        ((nullary "plugin-opt").isSome || (valued "plugin-opt").isSome) = true ∧ 1 < "plugin-opt".length := by decide +kernel
    unfold longName
    simp only [text,two,one,size,named]
    simp [known]
  exact (read_joined rest long named (by decide +kernel) rfl).trans rfl

end CommandRead
