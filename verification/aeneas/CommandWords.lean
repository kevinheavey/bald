import Args
import LinkReferenceOptions

/-! One word of a command line, as Bald's translated bytes and as the text
that the reference reads, and what the reference does with each option of an
ordinary link. -/
open Aeneas Aeneas.Std Result
open LinkReference.Command
namespace CommandWords

/-- Read the bytes as Rust does when it makes a `String` of them. -/
def Text (a : Str) (w : String) : Prop :=
  alloc.string.String.Insts.CoreConvertFromShared0Str.from a = ok w

theorem Text.bytes {a : Str} {w : String} (h : Text a w) :
    w.toByteArray.data.toList = a.val.map fun b => b.val.toUInt8 := by
  unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
  split at h
  · rename_i x e
    simp only [ok.injEq] at h
    subst h
    simp only [String.fromUTF8?] at e
    split at e
    · simp only [Option.some.injEq] at e
      subst e
      simp [String.fromUTF8]
    · cases e
  · simp at h

theorem byte {b c : Std.U8} (h : b.val.toUInt8 = c.val.toUInt8) : b = c := by
  have := congrArg UInt8.toNat h
  simp only [Nat.toUInt8, UInt8.toNat_ofNat'] at this
  scalar_tac

theorem Text.unique {a b : Str} {w : String} (h : Text a w) (k : Text b w) : a = b := by
  have e := h.bytes.symm.trans k.bytes
  apply Slice.ext
  exact List.map_injective_iff.mpr (fun _ _ => byte) e

/-- The bytes of a text that is short enough for Rust. -/
def str (w : String) : Str := if h : w.toByteArray.size ≤ U32.max then toStr w h else toStr ""

theorem toStr_str (w : String) (h) : toStr w h = str w := by
  unfold str
  split
  · rfl
  · contradiction

/-- `str` for a short word, in a form that can be computed. -/
def lit (w : String) : Str :=
  if h : w.toByteArray.size ≤ 64 then toStr w (h.trans (by rw [U32.max_eq]; omega)) else toStr ""

theorem str_lit {w : String} (h : w.toByteArray.size ≤ 64) : str w = lit w := by
  rw [lit,dite_eq_left h,toStr_str]

theorem text_of_bytes {a : Str} {w : String} (h : a.val.map (fun b => b.val.toUInt8) = w.toByteArray.data.toList) :
    Text a w := by
  unfold Text alloc.string.String.Insts.CoreConvertFromShared0Str.from
  have key : (⟨(a.val.map fun b => b.val.toUInt8).toArray⟩ : ByteArray) = w.toByteArray := by
    apply ByteArray.ext
    simp [h]
  have valid : String.fromUTF8? w.toByteArray = some w := by
    simp only [String.fromUTF8?,w.isValidUTF8,↓reduceDIte]
    rfl
  rw [key]
  simp only [valid]

theorem Text.eq {a : Str} {w : String} (h : Text a w) (k : Text (str w) w) : a = str w := h.unique k

/-- The first row for a word. -/
def pick {α : Type} (rows : List (String × α)) (a : Str) : Option α :=
  match rows with
  | [] => none
  | (w,x)::rows => if a = str w then some x else pick rows a

open bald_args

/-- The spellings of the options that change how later inputs are read. -/
def scopes : List (String × bald_args_state.scope.ScopeOption) :=
  [("--as-needed",.AsNeeded true),("--no-as-needed",.AsNeeded false),
   ("--whole-archive",.WholeArchive true),("--no-whole-archive",.WholeArchive false),
   ("--push-state",.Push),("--pop-state",.Pop),
   ("--start-group",.Bracket .StartGroup),("-(",.Bracket .StartGroup),
   ("--end-group",.Bracket .EndGroup),("-)",.Bracket .EndGroup),
   ("--start-lib",.Bracket .StartLib),("--end-lib",.Bracket .EndLib)]

theorem parse_scope (a : Str) :
    bald_args_state.scope.ScopeOption.parse a = ok (pick scopes a) := by
  simp only [bald_args_state.scope.ScopeOption.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    scopes,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-- The spellings of the options that choose the kind of output or of library. -/
def modes : List (String × bald_args_spelling.link_mode.LinkMode) :=
  [("-static",.Static),("--static",.Static),
   ("-Bstatic",.Archive),("-dn",.Archive),("-non_shared",.Archive),
   ("-Bdynamic",.Dynamic),("-dy",.Dynamic),("-call_shared",.Dynamic),
   ("-pie",.Pie),("--pic-executable",.Pie),
   ("-no-pie",.Executable),("--no-pie",.Executable),("-nopie",.Executable),("--nopie",.Executable),
   ("-shared",.Shared false),("--shared",.Shared false),("-Bshareable",.Shared false),("--dll",.Shared true),
   ("-r",.Relocatable false),("--relocatable",.Relocatable false),("-i",.Relocatable false),("-Ur",.Relocatable true)]

theorem parse_mode (a : Str) :
    bald_args_spelling.link_mode.LinkMode.parse a = ok (pick modes a) := by
  simp only [bald_args_spelling.link_mode.LinkMode.parse,core.str.traits.PartialEqStr.eq,bind_ok,
    modes,pick,decide_eq_true_eq,toStr_str]
  simp only [apply_ite ok]

/-! The reference on one word. -/

theorem read_switch {s : State} {w n : String} {f : State → LinkObjects.ResultOf State} (rest : List String)
    (h : longName w = some n) (c : cut n = (n,none)) (long : ¬ n.length < 2)
    (v : ((valued n).isSome && !optionalValue.contains n) = false) (k : nullary n = some f) :
    parse s (w::rest) = apply s n f >>= (parse · rest) := by
  rw [parse]
  · simp only [h,c,long,v,k]
    simp
  · rintro rfl
    exact long (by simp [show n = "" by simpa using ((show longName "--" = some "" by decide +kernel).symm.trans h).symm])

theorem read_short_switch {s : State} {w n : String} {f : State → LinkObjects.ResultOf State} (rest : List String)
    (h : longName w = none) (d : (!w.startsWith "-" || w == "-") = false)
    (c : shortNullary.lookup w = some n) (k : nullary n = some f) :
    parse s (w::rest) = apply s n f >>= (parse · rest) := by
  rw [parse]
  · simp only [h,d,c,k]
    simp
  · rintro rfl
    exact absurd h (by decide +kernel)

theorem read_valued {s : State} {w n : String} {f : State → String → LinkObjects.ResultOf State} (x : String)
    (rest : List String) (h : longName w = some n) (c : cut n = (n,none)) (long : ¬ n.length < 2)
    (v : optionalValue.contains n = false) (k : valued n = some f) :
    parse s (w::x::rest) = apply s n (f · x) >>= (parse · rest) := by
  rw [parse]
  · simp only [h,c,long,v,k]
    simp
  · rintro rfl
    exact long (by simp [show n = "" by simpa using ((show longName "--" = some "" by decide +kernel).symm.trans h).symm])

theorem read_short_valued {s : State} {w n : String} {f : State → String → LinkObjects.ResultOf State} (x : String)
    (rest : List String) (h : longName w = none) (d : (!w.startsWith "-" || w == "-") = false)
    (o : w.startsWith "-O" = false) (l : ¬ w.length > 2)
    (c : shortNullary.lookup w = none) (b : (w.toList[1]?).bind (short.lookup ·) = some n) (k : valued n = some f) :
    parse s (w::x::rest) = apply s n (f · x) >>= (parse · rest) := by
  rw [parse]
  · simp only [h,d,o,c,b,k,l]
    simp
  · rintro rfl
    exact absurd h (by decide +kernel)

/-- A long option with its value after `=`. -/
theorem read_joined {s : State} {w raw n x : String} {f : State → String → LinkObjects.ResultOf State} (rest : List String)
    (h : longName w = some raw) (c : cut raw = (n,some x)) (long : ¬ n.length < 2) (k : valued n = some f) :
    parse s (w::rest) = apply s n (f · x) >>= (parse · rest) := by
  rw [parse]
  · simp only [h,c,long,k]
    simp
  · rintro rfl
    obtain rfl : raw = "" := by simpa using ((show longName "--" = some "" by decide +kernel).symm.trans h).symm
    exact nomatch (show cut "" = ("",none) by decide +kernel).symm.trans c

/-- A word that is not an option names a file. -/
def isFile (w : String) : Bool := !w.startsWith "-" || w == "-"

theorem read_file {s : State} {w : String} (rest : List String) (d : isFile w = true) :
    parse s (w::rest) = parse (s.add w) rest := by
  have l : longName w = none := by
    unfold isFile at d
    unfold longName
    rw [Bool.or_eq_true] at d
    rcases d with d | d
    · have : w.startsWith "--" = false := by
        simp only [Bool.not_eq_true',String.startsWith_string_eq_false_iff] at d ⊢
        exact fun h => d (.trans (by decide) h)
      simp only [this,d]
      simp
    · simp only [beq_iff_eq] at d
      subst d
      decide +kernel
  unfold isFile at d
  rw [parse]
  · simp only [l,d]
    simp
  · rintro rfl
    exact absurd l (by decide +kernel)

#print axioms parse_scope
#print axioms parse_mode
end CommandWords
