import DriverDriverEmulationWords
import DriverGnuDomain
import ArgsPeGnu

/-! Boundary with DriverProductionCommand.selector. The emulation entry
and that selector import separate extractions of the Rust enum. Project
each constructor into the selector's actual translated type. -/
open Aeneas Aeneas.Std Result
namespace LinkReference.Equivalence.DriverDriverEmulation
open DriverGnuDomain
attribute [local implicit_reducible] Str
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

def project : bald_args_types.bald_args_pe_gnu.Emulation → bald_args_pe_gnu.Emulation
  | .Pe => .Pe
  | .I386Pe => .I386Pe
  | .I386Pep => .I386Pep
  | .Other => .Other

-- Definitionally CommandWords.Text without requiring the entire parser translation.
abbrev Word (a : Str) (w : String) :=
  alloc.string.String.Insts.CoreConvertFromShared0Str.from a = ok w

-- Byte lemmas adapted from CommandWords and CommandNumbers for this standalone extraction.
private theorem Word.bytes {a : Str} {w : String} (h : Word a w) :
    w.toByteArray.data.toList = a.val.map fun b => b.val.toUInt8 := by
  unfold Word alloc.string.String.Insts.CoreConvertFromShared0Str.from at h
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

private theorem ascii_bytes {cs : List Char} (small : ∀ c ∈ cs, c.toNat < 128) :
    (String.ofList cs).toByteArray.data.toList = cs.map (·.toNat.toUInt8) := by
  have one : ∀ c : Char, c.toNat < 128 → String.utf8EncodeChar c = [c.toNat.toUInt8] := by
    intro c h
    have : c.val.toNat ≤ 127 := by change c.toNat ≤ 127; omega
    unfold String.utf8EncodeChar
    simp only [this,↓reduceIte]
    rfl
  rw [String.toByteArray_ofList,List.utf8Encode]
  simp only [List.data_toByteArray,List.toList_toArray]
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,one c (small c List.mem_cons_self),ih fun d m => small d (List.mem_cons_of_mem _ m)]
    rfl

private theorem text_values {a : Str} {w : String} (t : Word a w) (small : ∀ c ∈ w.toList, c.toNat < 128) :
    a.val.map UScalar.val = w.toList.map Char.toNat := by
  have b := Word.bytes t
  rw [← String.ofList_toList (s := w),ascii_bytes small] at b
  have back : ∀ x : Std.U8, x.val.toUInt8.toNat = x.val := fun x => Nat.mod_eq_of_lt (by scalar_tac)
  have both := congrArg (List.map UInt8.toNat) b
  simp only [List.map_map,Function.comp_def,back] at both
  rw [← both]
  refine List.map_congr_left fun c m => ?_
  exact Nat.mod_eq_of_lt (Nat.lt_trans (small c m) (by decide))

private abbrev Good (p : String) :=
  (∀ c ∈ p.toList, c.toNat < 128) ∧
  ((p.toList.map Char.toNat)[0]? = some 45 → (p.toList.map Char.toNat)[1]? ≠ some 109) ∧
  (p.toList.map Char.toNat).getLast? ≠ some 101 ∧ (p.toList.map Char.toNat).getLast? ≠ some 112

private theorem file {p : String} (h : path p = true) : Good p := by
  simp only [path,Bool.and_eq_true,List.all_eq_true] at h
  obtain ⟨⟨⟨_,last⟩,first⟩,all⟩ := h
  have alpha (c : Char) (hc : c.isAlphanum = true) : 45 < c.toNat ∧ c.toNat < 128 := by
    simp [Char.isAlphanum,Char.isAlpha,Char.isLower,Char.isUpper,Char.isDigit,
      UInt32.le_iff_toNat_le] at hc
    omega
  refine ⟨?_,?_,?_⟩
  · intro c m
    have ok := all c m
    simp at ok
    rcases ok with a | rfl | rfl | rfl
    · exact (alpha c a).2
    all_goals decide
  · cases eq : p.toList with
    | nil => simp
    | cons c cs =>
      rw [eq] at first
      have lt := (alpha c first).1
      simp [show c.toNat ≠ 45 by omega]
  · change p.toSlice.endsWith ".o" = true at last
    rw [String.Slice.endsWith_string_iff,String.copy_toSlice] at last
    obtain ⟨xs,e⟩ := last
    rw [← e,List.map_append,List.getLast?_append]
    change (some 111 : Option Nat) ≠ some 101 ∧ some 111 ≠ (some 112 : Option Nat)
    decide

private theorem raw {s : Str} {p : String} (r : Word s p) (g : Good p) : NoM s ∧ Quiet s := by
  obtain ⟨small,nm,e,f⟩ := g
  have values := text_values r small
  rw [← values] at nm e f
  have no : NoM s := by
    intro a b
    simp only [List.getElem?_map,a,b,Option.map_some] at nm
    exact nm rfl rfl
  refine ⟨no,quiet no ⟨?_,?_⟩ ?_⟩
  · intro a
    rw [List.getLast?_map,a] at e
    exact e rfl
  · intro a
    rw [List.getLast?_map,a] at f
    exact f rfl
  · intro ge
    rcases Nat.eq_or_lt_of_le ge with eq | lt
    · simp [Str.boundary,eq]
    have m : s.val[3].val ∈ p.toList.map Char.toNat := by
      rw [← values]
      exact List.mem_map_of_mem (List.getElem_mem lt)
    obtain ⟨c,mem,eq⟩ := List.mem_map.mp m
    simp [Str.boundary,lt,← eq,small c mem]

theorem words {line : Slice Str} {strip : Bool} {paths : List String}
    (pathsOk : ∀ p ∈ paths, path p = true)
    (texts : List.Forall₂ Word line.val (argv strip paths)) :
    ∀ w ∈ line.val, NoM w ∧ Quiet w := by
  have all : ∀ p ∈ argv strip paths, Good p := by
    intro p hp
    rcases List.mem_append.mp hp with flag | input
    · have ascii (s : String) : (∀ c ∈ s.toList, c.toNat < 128) ↔
          s.toList.all (fun c => decide (c.toNat < 128)) = true := by simp
      cases strip <;> simp at flag
      · rcases flag with rfl | rfl | rfl | rfl | rfl <;> simp only [Good,ascii] <;> decide +kernel
      · rcases flag with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Good,ascii] <;> decide +kernel
    exact file (pathsOk p input)
  generalize argv strip paths = ps at all texts
  generalize line.val = ws at texts ⊢
  induction texts with
  | nil => simp
  | cons head _ ih =>
    intro w mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact raw head (all _ List.mem_cons_self)
    exact ih (fun p m => all p (List.mem_cons_of_mem _ m)) w tail

open bald_args_types in
/-- From the raw command line to the Other argument of
DriverProductionCommand.selector, assuming only its GNU program branch.
The four Foreign table functions are arbitrary, even if they fail. -/
theorem selectorInput {σ : Type} [bald_args_types.Foreign σ] {line : Slice Str} {args : List String}
    {disk : CoreLink.Files} (h : Domain disk args) (texts : List.Forall₂ Word line.val args) :
    (∀ w ∈ line.val, NoM w) ∧
    bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) line false none = ok .Other ∧
    (do let e ← bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) line false none
        e.is_pe) = ok false ∧
    (do let e ← bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) line false none
        ok (project e)) = ok .Other ∧
    _root_.bald_args_pe_gnu.Emulation.Other.is_pe = ok false := by
  obtain ⟨strip,paths,rfl,_,_,direct⟩ := h
  have all := words (line := line) (fun p m => (direct p m).1) texts
  have em := ordinary (args := line) (fun w m => (all w m).2)
  refine ⟨fun w m => (all w m).1,em.1,em.2,by simp [em.1,project],?_⟩
  simp [_root_.bald_args_pe_gnu.Emulation.is_pe,core.cmp.PartialEq.ne.trait_default,
    core.cmp.PartialEq.ne.default,_root_.bald_args_pe_gnu.Emulation.Insts.CoreCmpPartialEqEmulation.eq]

private theorem literal (p : String) (h) : Word (toStr p h) p := by
  have eq : ByteArray.mk ((Slice.val (toStr p h)).map fun b => b.val.toUInt8).toArray =
      p.toByteArray := by
    apply ByteArray.ext
    rw [LiteralText.toStr_val,List.map_map]
    have id' : (fun x : UInt8 => (⟨x.toBitVec⟩ : Std.U8).val.toUInt8) = id := by
      funext x
      change x.toNat.toUInt8 = x
      simp
    simp [Function.comp_def,id']
  unfold Word alloc.string.String.Insts.CoreConvertFromShared0Str.from
  rw [eq]
  simp [String.fromUTF8?,p.isValidUTF8,String.fromUTF8]

open bald_args_types in
/-- Both strip settings, with actual -z and -o operands. The same argv
selects a PE emulation if the environment supplies i386pe. -/
theorem pcPair {σ : Type} [bald_args_types.Foreign σ] (strip : Bool) :
    ∃ line : Slice Str, List.Forall₂ Word line.val (argv strip ["a.o","b.o"]) ∧
    (∀ w ∈ line.val, NoM w) ∧
    bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) line false none = ok .Other ∧
    bald_args_types.bald_args_pe_gnu.emulation .Gnu (some bfd) line false (some (toStr "i386pe")) =
      ok .I386Pe := by
  let ws := [toStr "-static"] ++ (if strip then [toStr "-s"] else []) ++
    [toStr "-z",toStr "noexecstack",toStr "-o",toStr "out",toStr "a.o",toStr "b.o"]
  let line : Slice Str := Slice.from ws (by
    have : ws.length ≤ 8 := by unfold ws; split <;> simp
    scalar_tac)
  have texts : List.Forall₂ Word line.val (argv strip ["a.o","b.o"]) := by
    simp only [line,Slice.from_val,ws,argv]
    cases strip <;> simp only [ite_true,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
    all_goals repeat' first | exact List.Forall₂.nil | refine List.Forall₂.cons (literal _ _) ?_
  have all := words (line := line) (paths := ["a.o","b.o"]) (by decide +kernel) texts
  have q := fun w m => (all w m).2
  exact ⟨line,texts,fun w m => (all w m).1,(ordinary (args := line) q).1,
    (environment (args := line) q).1⟩

#print axioms pcPair
#print axioms words
#print axioms selectorInput
end LinkReference.Equivalence.DriverDriverEmulation
