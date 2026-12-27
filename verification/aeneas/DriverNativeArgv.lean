import DriverNativeArgvMir

/-! Up to (and excluding) ParserDriver::select. The MIR verifier emits
DriverNativeArgvMir from the two normal link_info paths and Parse::prepare.
The program is supplied separately from the sequence yielded by argv. -/
namespace LinkReference.Equivalence.DriverNativeArgv
open Aeneas Aeneas.Std Result DriverGnuDomain DriverDriverSelect
open bald_args_types (Foreign Calls)

variable {δ ρ σ : Type} {disk : CoreLink.Files} {args : List String}

theorem ordered (xs : List Str) : collect xs = xs := by
  have aux (ys : List Str) (acc : List Str) :
      ys.foldl (fun a x => a ++ [x]) acc = acc ++ ys := by
    induction ys generalizing acc with
    | nil => simp
    | cons x ys ih => simp [ih]
  exact (aux xs []).trans (List.nil_append _)

/-- The short-word representation used by CommandWords.str. -/
def encode (w : String) : Str :=
  if h : w.toByteArray.size ≤ U32.max then toStr w h else toStr ""

def line (h : Domain disk args) : Slice Str :=
  Slice.from (args.map encode) (by have := bounded h; rw [List.length_map]; scalar_tac)

/-- The predicate here unfolds to CommandWords.Text in ProductionCommand.consume. -/
theorem raw (h : Domain disk args) :
    List.Forall₂ (fun s w => alloc.string.String.Insts.CoreConvertFromShared0Str.from s = ok w)
      (line h).val args := by
  have small : ∀ w ∈ args, w.toByteArray.size ≤ U32.max := by
    obtain ⟨s,ps,rfl,_,_,direct⟩ := h
    intro w hw
    rcases List.mem_append.mp hw with flag | file
    · have good : ∀ x ∈ (["-static"] ++ (if s then ["-s"] else []) ++
          ["-z","noexecstack","-o","out"]), x.toByteArray.size ≤ U32.max := by
        cases s <;> rw [U32.max_eq] <;> decide +kernel
      exact good w flag
    have hp := (direct w file).1
    simp only [path,Bool.and_eq_true,decide_eq_true_eq] at hp
    simpa using (hp.1.1.1.trans (show 255 ≤ U32.max by scalar_tac))
  rw [line, Slice.from_val]
  clear h
  induction args with
  | nil => exact .nil
  | cons w ws ih =>
    refine .cons ?_ (ih fun x hx => small x (List.mem_cons_of_mem w hx))
    rw [encode, dite_eq_left (small w List.mem_cons_self)]
    have key : (⟨((toStr w (small w List.mem_cons_self)).val.map
        fun b => b.val.toUInt8).toArray⟩ : ByteArray) = w.toByteArray := by
      apply ByteArray.ext
      have back (x : UInt8) : (⟨x.toBitVec⟩ : Std.U8).val.toUInt8 = x := by
        change UInt8.ofNat x.toNat = x
        simp
      simp only [LiteralText.toStr_val, List.map_map, Function.comp_def, back]
      simp
    have valid : String.fromUTF8? w.toByteArray = some w := by
      simp only [String.fromUTF8?,w.isValidUTF8,↓reduceDIte]
      rfl
    rw [alloc.string.String.Insts.CoreConvertFromShared0Str.from, key]
    simp only [valid]

theorem ordinary (h : Domain disk args) (word : Word) :
    prepare word (collect (line h).val) = ok (⟨false, [], 0⟩, (line h).val) := by
  have first : (line h).val.head? = some (toStr "-static") := by
    rw [line, Slice.from_val]
    obtain ⟨s,ps,rfl,_⟩ := h
    cases s <;> simp [argv, encode, show "-static".utf8ByteSize ≤ U32.max by rw [U32.max_eq]; decide +kernel]
  have ne : toStr "-static" ≠ header := by
    rw [header, Ne, LiteralText.toStr_inj]
    decide
  simp [ordered, prepare, first, ne, emptyParse]

variable [Foreign σ] [Calls σ]

/-- Preserve every occurrence, both diagnostic paths and all three link
slots. The environment argument represents std::env::var(...).ok().
The link caller supplies defaultPe. The options caller below fixes it. -/
theorem handoff (os : UnixName bfd) (h : Domain disk args)
    (word : Word) (env : String → Option Str) (diag : δ) (info : LinkInfo ρ) (pe : Bool) :
    inner word env diag info (args.map encode) (some bfd.val) pe =
      ok ⟨some bfd.val, line h, pe, env "LDEMULATION", true, ["LDEMULATION"],
          ⟨false, [], 0⟩, diag, info.isSome, info.map (·.1), info.map (·.2.1), info.map (·.2.2)⟩ := by
  rw [show args.map encode = (line h).val by rw [line, Slice.from_val]]
  simp only [inner, ordinary h, bind_ok, flag_bfd os]
  cases info <;> simp

theorem direct (os : UnixName bfd) (h : Domain disk args) (word : Word)
    (env : String → Option Str) (absent : env "LDEMULATION" = none) (diag : δ) :
    options word env diag (args.map encode) (some bfd.val) =
      ok ⟨some bfd.val, line h, false, none, true, ["LDEMULATION"], ⟨false, [], 0⟩,
          diag, false, none, none, none⟩ := by
  rw [options, handoff os h, absent]
  rfl

/-- The actual link caller, with an explicit name and PE default off.
The new probe starts false. Banner and rejected-input slots are borrowed
unchanged, including any earlier diagnostic state. -/
theorem linkDirect (os : UnixName bfd) (h : Domain disk args) (word : Word)
    (env : String → Option Str) (absent : env "LDEMULATION" = none)
    (diag : δ) (banner : Option String) (rejected : ρ) :
    link word env diag (args.map encode) bfd.val false banner rejected =
      ok ⟨some bfd.val, line h, false, none, true, ["LDEMULATION"], ⟨false, [], 0⟩,
          diag, true, some false, some banner, some rejected⟩ := by
  rw [link, handoff os h, absent]
  rfl

#print axioms linkDirect
#print axioms ordered
#print axioms raw
#print axioms ordinary
#print axioms handoff
#print axioms direct
end LinkReference.Equivalence.DriverNativeArgv
