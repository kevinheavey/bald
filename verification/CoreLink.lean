import RelrNumber

/-! What the linkers for every format share. Nothing here may mention a
format. The `PeLink`, `WasmLink` and `MachoLink` modules import this and
never each other. `scripts/check-lean-formats.py` enforces both rules. -/
namespace CoreLink

abbrev Result := Except String

def require (test : Bool) (reason : String) : Result Unit :=
  if test then .ok () else .error reason

/-- A successful computation succeeded at every step. -/
theorem bind_ok {x : Result α} {f : α → Result β} {y : β} :
    x >>= f = .ok y ↔ ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x <;> simp [Bind.bind,Except.bind]

theorem require_ok {test : Bool} {reason : String} {u : Unit} : require test reason = .ok u ↔ test = true := by
  cases test <;> simp [require]

/-- Check a fact and keep its proof. -/
def need (p : Prop) [Decidable p] (reason : String) : Result (PLift p) :=
  if h : p then .ok ⟨h⟩ else .error reason

/-- Check a fact about every member of a list and keep the proof. The error
names the first one that fails. -/
def needAll (xs : List α) (p : α → Prop) [DecidablePred p] (reason : α → String) :
    Result (PLift (∀ x ∈ xs, p x)) :=
  if h : ∀ x ∈ xs, p x then .ok ⟨h⟩
  else .error (((xs.find? fun x => !decide (p x)).map reason).getD "")

/-- Run a check on every member of a list, up to the first that fails. -/
def each (xs : List α) (check : α → Result Unit) : Result Unit :=
  match xs with
  | [] => .ok ()
  | x::xs => do check x; each xs check

theorem each_ok {xs : List α} {check : α → Result Unit} (h : each xs check = .ok ()) :
    ∀ x ∈ xs, check x = .ok () := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨_,hx,hs⟩ := bind_ok.mp h
    simp only [List.mem_cons,forall_eq_or_imp]
    exact ⟨hx,ih hs⟩

/-- Name the file that an error is about. -/
def label (path : String) (r : Result α) : Result α :=
  r.mapError fun e => s!"{path}: {e}"

/-- Report an error as a failure of the command. -/
def get (r : Result α) : IO α := IO.ofExcept (r.mapError IO.userError)

/-- A little-endian number of `n` bytes, which must all exist. -/
def field (b : ByteArray) (p n : Nat) : Result Nat :=
  if p+n ≤ b.size then .ok (Relr.Elf.number b p n)
  else .error s!"truncated field at {p}"

/-- Little-endian bytes. -/
def le (width value : Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity width
  let mut v := value
  for _ in [:width] do
    out := out.push v.toUInt8
    v := v/256
  return out

def join (parts : List ByteArray) : ByteArray := parts.foldl (· ++ ·) .empty

/-- Exactly `n` bytes from position `p`. -/
def slice (b : ByteArray) (p n : Nat) : Result ByteArray :=
  if p+n ≤ b.size then .ok (b.extract p (p+n))
  else .error s!"truncated data at {p}"

theorem slice_ok {b d : ByteArray} {p n : Nat} (ok : slice b p n = .ok d) :
    p+n ≤ b.size ∧ d = b.extract p (p+n) := by
  unfold slice at ok
  split at ok
  · cases ok; exact ⟨‹_›,rfl⟩
  · cases ok

/-- Two's complement reading of an `n`-byte number. -/
def signed (n value : Nat) : Int :=
  if value < 2^(8*n-1) then value else (value : Int)-2^(8*n)

/-- Names are byte strings. Each byte becomes the character with that
code, so different spellings are always different strings. -/
def ofLetters (codes : List Nat) : String := String.ofList (codes.map Char.ofNat)

private def pushLetters : List Nat → String → String
  | [], s => s
  | c::cs, s => pushLetters cs (s.push (Char.ofNat c))
private theorem pushLetters_eq (cs : List Nat) (s : String) : pushLetters cs s = s ++ ofLetters cs := by
  induction cs generalizing s with
  | nil => simp [pushLetters,ofLetters]
  | cons c cs ih => apply String.toList_injective; simp [pushLetters,ih,ofLetters]
/-- The same without a list of characters, for the many names of an input. -/
def spellLetters (codes : List Nat) : String := pushLetters codes ""
@[csimp] theorem ofLetters_direct : ofLetters = spellLetters := by
  funext cs; simp [spellLetters,pushLetters_eq]

def letters (s : String) : List Nat := s.toList.map Char.toNat

def spell (b : ByteArray) : String := ofLetters (b.data.toList.map UInt8.toNat)

/-- The name that text from the command line or a script stands for. -/
def named (s : String) : String := spell s.toUTF8

/-- The bytes of a name. -/
def plain (s : String) : ByteArray := ⟨(letters s).toArray.map Nat.toUInt8⟩

theorem letters_exact {codes : List Nat} (small : ∀ c ∈ codes, c < 256) :
    letters (ofLetters codes) = codes := by
  simp only [letters,ofLetters,String.toList_ofList,List.map_map]
  conv => rhs; rw [← List.map_id codes]
  apply List.map_congr_left
  intro c mem
  have valid : c.isValidChar := .inl (by have := small c mem; omega)
  simp [Char.ofNat,valid,Char.toNat,Char.ofNatAux]

/-- A name keeps every byte that it was read from. -/
theorem plain_spell (b : ByteArray) : plain (spell b) = b := by
  unfold plain spell
  rw [letters_exact (by simp only [List.mem_map]; rintro _ ⟨c,_,rfl⟩; exact c.toNat_lt)]
  apply ByteArray.ext
  simp [Function.comp_def]

/-- Position of the first NUL from `p`, or `stop` if there is none before it. -/
def findZero (b : ByteArray) (p stop : Nat) : Nat :=
  if p < stop then if b.get! p == 0 then p else findZero b (p+1) stop else stop
termination_by stop-p

theorem findZero_exact (b : ByteArray) (h : p ≤ stop) :
    p ≤ findZero b p stop ∧ findZero b p stop ≤ stop ∧
    (∀ i, p ≤ i → i < findZero b p stop → b.get! i ≠ 0) ∧
    (findZero b p stop < stop → b.get! (findZero b p stop) = 0) := by
  fun_induction findZero b p stop with
  | case1 p _ zero => exact ⟨Nat.le_refl _,h,fun _ _ _ => by omega,fun _ => by simpa using zero⟩
  | case2 p inside other ih =>
    have ⟨low,high,before,found⟩ := ih inside
    refine ⟨by omega,high,fun i le lt => ?_,found⟩
    by_cases same : i = p
    · subst same; simpa using other
    · exact before i (by omega) lt
  | case3 => exact ⟨h,Nat.le_refl _,fun _ _ _ => by omega,fun _ => by omega⟩

/-- Two digits for each byte. -/
def hex (b : ByteArray) : String :=
  String.ofList (b.toList.flatMap fun c => [Nat.digitChar (c.toNat/16),Nat.digitChar (c.toNat%16)])

/-- The bytes from `p` up to the first NUL, or `limit` bytes without one.
The end of the file also ends the name. -/
def text (b : ByteArray) (p limit : Nat) : String :=
  spell (b.extract p (findZero b p (min b.size (p+limit))))

/-- A field to fill in. `κ` says how to compute and encode the value and
`τ` names what it refers to. Both belong to the format. -/
structure Fixup (κ τ : Type) where
  /-- From the start of the contents that hold the field. -/
  offset : Nat
  kind : κ
  target : τ
  /-- Only what the relocation record states. An addend stored in the
  field stays there, and the relocation formula reads it. -/
  addend : Int := 0
  deriving Repr, Inhabited, DecidableEq

/-- A file inside an archive. -/
structure Member where
  name : String
  /-- What messages call it: `libx.a(y.o)`, or the path of the file that
  a thin archive names. -/
  path : String
  /-- Position of the member's header, which its index entries give. -/
  offset : Nat
  data : ByteArray
  deriving Inhabited

/-- A name that a file defines. `δ` is what the format compares when two
files define it. -/
structure Offer (δ : Type) where
  name : String
  /-- The defining row in the file's symbol table. -/
  symbol : Nat
  claim : δ
  deriving Repr, Inhabited

/-- A name that a file needs from elsewhere. -/
structure Demand where
  name : String
  symbol : Nat
  /-- Whether an archive member may be loaded to supply it. -/
  pulls : Bool
  /-- Whether the link fails if nothing supplies it. -/
  strict : Bool
  deriving Repr, Inhabited, DecidableEq

/-- All that symbol resolution sees of one input. -/
structure Summary (δ : Type) where
  path : String
  offers : Array (Offer δ)
  demands : Array Demand
  deriving Inhabited

/-- How a format chooses between two definitions of a name. The first
argument is the name and the second the current choice. The result says
whether the newcomer replaces it, and the claim that then stands. An
error reports a conflict. -/
abbrev Join (δ : Type) := String → δ → δ → Result (Bool × δ)

/-- A range of loaded memory and the part of the file that fills it.
Memory beyond `stored` is zero. -/
structure Region where
  name : String
  address : Nat
  size : Nat
  offset : Nat
  stored : Nat
  read : Bool
  write : Bool
  execute : Bool
  deriving Repr, Inhabited, DecidableEq

/-- The file position of `n` stored bytes at an address. -/
def Region.position (r : Region) (address n : Nat) : Option Nat :=
  if r.address ≤ address ∧ address+n ≤ r.address+min r.size r.stored then
    some (r.offset+(address-r.address)) else none

end CoreLink
