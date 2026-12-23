import ResponseTable

/-! The Rust response-file transition functions. POSIX lookahead is an
arbitrary successful callback. Windows backslash counts range over usize.
The writer bounds mirror the two checked operations on a pending run. -/
open Aeneas Aeneas.Std Result bald_response_bytes bald_response_bytes.quoting
namespace CliResponse.Extracted

set_option maxHeartbeats 2000000

/-- Outside double quotes GNU strips a backslash only when unquoted.
Inside double quotes it has a short escape alphabet. -/
def escape (gnu : Bool) (q : Quote) (next : Option Std.U8) : Step × Quote :=
  let enabled := !gnu || match q, next with
    | .Unquoted, _ | .Double, none => true
    | .Single, _ => false
    | .Double, some b => [10, 34, 36, 92, 96].contains b.val
  if !enabled then (⟨1#usize, some 92#u8⟩, q)
  else match next with
    | none => (⟨1#usize, if gnu then none else some 92#u8⟩, q)
    | some b => (⟨2#usize, if gnu && b.val == 10 then none else some b⟩, q)

/-- A separator is literal inside either quote context. A quote of the
opposite kind is literal too. -/
def parseStep (gnu : Bool) (q : Quote) (b : Std.U8) (next : Option Std.U8) : Step × Quote :=
  let literal : Step × Quote := (⟨1#usize, some b⟩, q)
  match byteKind gnu b.val, q with
  | .plain, _ => literal
  | .space, .Unquoted => (⟨0#usize, none⟩, q)
  | .space, _ => literal
  | .syntax, _ =>
    if b = 92#u8 then escape gnu q next
    else match q with
      | .Unquoted => (⟨1#usize, none⟩, if b = 34#u8 then .Double else .Single)
      | .Single => if b = 39#u8 then (⟨1#usize, none⟩, .Unquoted) else literal
      | .Double => if b = 34#u8 then (⟨1#usize, none⟩, .Unquoted) else literal

variable {T : Type} (look : core.ops.function.FnOnce T Unit (Option Std.U8)) (arg : T)

private theorem backslash (gnu : Bool) (q : Quote) (next : Option Std.U8)
    (read : look.call_once arg () = ok next) :
    posix_step gnu look q 92#u8 arg = ok (escape gnu q next) := by
  have lookup : posix_byte_kind gnu 92#u8 = ok .Syntax := by
    rw [table]; cases gnu <;> rfl
  cases q <;> cases gnu <;> cases next <;>
    simp [posix_step, lookup, PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,
      Quote.Insts.CoreCmpPartialEqQuote.eq, Discriminant.read_discriminant,
      PosixByte.read_discriminant, Quote.read_discriminant, read, core.bool.Bool.then_some,
      escape]
  all_goals try rfl
  rename_i v
  split
  case h_6 =>
    rename_i h92 h34 h36 h96 h10
    have misses : v.val ≠ 10 ∧ v.val ≠ 34 ∧ v.val ≠ 36 ∧ v.val ≠ 92 ∧ v.val ≠ 96 :=
      ⟨fun h => h10 (UScalar.eq_of_val_eq h), fun h => h34 (UScalar.eq_of_val_eq h),
        fun h => h36 (UScalar.eq_of_val_eq h), fun h => h92 (UScalar.eq_of_val_eq h),
        fun h => h96 (UScalar.eq_of_val_eq h)⟩
    rw [ite_eq_left misses]
    simp
    rfl
  all_goals
    simp only [bind_ok, ↓reduceIte]
    conv =>
      rhs
      arg 1
      rw [ite_eq_right (by decide)]

theorem posix (gnu : Bool) (q : Quote) (b : Std.U8) (next : Option Std.U8)
    (read : look.call_once arg () = ok next) :
    posix_step gnu look q b arg = ok (parseStep gnu q b next) := by
  cases cls : byteKind gnu b.val with
  | plain =>
    simp [posix_step, table, cls, kind, PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,
      parseStep]
  | space =>
    have ws := cls
    unfold byteKind at ws
    split at ws
    · rename_i h
      have noSlash : b ≠ 92#u8 := by intro eq; subst b; simp at h
      have noSingle : b ≠ 39#u8 := by intro eq; subst b; simp at h
      have noDouble : b ≠ 34#u8 := by intro eq; subst b; simp at h
      cases q <;>
        simp [posix_step, table, cls, kind, PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,
          Quote.Insts.CoreCmpPartialEqQuote.eq, Discriminant.read_discriminant,
          PosixByte.read_discriminant, Quote.read_discriminant, parseStep, noSlash]
      all_goals split <;> first | rfl | contradiction
    · split at ws <;> cases ws
  | «syntax» =>
    have sym := cls
    unfold byteKind at sym
    split at sym
    · cases sym
    split at sym
    · rename_i h
      rcases h with e | e | e
      · have eq : b = 34#u8 := UScalar.eq_of_val_eq e
        subst b
        cases q <;> simp only [posix_step, table, cls, parseStep] <;>
          simp [kind, PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,
            Quote.Insts.CoreCmpPartialEqQuote.eq, Discriminant.read_discriminant,
            PosixByte.read_discriminant, Quote.read_discriminant] <;> rfl
      · have eq : b = 39#u8 := UScalar.eq_of_val_eq e
        subst b
        cases q <;> simp only [posix_step, table, cls, parseStep] <;>
          simp [kind, PosixByte.Insts.CoreCmpPartialEqPosixByte.eq,
            Quote.Insts.CoreCmpPartialEqQuote.eq, Discriminant.read_discriminant,
            PosixByte.read_discriminant, Quote.read_discriminant] <;> rfl
      · have eq : b = 92#u8 := UScalar.eq_of_val_eq e
        subst b
        rw [backslash look arg gnu q next read]
        cases q <;> simp only [parseStep, cls, ↓reduceIte]
    · cases sym

def windowsQuote (quoted pair : Bool) (n : Nat) : Step × Bool :=
  if n % 2 = 1 then (⟨1#usize, some 34#u8⟩, quoted)
  else if quoted && pair then (⟨2#usize, some 34#u8⟩, true)
  else (⟨1#usize, none⟩, !quoted)

theorem quoted_step (quoted pair : Bool) (n : Std.Usize) :
    ∃ half : Std.Usize, half.val = n.val / 2 ∧
      windows_step quoted n (some 34#u8) pair =
        ok ((half, (windowsQuote quoted pair n.val).1), (windowsQuote quoted pair n.val).2) := by
  obtain ⟨half, div, hv⟩ := UScalar.div_spec n (y := 2#usize) (by decide)
  refine ⟨half, hv, ?_⟩
  rcases show n.val % 2 = 0 ∨ n.val % 2 = 1 by omega with even | odd <;>
    cases quoted <;> cases pair <;>
    simp [windows_step, core.num.Usize.is_multiple_of, UScalar.is_multiple_of,
      windowsQuote, *] <;> rfl

theorem windows_eof (quoted pair : Bool) (n : Std.Usize) :
    windows_step quoted n none pair = ok ((n, ⟨0#usize, none⟩), quoted) := rfl

def windowsSpace (n : Nat) : Bool :=
  decide (n = 0 ∨ n = 9 ∨ n = 10 ∨ n = 13 ∨ n = 32)

private theorem winSpace (b : Std.U8) :
    windows_response_whitespace b = ok (windowsSpace b.val) := by
  unfold windows_response_whitespace
  split <;> try rfl
  rename_i h0 h32 h9 h13 h10
  simp [windowsSpace]
  exact ⟨fun h => h0 (UScalar.eq_of_val_eq h), fun h => h9 (UScalar.eq_of_val_eq h),
    fun h => h10 (UScalar.eq_of_val_eq h), fun h => h13 (UScalar.eq_of_val_eq h),
    fun h => h32 (UScalar.eq_of_val_eq h)⟩

theorem windows_other (quoted pair : Bool) (n : Std.Usize) (b : Std.U8)
    (other : b ≠ 34#u8) :
    windows_step quoted n (some b) pair =
      ok ((n, if !quoted && windowsSpace b.val then ⟨0#usize, none⟩
              else ⟨1#usize, some b⟩), quoted) := by
  simp only [windows_step]
  split
  · exact False.elim (other rfl)
  · cases quoted <;> cases h : windowsSpace b.val <;> simp [winSpace, h]

end CliResponse.Extracted

open CliResponse.Extracted
#print axioms posix
#print axioms quoted_step
#print axioms windows_other
