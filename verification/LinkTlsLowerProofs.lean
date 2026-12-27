import LinkTlsLower
import LinkReferenceInput

/-! A small decoder for the replacement instructions, independent of
the tables that choose them. Run each replacement from an arbitrary
register file. It leaves the address or offset which the original call
or load produced, changes no other register and ends at the same PC. -/
namespace LinkReference.TlsLower
open LinkLayout LinkObjects Relr.Elf

abbrev Regs := Nat → Nat

def set (s : Regs) (r v : Nat) : Regs := fun i => if i = r then v % 2^64 else s i

/-- The signed 32-bit operand, as an unsigned 64-bit register value. -/
def operand (a b c d : Nat) : Nat :=
  let x := a + 256*b + 65536*c + 16777216*d
  if x < 2^31 then x else x + (2^64 - 2^32)

/-- Read an instruction and execute it. The word at %fs:0 is the thread
pointer itself. Operand size and segment prefixes are padding on the
two instructions that follow them here. -/
def exec (tp : Nat) (s : Regs) : List Nat → Option (Regs × List Nat)
  | 0x64::0x48::0x8b::0x04::0x25::0::0::0::0::rest => some (set s 0 tp,rest)
  -- With RAX clear, this reads the same word.
  | 0x64::0x48::0x8b::0::rest => if s 0 = 0 then some (set s 0 tp,rest) else none
  | 0x31::0xc0::rest => some (set s 0 0,rest)
  | 0x48::0x31::0xc0::rest => some (set s 0 0,rest)
  | 0x48::0x2d::a::b::c::d::rest => some (set s 0 (s 0 + 2^64 - operand a b c d),rest)
  | 0x90::rest => some (s,rest)
  | 0x0f::0x1f::0x80::_::_::_::_::rest => some (s,rest)
  | 0x0f::0x1f::0x44::_::_::rest => some (s,rest)
  | 0x0f::0x1f::0x84::_::_::_::_::_::rest => some (s,rest)
  | rex::op::m::a::b::c::d::rest => do
    guard (0x48 ≤ rex && rex < 0x50)
    let low := m % 8 + 8*(rex % 2)
    let v := operand a b c d
    if op == 0xc7 && m / 8 == 24 then return (set s low v,rest)
    if op == 0x81 && m / 8 == 24 then return (set s low (s low + v),rest)
    -- lea disp32(%low),%high. RSP and R12 would name a SIB byte.
    guard (op == 0x8d && m / 64 == 2 && m % 8 != 4)
    return (set s (m / 8 % 8 + 8*(rex / 4 % 2)) (s low + v),rest)
  | _ => none

def strip : List Nat → List Nat
  | 0x66::rest => strip rest
  | 0x2e::rest => strip rest
  | xs => xs

def run (tp : Nat) : Nat → Regs → List Nat → Option Regs
  | _,s,[] => some s
  | 0,_,_ => none
  | n+1,s,xs => (exec tp s (strip xs)).bind fun (t,rest) => run tp n t rest

def Form.install (f : Form) (d : List Nat) : List Nat :=
  match f.imm with
  | some i => f.code.take i ++ d ++ f.code.drop (i+4)
  | none => f.code

theorem set_same (s : Regs) (r v w : Nat) : set (set s r v) r w = set s r w := by
  funext i
  unfold set
  split <;> rfl

theorem set_read (s : Regs) (r v : Nat) : set s r v r = v % 2^64 := by simp [set]

/-- The call returns the address in RAX. The replacement computes the
same address, given that the field holds the offset from TP. -/
theorem gd_result {before after : List Nat} {f : Form} {c : Callee}
    (found : gdForm before after = some (f,c)) (tp : Nat) (s : Regs) (w x y z : Nat) :
    run tp 3 s (f.install [w,x,y,z]) =
      some (set s 0 (tp % 2^64 + operand w x y z)) := by
  -- Reduce the concrete instruction streams directly to the two writes to RAX.
  have result := congrArg some (set_same s 0 tp (tp % 2^64 + operand w x y z))
  unfold gdForm at found
  dsimp only at found
  split at found
  · cases found; exact result
  split at found
  · cases found; exact result
  split at found
  · cases found; exact result
  · cases found

/-- DTPOFF fields in code are lowered to TPOFF, so the module base must
become the thread pointer. -/
theorem ld_result {before after : List Nat} {f : Form} {c : Callee}
    (found : ldForm before after = some (f,c)) (tp : Nat) (s : Regs) :
    run tp 3 s (f.install []) = some (set s 0 tp) := by
  unfold ldForm at found
  split at found
  · contradiction
  split at found
  · cases found; rfl
  split at found
  · cases found; rfl
  split at found
  · cases found; rfl
  · contradiction

private theorem digits {gap : Nat} (small : gap < 2^31) :
    operand (gap % 256) (gap / 256 % 256) (gap / 65536 % 256) (gap / 16777216 % 256) = gap := by
  unfold operand
  have : gap % 256 + 256*(gap / 256 % 256) + 65536*(gap / 65536 % 256) +
      16777216*(gap / 16777216 % 256) = gap := by omega
  simp only [this]
  rw [ite_eq_left small]

/-- Bald's sequences leave the thread pointer minus the gap in RAX. The
large form of its GNU flavor subtracts zero. -/
theorem sub_result {gap : Nat} {before after : List Nat} {f : Form} {c : Callee}
    (found : subForm gap before after = some (f,c)) (tp : Nat) (s : Regs) :
    run tp 4 s (f.install []) = some (set s 0 (tp % 2^64 + 2^64 - gap)) := by
  unfold subForm at found
  dsimp only at found
  split at found
  · contradiction
  rename_i ok
  have small : gap < 2^31 := by
    simp only [Bool.or_eq_true,decide_eq_true_eq,not_or,Nat.not_le] at ok
    omega
  let byte (i : Nat) := gap / 256^i % 256
  let v := operand (byte 0) (byte 1) (byte 2) (byte 3)
  have ds : v = gap := by simpa only [v,byte,Nat.pow_zero,Nat.div_one] using digits small
  have result (t : Regs) : set (set t 0 tp) 0 (tp % 2^64 + 2^64 - v) =
      set t 0 (tp % 2^64 + 2^64 - gap) := by rw [ds,set_same]
  split at found
  · cases found
    exact congrArg some (result s)
  split at found
  · rename_i zero
    have : gap = 0 := by simpa using zero
    subst this
    have h := ld_result found tp s
    have more : ∀ (n : Nat) (s t : Regs) (xs : List Nat), run tp n s xs = some t → run tp (n+1) s xs = some t := by
      intro n
      induction n with
      | zero => intro s t xs h; cases xs <;> simp_all [run]
      | succ n ih =>
        intro s t xs h
        cases xs with
        | nil => simpa [run] using h
        | cons x xs =>
          simp only [run,Option.bind_eq_some_iff] at h ⊢
          obtain ⟨u,step,rest⟩ := h
          exact ⟨u,step,ih _ _ _ rest⟩
    rw [more _ _ _ _ h]
    exact congrArg some (funext fun i => by unfold set; split <;> first | omega | rfl)
  have cleared := congrArg some ((result (set s 0 0)).trans (set_same ..))
  split at found
  · cases found; exact cleared
  split at found
  · cases found; exact cleared
  · contradiction

private theorem rip {m r : Nat} (small : m < 256) (h : ripReg m = some r) :
    r < 8 ∧ m = 8*r+5 := by
  have all : ∀ m : Fin 256, m.val &&& 0xc7 = 5 → m.val >>> 3 < 8 ∧ m.val = 8*(m.val >>> 3)+5 := by
    decide +kernel
  unfold ripReg at h
  split at h
  · rename_i mask
    simp only [Option.some.injEq] at h
    subst r
    exact all ⟨m,small⟩ (by simpa using mask)
  · cases h

/-- What the original instruction does with the word it reads. -/
def loadEffect (s : Regs) (rex op m value : Nat) : Regs :=
  let r := m / 8 + 8*(rex / 4 % 2)
  if op = 0x8b then set s r value else set s r (s r + value)

/-- MOV and ADD of a slot that holds the offset have the same effect as
the immediate form, for all sixteen registers including RSP and R12. -/
theorem ie_result {rex op m : Nat} {f : Form} (small : m < 256)
    (found : ieForm [rex,op,m] = some f) (tp : Nat) (s : Regs) (w x y z : Nat) :
    run tp 1 s (f.install [w,x,y,z]) = some (loadEffect s rex op m (operand w x y z)) := by
  simp only [ieForm,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at found
  obtain ⟨_,prefixed,r,reg,rest⟩ := found
  obtain ⟨bound,rfl⟩ := rip small reg
  have rexes : rex = 0x48 ∨ rex = 0x4c := by
    by_cases h : (rex == 0x48 || rex == 0x4c) = true
    · simpa using h
    · simp [h,failure] at prefixed
  by_cases mov : op = 0x8b
  · subst op
    simp only [beq_self_eq_true,ite_true,pure,Option.some.injEq] at rest
    subst f
    rcases rexes with rfl | rfl <;>
      rcases r with _|_|_|_|_|_|_|_|r <;> first | rfl | omega
  · by_cases add : op = 0x03
    · subst op
      by_cases sp : r = 4
      · subst r
        simp [pure] at rest
        subst f
        rcases rexes with rfl | rfl <;> rfl
      · simp [sp,pure] at rest
        subst f
        rcases rexes with rfl | rfl <;>
          rcases r with _|_|_|_|_|_|_|_|r <;> first | rfl | omega
    · simp [mov,add,failure] at rest

/-- A descriptor call returns the offset. The LEA becomes a load of that
offset and the marked call becomes a NOP. -/
theorem desc_result {rex m : Nat} {f : Form} (small : m < 256)
    (found : descForm [rex,0x8d,m] = some f) (tp : Nat) (s : Regs) (w x y z : Nat) :
    run tp 1 s (f.install [w,x,y,z]) = some (set s (m / 8 + 8*(rex / 4 % 2)) (operand w x y z)) := by
  simp only [descForm,Option.bind_eq_bind,Option.bind_eq_some_iff,guard] at found
  obtain ⟨_,prefixed,r,reg,rest⟩ := found
  obtain ⟨bound,rfl⟩ := rip small reg
  have rexes : rex = 0x48 ∨ rex = 0x4c := by
    by_cases h : (rex == 0x48 || rex == 0x4c) = true
    · simpa using h
    · simp [h,failure] at prefixed
  simp only [pure,Option.some.injEq] at rest
  subst f
  rcases rexes with rfl | rfl <;>
    rcases r with _|_|_|_|_|_|_|_|r <;> first | rfl | omega

theorem desc_call (tp : Nat) (s : Regs) : run tp 1 s [0x66,0x90] = some s := rfl

/-- Extension bits of REX2: R4 R3 select ModRM.reg, B4 B3 select rm. -/
def rex2Reg (p : Nat) := 8*(p / 4 % 2) + 16*(p / 64 % 2)
def rex2Rm (p : Nat) := 8*(p % 2) + 16*(p / 16 % 2)

theorem swap_register : ∀ p : Fin 256,
    rex2Rm (swapRex2 p) = rex2Reg p ∧ swapRex2 p / 8 % 2 = p / 8 % 2 ∧
      rex2Reg (swapRex2 p) = 0 := by
  decide +kernel

/-- Bits of the first EVEX payload byte. Only B4 is stored directly. -/
def evexReg (p : Nat) := 8*(1 - p / 128 % 2) + 16*(1 - p / 16 % 2)
def evexRm (p : Nat) := 8*(1 - p / 32 % 2) + 16*(p / 8 % 2)

theorem evex_register : ∀ p : Fin 256, p.val &&& 0x6f = 0x64 →
    evexRm (0xd4 ||| (p.val &&& 0x80) >>> 2 ||| ((p.val &&& 0x10) ^^^ 0x10) >>> 1) = evexReg p := by
  decide +kernel

/-- Both sequences end at the same next instruction. The footprint of
the original includes the whole paired call. -/
theorem gd_length {before after : List Nat} {f : Form} {c : Callee}
    (found : gdForm before after = some (f,c)) :
    f.code.length = f.back + c.delta + (if c = largeCallee then 13 else 4) := by
  unfold gdForm at found
  dsimp only at found
  repeat' split at found
  all_goals first | contradiction | (cases found; rfl)

theorem ld_length {before after : List Nat} {f : Form} {c : Callee}
    (found : ldForm before after = some (f,c)) :
    f.code.length = f.back + c.delta + (if c = largeCallee then 13 else 4) := by
  unfold ldForm at found
  repeat' split at found
  all_goals first | contradiction | (cases found; rfl)

theorem sub_length {gap : Nat} {before after : List Nat} {f : Form} {c : Callee}
    (found : subForm gap before after = some (f,c)) :
    f.code.length = f.back + c.delta + (if c = largeCallee then 13 else 4) := by
  unfold subForm at found
  dsimp only at found
  repeat' split at found
  all_goals first | contradiction | exact ld_length found | (cases found; simp [loadTP,largeCallee])

private theorem untouched (ws : List Relr.Store.Write) (m : Relr.Store.File) (p : Nat)
    (apart : ∀ w ∈ ws, p < w.offset ∨ w.offset+w.bytes.length ≤ p) :
    Relr.Store.queue m ws p = m p := by
  induction ws generalizing m with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ fun x hx => apart x (List.mem_cons_of_mem _ hx)).trans
      (Relr.Store.unchanged _ _ _ (apart w List.mem_cons_self))

/-- Every byte outside the planned replacements survives, including the
section directory and all other relocation rows. -/
theorem lowered {b out : ByteArray} {f g : Objects.FileInfo} {gap : Option Nat}
    (ok : lower b f gap = .ok (out,g)) :
    out.size = b.size ∧ ∀ p, (∀ w ∈ writes b f gap, p < w.offset ∨ w.offset+w.bytes.length ≤ p) →
      bytes out p = bytes b p := by
  unfold lower at ok
  split at ok
  · simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    rw [← ok.1]
    exact ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨_,_,ok⟩ := bind_read ok
  split at ok
  · rename_i c wrote
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    obtain ⟨_,_,ok⟩ := bind_read ok
    simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at ok
    rw [← ok.1]
    obtain ⟨size,eq⟩ := Relr.ByteStore.batchExact _ _ _ wrote
    refine ⟨size,fun p apart => ?_⟩
    rw [eq]
    exact untouched _ _ p apart
  · cases ok

end LinkReference.TlsLower
