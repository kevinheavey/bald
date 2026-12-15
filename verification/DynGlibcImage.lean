import DynGlibcCode

/-! Executable listing for Debian glibc 2.41-12+deb13u4 x86-64.
The byte comparison is performed inside Lean. The cold assertion
path for a relocation other than JUMP_SLOT leaves this function. -/
namespace Relr.Dynamic.Glibc
open Elf

def padding (n : Nat) : Insn :=
  let bytes := match n with
    | 1 => [0x90]
    | 4 => [15,31,64,0]
    | 5 => [15,31,68,0,0]
    | 8 => [15,31,132,0,0,0,0,0]
    | _ => [102,102,46,15,31,132,0,0,0,0,0]
  simple bytes id

def start := 0x110d0
def stop := 0x1136c

private def block110d0 : Nat → Option Insn
  | 0x110d0 => some (push 14)
  | 0x110d2 => some (clear 9)
  | 0x110d5 => some (push 13)
  | 0x110d7 => some (push 12)
  | 0x110d9 => some (push bp)
  | 0x110da => some (push bx)
  | 0x110db => some (move bx di true)
  | 0x110de => some (adjust false 0x10)
  | 0x110e2 => some (load ax (.base di 0x70) 8)
  | 0x110e6 => some (load dx (.base di 0) 8)
  | 0x110e9 => some (load 8 (.base ax 0x8) 8)
  | 0x110ed => some (testMem (.base di 0x356) 0x20)
  | 0x110f4 => some (branch true true (0x6))
  | 0x110f6 => some (add 8 dx)
  | 0x110f9 => some (move 9 dx true)
  | 0x110fc => some (load ax (.base bx 0x68) 8)
  | _ => none

private def block11100 : Nat → Option Insn
  | 0x11100 => some (move bp si false)
  | 0x11102 => some (lea cx (.indexed bp bp 1))
  | 0x11107 => some (load di (.base ax 0x8) 8)
  | 0x1110b => some (load ax (.base bx 0xf8) 8)
  | 0x11112 => some (load ax (.base ax 0x8) 8)
  | 0x11116 => some (add di 9)
  | 0x11119 => some (lea 12 (.indexed ax cx 3))
  | 0x1111d => some (add 12 9)
  | 0x11120 => some (load si (.base 12 0x8) 8)
  | 0x11125 => some (load 13 (.base 12 0) 8)
  | 0x11129 => some (move ax si true)
  | 0x1112c => some (add 13 dx)
  | 0x1112f => some (shift false ax 32)
  | 0x11133 => some (lea cx (.indexed ax ax 0))
  | 0x11137 => some (add ax cx)
  | 0x1113a => some (lea ax (.indexed 8 ax 3))
  | _ => none

private def block1113e : Nat → Option Insn
  | 0x1113e => some (store (.base sp 0) ax)
  | 0x11142 => some (compareReg si 0x7)
  | 0x11145 => some (branch false false (-0xfaa2))
  | 0x1114b => some (testMem (.base ax 0x5) 0x3)
  | 0x1114f => some (branch false false (0x1eb))
  | 0x11155 => some (load dx (.base bx 0x208) 8)
  | 0x1115c => some (clear 8)
  | 0x1115f => some (test dx true)
  | 0x11162 => some (branch true true (0x2b))
  | 0x11164 => some (add cx 9)
  | 0x11167 => some (addMem cx (.base dx 0x8))
  | 0x1116b => some (load dx (.base cx 0) 2)
  | 0x1116e => some (mask dx 0x7fff)
  | 0x11174 => some (lea cx (.indexed dx dx 1))
  | 0x11178 => some (load dx (.base bx 0x320) 8)
  | 0x1117f => some (lea 8 (.indexed dx cx 3))
  | _ => none

private def block11183 : Nat → Option Insn
  | 0x11183 => some (load 10 (.base 8 0x8) 4)
  | 0x11187 => some (test 10 false)
  | 0x1118a => some (branch false true (0x3))
  | 0x1118c => some (clear 8)
  | 0x1118f => some (multi cx)
  | 0x11197 => some (constant dx 0x1)
  | 0x1119c => some (test cx false)
  | 0x1119e => some (branch true true (0x11))
  | 0x111a0 => some (enter)
  | 0x111ac => some (constant dx 0x5)
  | 0x111b1 => some (move si sp true)
  | 0x111b4 => some (load cx (.base bx 0x3c8) 8)
  | 0x111bb => some (load ax (.base ax 0) 4)
  | 0x111bd => some (pushConst 0x0)
  | 0x111bf => some (push dx)
  | 0x111c0 => some (constant 9 0x1)
  | _ => none

private def block111c6 : Nat → Option Insn
  | 0x111c6 => some (move dx si true)
  | 0x111c9 => some (move si bx true)
  | 0x111cc => some (add di ax)
  | 0x111cf => some (lookup)
  | 0x111d4 => some (move 14 ax true)
  | 0x111d7 => some (multi ax)
  | 0x111df => some (pop 8)
  | 0x111e1 => some (pop 9)
  | 0x111e3 => some (test ax false)
  | 0x111e5 => some (branch false false (0x85))
  | 0x111eb => some (load ax (.base sp 0) 8)
  | 0x111ef => some (test ax true)
  | 0x111f2 => some (branch true false (0xc8))
  | 0x111f8 => some (cmpAbs)
  | 0x111fd => some (branch true false (0xe5))
  | 0x11203 => some (test 14 true)
  | _ => none

private def block11206 : Nat → Option Insn
  | 0x11206 => some (branch true false (0xdc))
  | 0x1120c => some (load dx (.base 14 0) 8)
  | 0x1120f => some (addMem dx (.base ax 0x8))
  | 0x11213 => some (store (.base sp 0x8) dx)
  | 0x11218 => some (load ax (.base ax 0x4) 1)
  | 0x1121c => some (mask ax 0xf)
  | 0x1121f => some (cmpAL 0xa)
  | 0x11221 => some (branch true false (0x131))
  | 0x11227 => some (load ax (.base bx 0x378) 8)
  | 0x1122e => some (test ax true)
  | 0x11231 => some (branch true false (0xa2))
  | 0x11237 => some (shift true bp 5)
  | 0x1123b => some (add bp ax)
  | 0x1123e => some (load ax (.base bp 0x1c) 4)
  | 0x11241 => some (test ax false)
  | 0x11243 => some (branch true false (0xa7))
  | _ => none

private def block11249 : Nat → Option Insn
  | 0x11249 => some (load ax (.base bp 0x0) 8)
  | 0x1124d => some (load dx (.rip 0x2489d) 4)
  | 0x11253 => some (test dx false)
  | 0x11255 => some (branch false true (0x4))
  | 0x11257 => some (store (.base 13 0x0) ax)
  | 0x1125b => some (adjust true 0x10)
  | 0x1125f => some (pop bx)
  | 0x11260 => some (pop bp)
  | 0x11261 => some (pop 12)
  | 0x11263 => some (pop 13)
  | 0x11265 => some (pop 14)
  | 0x11267 => some (ret)
  | 0x11268 => some (padding 8)
  | 0x11270 => some (clear ax)
  | 0x11272 => some (exchange)
  | 0x1127a => some (compareReg ax 0x2)
  | _ => none

private def block1127d : Nat → Option Insn
  | 0x1127d => some (branch false false (-0x98))
  | 0x11283 => some (clear 10)
  | 0x11286 => some (constant dx 0x1)
  | 0x1128b => some (constant si 0x81)
  | 0x11290 => some (selfPtr)
  | 0x11299 => some (lea di (.base ax 0x1c))
  | 0x1129d => some (constant ax 0xca)
  | 0x112a2 => some (syscall)
  | 0x112a4 => some (load ax (.base sp 0) 8)
  | 0x112a8 => some (test ax true)
  | 0x112ab => some (branch false false (-0xb9))
  | 0x112b1 => some (padding 11)
  | 0x112bc => some (padding 4)
  | 0x112c0 => some (storeConst (.base sp 0x8) 0x0 8)
  | 0x112c9 => some (load ax (.base bx 0x378) 8)
  | 0x112d0 => some (test ax true)
  | _ => none

private def block112d3 : Nat → Option Insn
  | 0x112d3 => some (branch false false (-0xa2))
  | 0x112d9 => some (load ax (.base sp 0x8) 8)
  | 0x112de => some (jump false (-0x96))
  | 0x112e3 => some (padding 5)
  | 0x112e8 => some (clear dx)
  | 0x112ea => some (jump false (-0xe0))
  | 0x112ef => some (padding 1)
  | 0x112f0 => some (adjust false 0x8)
  | 0x112f4 => some (move si bp true)
  | 0x112f7 => some (move di bx true)
  | 0x112fa => some (move 9 14 true)
  | 0x112fd => some (pushConst 0x1)
  | 0x112ff => some (load cx (.base sp 0x10) 8)
  | 0x11304 => some (move dx 12 true)
  | 0x11307 => some (lea 8 (.base sp 0x18))
  | 0x1130c => some (audit)
  | _ => none

private def block11311 : Nat → Option Insn
  | 0x11311 => some (load di (.rip 0x247d9) 4)
  | 0x11317 => some (load ax (.base sp 0x18) 8)
  | 0x1131c => some (pop cx)
  | 0x1131d => some (pop si)
  | 0x1131e => some (test di false)
  | 0x11320 => some (branch false false (-0xcb))
  | 0x11326 => some (store (.base bp 0x0) ax)
  | 0x1132a => some (storeConst (.base bp 0x1c) 0x1 4)
  | 0x11331 => some (load ax (.base sp 0x8) 8)
  | 0x11336 => some (jump false (-0xee))
  | 0x1133b => some (padding 5)
  | 0x11340 => some (cmpAbs)
  | 0x11345 => some (branch true true (0x21))
  | 0x11347 => some (addMem dx (.base ax 0x8))
  | 0x1134b => some (move 14 bx true)
  | 0x1134e => some (jump false (-0x140))
  | _ => none

private def block11353 : Nat → Option Insn
  | 0x11353 => some (padding 5)
  | 0x11358 => some (invoke)
  | 0x1135a => some (store (.base sp 0x8) ax)
  | 0x1135f => some (jump false (-0x13d))
  | 0x11364 => some (padding 4)
  | 0x11368 => some (clear dx)
  | 0x1136a => some (jump true (-0x25))
  | _ => none

def listing (p : Nat) : Option Insn :=
  if p ≤ 0x110fc then block110d0 p else
  if p ≤ 0x1113a then block11100 p else
  if p ≤ 0x1117f then block1113e p else
  if p ≤ 0x111c0 then block11183 p else
  if p ≤ 0x11203 then block111c6 p else
  if p ≤ 0x11243 then block11206 p else
  if p ≤ 0x1127a then block11249 p else
  if p ≤ 0x112d0 then block1127d p else
  if p ≤ 0x1130c then block112d3 p else
  if p ≤ 0x1134e then block11311 p else
  if p ≤ 0x1136a then block11353 p else
  none

def matchesImage (b : ByteArray) (pc : Nat) (i : Insn) :=
  pc+i.code.length ≤ b.size && Store.read (bytes b) pc i.code.length == i.code

def check (b : ByteArray) : Bool :=
  (List.range (stop-start)).all fun j =>
    (listing (start+j)).all (matchesImage b (start+j))

def Conforms (b : ByteArray) : Prop :=
  ∀ p, start ≤ p → p < stop → ∀ i, listing p = some i →
    p+i.code.length ≤ b.size ∧ Store.read (bytes b) p i.code.length = i.code

theorem checked {b : ByteArray} (ok : check b) : Conforms b := by
  intro p lo hi i li
  have h := List.all_eq_true.mp ok (p-start) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo,li] at h
  simpa [matchesImage] using h

def Insn.next (i : Insn) (h : Hooks) (s : State) :=
  i.act h {s with pc := s.pc+i.code.length}

def run (h : Hooks) : Nat → State → Option State
  | 0, s => if s.done then some s else none
  | n+1, s =>
    if s.done then some s else
    if start ≤ s.pc ∧ s.pc < stop then do
      let i ← listing s.pc
      run h n (i.next h s)
    else none

/-- Reflexive-transitive closure, carrying byte evidence at every PC.
External calls are transitions according to the supplied ABI summaries. -/
inductive Steps (b : ByteArray) (h : Hooks) : State → State → Prop
  | refl (s : State) : Steps b h s s
  | cons {s u : State} {i : Insn} (live : s.done = false) (opcode : listing s.pc = some i)
      (fit : s.pc+i.code.length ≤ b.size)
      (actual : Store.read (bytes b) s.pc i.code.length = i.code)
      (rest : Steps b h (i.next h s) u) : Steps b h s u

theorem executed {b : ByteArray} {h : Hooks} {n : Nat} {s t : State}
    (ok : check b) (done : run h n s = some t) :
    Steps b h s t ∧ t.done := by
  induction n generalizing s with
  | zero =>
    rw [run] at done
    split at done
    · cases done; exact ⟨.refl _,by assumption⟩
    · cases done
  | succ n ih =>
    rw [run] at done
    split at done
    · cases done; exact ⟨.refl _,by assumption⟩
    · rename_i live
      split at done
      · rename_i range
        cases hi : listing s.pc with
        | none => rw [hi] at done; cases done
        | some i =>
          rw [hi] at done
          have hs := ih (s := i.next h s) done
          have bytes := checked ok _ range.1 range.2 _ hi
          exact ⟨.cons (by simpa using live) hi bytes.1 bytes.2 hs.1,hs.2⟩
      · cases done

end Relr.Dynamic.Glibc
