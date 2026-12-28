import DynGlibc

/-! The ELF name hash in the pinned _dl_lookup_symbol_x binary.
The implementation unrolls two input bytes at a time and uses 32-bit
IMUL by 1089, SHL and ADD. Odd lengths take a separate LEA tail. -/
namespace Relr.Dynamic.Glibc.Lookup
open Store Elf
set_option maxRecDepth 4000
set_option maxHeartbeats 900000

def u32 := 2^32

def store32 (a : Address) (r : Reg) : Insn :=
  simple (addrCode a r false [0x89]) fun s => s.save (a.ptr s) 4 (s.reg r) a.stack

def plus32 (d r : Reg) : Insn :=
  simple (rex false r d ++ [1,192+modrm r d]) fun s =>
    let v := (s.reg d+s.reg r)%u32
    {s.put d v with zf := v == 0}

def shl32 (d k : Reg) : Insn :=
  simple (rex false 0 d ++ [0xc1,0xe0+d%8,k]) fun s =>
    let v := s.reg d * 2^k % u32
    {s.put d v with zf := v == 0}

def lea32 (d : Reg) (a : Address) : Insn :=
  simple (addrCode a d false [0x8d]) fun s => s.put d (a.ptr s % u32)

def imul32 (d k : Nat) : Insn :=
  simple (rex false d d ++ [0x69,192+modrm d d] ++ octets 4 k)
    fun s => s.put d ((s.reg d*k)%u32)

def incPtr (d k : Nat) : Insn :=
  simple (rex true 0 d ++ [0x83,0xc0+d%8,k]) fun s => alu s d (s.reg d+k)

def alloc (k : Nat) : Insn :=
  simple ([0x48,0x81,0xec] ++ octets 4 k) fun s => alu s sp (s.reg sp-k)

def prologue : Nat → Option Insn
  | 0xae90 => some (push 15)
  | 0xae92 => some (push 14)
  | 0xae94 => some (push 13)
  | 0xae96 => some (push 12)
  | 0xae98 => some (move 12 di)
  | 0xae9b => some (push bp)
  | 0xae9c => some (move bp dx)
  | 0xae9f => some (push bx)
  | 0xaea0 => some (move bx 8)
  | 0xaea3 => some (alloc 0xa8)
  | 0xaeaa => some (store (.base sp 0) si)
  | 0xaeae => some (store (.base sp 0x18) cx)
  | 0xaeb3 => some (store32 (.base sp 8) 9)
  | _ => none

def head : Nat → Option Insn
  | 0xaeb8 => some (load ax (.base 12 0) 1)
  | 0xaebd => some (test ax false)
  | 0xaebf => some (branch true false 0x2fb)
  | 0xaec5 => some (move cx 12)
  | 0xaec8 => some (constant 15 5381)
  | 0xaece => some (simple [0x66,0x90] id)
  | _ => none

def body : Nat → Option Insn
  | 0xaed0 => some (load dx (.base cx 1) 1)
  | 0xaed4 => some (test dx false)
  | 0xaed6 => some (branch true false 0x274)
  | 0xaedc => some (imul32 15 1089)
  | 0xaee3 => some (plus32 dx ax)
  | 0xaee5 => some (incPtr cx 2)
  | 0xaee9 => some (shl32 ax 5)
  | 0xaeec => some (plus32 ax dx)
  | 0xaeee => some (plus32 15 ax)
  | 0xaef1 => some (load ax (.base cx 0) 1)
  | 0xaef4 => some (test ax false)
  | 0xaef6 => some (branch false true (-0x28))
  | _ => none

def tail : Nat → Option Insn
  | 0xb150 => some (plus32 ax 15)
  | 0xb153 => some (move si 15 false)
  | 0xb156 => some (shl32 si 5)
  | 0xb159 => some (lea32 15 (.indexed ax si 0))
  | 0xb15d => some (jump false (-0x26a))
  | 0xb1c0 => some (constant 15 5381)
  | 0xb1c6 => some (jump false (-0x2d3))
  | _ => none

def andLoad (r : Reg) (a : Address) : Insn :=
  simple (addrCode a r false [0x23]) fun s =>
    let x := s.reg r &&& peek 4 s.mem (a.ptr s)
    {s.put r x with zf := x == 0}

def shr6 : Insn :=
  simple [0xc1,0xe8,6] fun s =>
    let v := s.reg ax%u32 / 64
    {s.put ax v with zf := v == 0}

def shrCL (r : Reg) (wide : Bool) : Insn :=
  simple (rex wide 0 r ++ [0xd3,0xe8+r%8]) fun s =>
    let n := s.reg cx % (if wide then 64 else 32)
    let x := (if wide then s.reg r else s.reg r%u32) >>> n
    {s.put r x with zf := if n == 0 then s.zf else x == 0}

def andReg (d r : Reg) : Insn :=
  simple (rex true r d ++ [0x21,192+modrm r d]) fun s =>
    let v := s.reg d &&& s.reg r
    {s.put d v with zf := v == 0}

def divReg (r : Reg) : Insn :=
  simple (rex false 0 r ++ [0xf7,0xf0+r%8]) fun s =>
    let a := s.reg dx%u32 * u32 + s.reg ax%u32
    let v := s.reg r%u32
    (s.put ax (a/v)).put dx (a%v)

def xorReg (d r : Reg) : Insn :=
  simple (rex false r d ++ [0x31,192+modrm r d]) fun s =>
    let v := s.reg d%u32 ^^^ s.reg r%u32
    {s.put d v with zf := v == 0}

def shr1 : Insn := simple [0xd1,0xe8] fun s =>
  let v := s.reg ax%u32 / 2
  {s.put ax v with zf := v == 0}

def filter : Nat → Option Insn
  | 0xa2cf => some (move ax 12 false)
  | 0xa2d2 => some (load cx (.base bx 0x334) 4)
  | 0xa2d8 => some shr6
  | 0xa2db => some (andLoad ax (.base bx 0x330))
  | 0xa2e1 => some (load ax (.indexed dx ax 3))
  | 0xa2e5 => some (move dx 12 false)
  | 0xa2e8 => some (shrCL dx false)
  | 0xa2ea => some (move cx dx false)
  | 0xa2ec => some (move dx ax)
  | 0xa2ef => some (shrCL dx true)
  | 0xa2f2 => some (move cx 12 false)
  | 0xa2f5 => some (shrCL ax true)
  | 0xa2f8 => some (andReg dx ax)
  | 0xa2fb => some (mask dx 1)
  | 0xa2fe => some (branch false false 0x23c)
  | _ => none

def probes : Nat → Option Insn
  | 0xa540 => some (move ax 12 false)
  | 0xa543 => some (clear dx)
  | 0xa545 => some (divReg di)
  | 0xa547 => some (load ax (.base bx 0x340))
  | 0xa54e => some (load ax (.indexed ax dx 2) 4)
  | 0xa551 => some (test ax false)
  | 0xa553 => some (branch true false (-0x255))
  | 0xa5a0 => some (incPtr 13 4)
  | 0xa5a4 => some (mask bp 1)
  | 0xa5a7 => some (branch false false 0x769)
  | 0xa5ad => some (load bp (.base 13 0) 4)
  | 0xa5b1 => some (move ax bp false)
  | 0xa5b3 => some (xorReg ax 12)
  | 0xa5b6 => some shr1
  | 0xa5b8 => some (branch false true (-0x1a))
  | _ => none

def listing (p : Nat) :=
  if p < 0xa540 then filter p else
  if p < 0xae90 then probes p else
  if p < 0xaeb8 then prologue p else
  if p < 0xaed0 then head p else
  if p < 0xb150 then body p else tail p

def check (b : ByteArray) : Bool :=
  (List.range (0xb1cb-0xa2cf)).all fun j =>
    (listing (0xa2cf+j)).all (matchesImage b (0xa2cf+j))

inductive Steps (b : ByteArray) (h : Hooks) : State → State → Prop
  | refl (s : State) : Steps b h s s
  | cons {s u : State} {i : Insn} (live : s.done = false) (opcode : listing s.pc = some i)
      (fit : s.pc+i.code.length ≤ b.size)
      (actual : Store.read (bytes b) s.pc i.code.length = i.code)
      (rest : Steps b h (i.next h s) u) : Steps b h s u

variable {b : ByteArray} {h : Hooks}

private theorem next (ok : check b) {s : State} {P : State → Prop} (p : Nat) (i : Insn)
    (hp : s.pc = p) (live : s.done = false) (range : 0xa2cf ≤ p ∧ p < 0xb1cb)
    (instr : listing p = some i) (rest : ∃ t, Steps b h (i.next h s) t ∧ P t) :
    ∃ t, Steps b h s t ∧ P t := by
  subst p
  have found := List.all_eq_true.mp ok (s.pc-0xa2cf) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le range.1,instr] at found
  simp only [Option.all_some,matchesImage,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at found
  obtain ⟨t,st,pr⟩ := rest
  exact ⟨t,.cons live instr found.1 found.2 st,pr⟩

private theorem cond (ok : check b) {s : State} {P : State → Prop} (p : Nat)
    (eq short : Bool) (d : Int) (z : Bool)
    (hp : s.pc = p) (live : s.done = false) (range : 0xa2cf ≤ p ∧ p < 0xb1cb)
    (instr : listing p = some (branch eq short d)) (hz : s.zf = z)
    (rest : ∃ t, Steps b h {s with pc :=
      let pc := p+(branch eq short d).code.length
      if z == eq then ((pc:Int)+d).toNat else pc} t ∧ P t) :
    ∃ t, Steps b h s t ∧ P t := by
  refine next ok p _ hp live range instr ?_
  simp only [Insn.next,branch,simple,hp,hz] at rest ⊢
  split <;> rename_i test <;> simpa only [test, Bool.false_eq_true, ↓reduceIte] using rest

macro "hashStep " ok:ident p:num i:term : tactic =>
  `(tactic| refine next $ok $p $i rfl rfl (by decide) rfl ?_)

theorem Steps.trans {s t u : State} (a : Steps b h s t) (d : Steps b h t u) :
    Steps b h s u := by
  induction a with
  | refl => exact d
  | cons live instr fit actual _ ih => exact .cons live instr fit actual (ih d)

/-- Nonwrapping NUL-terminated memory representation, with unsigned octets. -/
def cstr (m : File) (p : Nat) : List Nat → Prop
  | [] => p < modulus ∧ peek 1 m p = 0
  | x::xs => p < modulus ∧ peek 1 m p = x ∧ 0 < x ∧ x < 256 ∧ cstr m (p+1) xs

def step (v c : Nat) := (33*v+c)%u32

private theorem pair (ok : check b) {s : State} (pc : s.pc = 0xaed0)
    (live : s.done = false) (y : Nat)
    (ptr : s.reg cx+2 < modulus) (mem : peek 1 s.mem (s.reg cx+1) = y)
    (pos : 0 < y) (small : y < 256) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef6 ∧ u.done = false ∧ u.reg cx = s.reg cx+2 ∧
      u.reg 15 = step (step (s.reg 15) (s.reg ax)) y ∧
      u.reg ax = peek 1 s.mem (s.reg cx+2) ∧ u.mem = s.mem ∧ u.zf = (u.reg ax%u32 == 0) := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ptr mem ⊢
  subst p d
  have nextByte := Nat.mod_eq_of_lt (show r cx+1 < modulus from Nat.lt_of_succ_lt ptr)
  have nz : (peek 1 m ((r cx+1)%modulus) % 2^32 == 0) = false := by
    rw [nextByte,mem,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
    exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos)
  hashStep ok 0xaed0 (load dx (.base cx 1) 1)
  hashStep ok 0xaed4 (test dx false)
  refine cond ok 0xaed6 true false 0x274 false rfl rfl (by decide) rfl nz ?_
  hashStep ok 0xaedc (imul32 15 1089)
  hashStep ok 0xaee3 (plus32 dx ax)
  hashStep ok 0xaee5 (incPtr cx 2)
  hashStep ok 0xaee9 (shl32 ax 5)
  hashStep ok 0xaeec (plus32 ax dx)
  hashStep ok 0xaeee (plus32 15 ax)
  hashStep ok 0xaef1 (load ax (.base cx 0) 1)
  hashStep ok 0xaef4 (test ax false)
  refine ⟨_,.refl _,rfl,rfl,Nat.mod_eq_of_lt ptr,?_,?_,rfl,rfl⟩
  · change ((r 15*1089)%u32 + ((r ax*32)%u32 +
      (peek 1 m ((r cx+1)%modulus)+r ax)%u32)%u32)%u32 = _
    rw [nextByte,mem]
    simp only [step,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [← Nat.mod_add_mod (33*_) u32 y,Nat.mul_mod_mod,Nat.mod_add_mod]
    apply congrArg (· % u32)
    omega
  · change peek 1 m ((((r cx+2)%modulus)+0)%modulus) = _
    rw [Nat.mod_eq_of_lt ptr,Nat.add_zero,Nat.mod_eq_of_lt ptr]

private theorem finishTail (ok : check b) (s : State) (p : Nat) (disp : Int)
    (pc : s.pc = p) (live : s.done = false) (range : 0xa2cf ≤ p ∧ p < 0xb1cb)
    (code : listing p = some (jump false disp))
    (dest : ((↑(p+(jump false disp).code.length):Int)+disp).toNat = 0xaef8)
    (v : Nat) (result : s.reg 15 = v) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = s.mem ∧ u.reg 15 = v := by
  refine next ok p _ pc live range code ?_
  refine ⟨_,.refl _,?_,live,rfl,result⟩
  subst p
  exact dest

private theorem odd (ok : check b) {s : State} (pc : s.pc = 0xaed0)
    (live : s.done = false) (last : cstr s.mem (s.reg cx+1) []) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = s.mem ∧
      u.reg 15 = step (s.reg 15) (s.reg ax) := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only [cstr] at last
  simp only at pc live ⊢
  subst p d
  have zero : (peek 1 m ((r cx+1)%modulus) % 2^32 == 0) = true := by
    rw [Nat.mod_eq_of_lt last.1,last.2]
    rfl
  hashStep ok 0xaed0 (load dx (.base cx 1) 1)
  hashStep ok 0xaed4 (test dx false)
  refine cond ok 0xaed6 true false 0x274 true rfl rfl (by decide) rfl zero ?_
  hashStep ok 0xb150 (plus32 ax 15)
  hashStep ok 0xb153 (move si 15 false)
  hashStep ok 0xb156 (shl32 si 5)
  hashStep ok 0xb159 (lea32 15 (.indexed ax si 0))
  refine finishTail ok _ 0xb15d (-0x26a) rfl rfl (by decide) rfl (by decide) _ ?_
  change (((r ax+r 15)%u32 + (r 15%u32*32)%u32*1)%modulus)%u32 = _
  rw [Nat.mul_one,Nat.mod_mod_of_dvd _ (by decide : u32 ∣ modulus),
    Nat.add_mod_mod,Nat.mod_add_mod,← Nat.add_mod_mod _ _ u32,Nat.mod_mul_mod,Nat.add_mod_mod]
  unfold step
  apply congrArg (· % u32)
  omega

private theorem loop (ok : check b) (s : State) (pc : s.pc = 0xaed0)
    (live : s.done = false) (xs : List Nat) (inMem : cstr s.mem (s.reg cx+1) xs) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = s.mem ∧
      u.reg 15 = xs.foldl step (step (s.reg 15) (s.reg ax)) := by
  cases xs with
  | nil => exact odd ok pc live inMem
  | cons y ys =>
    obtain ⟨_,eq,pos,small,tl⟩ := inMem
    have ptr : s.reg cx+2 < modulus := by cases ys <;> exact tl.1
    obtain ⟨v,hv,pc',live',cx',acc',ax',mem',zf'⟩ := pair (h := h) ok pc live y ptr eq pos small
    suffices rest : ∃ u, Steps b h v u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = s.mem ∧
        u.reg 15 = ys.foldl step (step (step (s.reg 15) (s.reg ax)) y) by
      obtain ⟨u,hvu,more⟩ := rest
      exact ⟨u,hv.trans hvu,more⟩
    cases ys with
    | nil =>
      rw [ax',tl.2] at zf'
      refine cond ok 0xaef6 false true (-0x28) true pc' live' (by decide) rfl zf' ?_
      exact ⟨_,.refl _,rfl,live',mem',acc'⟩
    | cons z zs =>
      obtain ⟨_,ez,pz,sz,tail⟩ := tl
      have e : v.reg ax = z := ax'.trans ez
      rw [e,Nat.mod_eq_of_lt (Nat.lt_trans sz (by decide)),
        beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pz)] at zf'
      refine cond ok 0xaef6 false true (-0x28) false pc' live' (by decide) rfl zf' ?_
      have rem : cstr v.mem (v.reg cx+1) zs := by rw [mem',cx']; exact tail
      obtain ⟨u,hu,p,d,m,a⟩ := loop ok {v with pc := 0xaed0} rfl live' zs rem
      exact ⟨u,hu,p,d,m.trans mem',by simpa only [e,acc',List.foldl_cons] using a⟩
termination_by structural xs

/-- For every byte string including an empty name, the actual unrolled
loop computes the GNU hash used by the certified ELF hash-table decoder. -/
theorem hash_name (ok : check b) {s : State} (pc : s.pc = 0xaeb8)
    (live : s.done = false) (name : NameBytes) (inMem : cstr s.mem (s.reg 12) name) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = s.mem ∧
      u.reg 15 = HashIndex.gnuHash name := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live inMem ⊢
  subst p d
  hashStep ok 0xaeb8 (load ax (.base 12 0) 1)
  hashStep ok 0xaebd (test ax false)
  cases name with
  | nil =>
    have zero : (peek 1 m ((r 12+0)%modulus) % 2^32 == 0) = true := by
      rw [Nat.add_zero,Nat.mod_eq_of_lt inMem.1,inMem.2]; rfl
    refine cond ok 0xaebf true false 0x2fb true rfl rfl (by decide) rfl zero ?_
    hashStep ok 0xb1c0 (constant 15 5381)
    exact finishTail ok _ 0xb1c6 (-0x2d3) rfl rfl (by decide) rfl (by decide) _ rfl
  | cons x xs =>
    obtain ⟨ptr,e,pos,small,tl⟩ := inMem
    have head : peek 1 m ((r 12+0)%modulus) = x := by rw [Nat.add_zero,Nat.mod_eq_of_lt ptr,e]
    have nz : (peek 1 m ((r 12+0)%modulus) % 2^32 == 0) = false := by
      rw [head,Nat.mod_eq_of_lt (Nat.lt_trans small (by decide))]
      exact beq_eq_false_iff_ne.mpr (Nat.ne_of_gt pos)
    refine cond ok 0xaebf true false 0x2fb false rfl rfl (by decide) rfl nz ?_
    hashStep ok 0xaec5 (move cx 12)
    hashStep ok 0xaec8 (constant 15 5381)
    hashStep ok 0xaece (simple [0x66,0x90] id)
    have finish (s : State) (pc : s.pc = 0xaed0) (live : s.done = false)
        (input : s.reg cx = r 12) (init : s.reg 15 = 5381) (a : s.reg ax = x)
        (eq : s.mem = m) :
        ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧ u.mem = m ∧
          u.reg 15 = HashIndex.gnuHash (x::xs) := by
      obtain ⟨u,hu,p,d,mu,v⟩ := loop (h := h) ok s pc live xs (by rw [input,eq]; exact tl)
      exact ⟨u,hu,p,d,mu.trans eq,by rw [v,a,init]; rfl⟩
    exact finish _ rfl rfl rfl rfl head rfl

private theorem copiedName {m n : File} (name : NameBytes) (p : Nat)
    (repr : cstr m p name) (same : ∀ i, p ≤ i → i ≤ p+name.length → n i = m i) :
    cstr n p name := by
  have eq : peek 1 n p = peek 1 m p := by
    have point := same p (by omega) (by omega)
    simp [peek,Store.read,show List.range 1 = [0] from rfl,point]
  induction name generalizing p with
  | nil => simpa only [cstr,eq] using repr
  | cons x xs ih =>
    simp only [cstr] at repr ⊢
    rw [eq]
    refine ⟨repr.1,repr.2.1,repr.2.2.1,repr.2.2.2.1,?_⟩
    simp only [List.length_cons] at same
    apply ih (p+1) repr.2.2.2.2 (fun i lo hi => same i (by omega) (by omega))
    simp [peek,Store.read,show List.range 1 = [0] from rfl,same (p+1) (by omega) (by omega)]

private def scratch (m : File) (r : Reg → Nat) :=
  let p := r sp
  let m := wordWrite m (p-8) 8 (r 15)
  let m := wordWrite m (p-8-8) 8 (r 14)
  let m := wordWrite m (p-8-8-8) 8 (r 13)
  let m := wordWrite m (p-8-8-8-8) 8 (r 12)
  let m := wordWrite m (p-8-8-8-8-8) 8 (r bp)
  let m := wordWrite m (p-8-8-8-8-8-8) 8 (r bx)
  let q := (p-8-8-8-8-8-8 - 168) % modulus
  let m := wordWrite m ((q+0)%modulus) 8 (r si)
  let m := wordWrite m ((q+24)%modulus) 8 (r cx)
  wordWrite m ((q+8)%modulus) 4 (r 9)

private theorem frame (m : File) (r : Reg → Nat) (lo : 216 ≤ r sp) (hi : r sp < modulus)
    (i : Nat) (out : i < r sp-216 ∨ r sp ≤ i) : scratch m r i = m i := by
  dsimp only [scratch,wordWrite]
  have alloc : (r sp-8-8-8-8-8-8-168)%modulus = r sp-216 := by unfold modulus at *; omega
  rw [alloc,Nat.add_zero,Nat.mod_eq_of_lt (by omega : r sp-216 < modulus),
    Nat.mod_eq_of_lt (by omega : r sp-216+24 < modulus),
    Nat.mod_eq_of_lt (by omega : r sp-216+8 < modulus)]
  repeat rw [unchanged _ _ _ (by simp only [word_size]; omega)]

-- Keep the byte encoding folded when comparing the nested stack writes.
attribute [local irreducible] wordWrite in
private theorem saved (ok : check b) {s : State} (pc : s.pc = 0xae90)
    (live : s.done = false) :
    let p := s.reg sp
    let m := wordWrite s.mem (p-8) 8 (s.reg 15)
    let m := wordWrite m (p-8-8) 8 (s.reg 14)
    let m := wordWrite m (p-8-8-8) 8 (s.reg 13)
    let m := wordWrite m (p-8-8-8-8) 8 (s.reg 12)
    let m := wordWrite m (p-8-8-8-8-8) 8 (s.reg bp)
    let m := wordWrite m (p-8-8-8-8-8-8) 8 (s.reg bx)
    ∃ u, Steps b h s u ∧ u.pc = 0xaea3 ∧ u.done = false ∧ u.reg 12 = s.reg di ∧
      u.reg sp = p-8-8-8-8-8-8 ∧ u.reg si = s.reg si ∧ u.reg cx = s.reg cx ∧
      u.reg 9 = s.reg 9 ∧ u.mem = m := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  hashStep ok 0xae90 (push 15)
  hashStep ok 0xae92 (push 14)
  hashStep ok 0xae94 (push 13)
  hashStep ok 0xae96 (push 12)
  hashStep ok 0xae98 (move 12 di)
  hashStep ok 0xae9b (push bp)
  hashStep ok 0xae9c (move bp dx)
  hashStep ok 0xae9f (push bx)
  hashStep ok 0xaea0 (move bx 8)
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

attribute [local irreducible] wordWrite in
private theorem locals (ok : check b) {s : State} (pc : s.pc = 0xaeaa)
    (live : s.done = false) :
    let q := s.reg sp
    let m := wordWrite s.mem ((q+0)%modulus) 8 (s.reg si)
    let m := wordWrite m ((q+24)%modulus) 8 (s.reg cx)
    let m := wordWrite m ((q+8)%modulus) 4 (s.reg 9)
    ∃ u, Steps b h s u ∧ u.pc = 0xaeb8 ∧ u.done = false ∧ u.reg 12 = s.reg 12 ∧ u.mem = m := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  hashStep ok 0xaeaa (store (.base sp 0) si)
  hashStep ok 0xaeae (store (.base sp 0x18) cx)
  hashStep ok 0xaeb3 (store32 (.base sp 8) 9)
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl⟩

private theorem allocated (ok : check b) {s : State} (pc : s.pc = 0xaea3)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaeaa ∧ u.done = false ∧ u.reg 12 = s.reg 12 ∧
      u.reg sp = (s.reg sp - 168) % modulus ∧
      u.reg si = s.reg si ∧ u.reg cx = s.reg cx ∧ u.reg 9 = s.reg 9 ∧ u.mem = s.mem := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  hashStep ok 0xaea3 (alloc 0xa8)
  exact ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem prep (ok : check b) {s : State} (pc : s.pc = 0xae90)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaeb8 ∧ u.done = false ∧ u.reg 12 = s.reg di ∧
      u.mem = scratch s.mem s.reg := by
  obtain ⟨v,hv,p,d,name,sp',si',cx',r9',m⟩ := saved (h := h) ok pc live
  obtain ⟨w,hw,p,d,bx',sp'',si'',cx'',r9'',m'⟩ := allocated (h := h) ok p d
  obtain ⟨u,hu,p,d,n,mem⟩ := locals (h := h) ok p d
  refine ⟨u,hv.trans (hw.trans hu),p,d,n.trans (bx'.trans name),?_⟩
  rw [mem,sp'',si'',cx'',r9'',m',sp',si',cx',r9',m]
  rfl

/-- The actual direct call target receives the name in RDI. Every byte
outside its 216-byte frame is preserved while the hash is computed. -/
theorem entry (ok : check b) {s : State} (pc : s.pc = 0xae90) (live : s.done = false)
    (lo : 216 ≤ s.reg sp) (hi : s.reg sp < modulus) (name : NameBytes)
    (inMem : cstr s.mem (s.reg di) name)
    (apart : s.reg di + name.length < s.reg sp-216 ∨ s.reg sp ≤ s.reg di) :
    ∃ u, Steps b h s u ∧ u.pc = 0xaef8 ∧ u.done = false ∧
      u.reg 15 = HashIndex.gnuHash name ∧
      ∀ i, i < s.reg sp-216 ∨ s.reg sp ≤ i → u.mem i = s.mem i := by
  obtain ⟨v,hv,p,d,a,m⟩ := prep (h := h) ok pc live
  have repr : cstr v.mem (v.reg 12) name := by
    rw [a,m]
    exact copiedName _ _ inMem (fun i l r => frame _ _ lo hi i (by omega))
  obtain ⟨u,hu,p,d,eq,hash⟩ := hash_name (h := h) ok p d name repr
  exact ⟨u,hv.trans hu,p,d,hash,by rw [eq,m]; exact frame _ _ lo hi⟩


/-- Transfer control on the near CALL at the lookup boundary. As in the
caller, return PCs are offsets from the loader base. -/
def call (s : State) :=
  let p := s.reg sp-8
  let nextPC := s.pc + lookup.code.length
  let start := ((nextPC : Int)+(0xae90-0x111d4)).toNat
  {(s.put sp p).save p 8 nextPC true with pc := start}

/-- Match the caller's direct CALL bytes to the callee prologue, verify
the name at the ABI boundary and refine through the GNU hash loop. -/
theorem called (caller : Glibc.check b) (callee : check b) {s : State}
    (pc : s.pc = 0x111cf) (live : s.done = false) (lo : 224 ≤ s.reg sp) (hi : s.reg sp < modulus)
    (name : NameBytes) (inMem : cstr s.mem (arguments s).name name)
    (apart : s.reg di + name.length < s.reg sp-224 ∨ s.reg sp ≤ s.reg di) :
    Store.read (bytes b) s.pc 5 = [0xe8,0xbc,0x9c,0xff,0xff] ∧
      ∃ u, Steps b h (call s) u ∧ u.pc = 0xaef8 ∧ u.done = false ∧
        u.reg 15 = HashIndex.gnuHash name ∧
        ∀ i, i < s.reg sp-224 ∨ s.reg sp ≤ i → u.mem i = s.mem i := by
  have code := (Glibc.checked caller 0x111cf (by decide) (by decide) lookup rfl).2
  constructor
  · rw [pc]
    exact code
  have frame (i : Nat) (outside : i < s.reg sp-224 ∨ s.reg sp ≤ i) :
      (call s).mem i = s.mem i := by
    apply unchanged
    simp only [word_size]
    omega
  have ptr : (call s).reg sp = s.reg sp-8 := rfl
  have startPC : (call s).pc = 0xae90 := by
    change ((↑(s.pc+lookup.code.length):Int)+(0xae90-0x111d4)).toNat = _
    rw [pc]
    decide
  have head : (call s).reg di = s.reg di := rfl
  have repr : cstr (call s).mem ((call s).reg di) name := by
    rw [head]
    exact copiedName _ _ (show cstr s.mem (s.reg di) name from inMem)
      (fun i l r => frame i (by omega))
  obtain ⟨u,hu,p,d,v,keep⟩ := entry (h := h) callee startPC live (by omega)
    (by omega) name repr (by omega)
  exact ⟨u,hu,p,d,v,fun i out => (keep i (by omega)).trans (frame i out)⟩

def run (h : Hooks) : Nat → State → Option State
  | 0, _ => none
  | fuel+1, s =>
    if s.pc == 0xaef8 then some s else do
      let i ← listing s.pc
      run h fuel (i.next h s)


private theorem hit (x h k : Nat) :
    ((((x >>> (((h >>> k)%u32)%64)) &&& (x >>> (h%64))) &&& 1)%modulus == 0) =
      !(x.testBit (h%64) && x.testBit ((h >>> k)%64)) := by
  have index : (h >>> k)%u32%64 = (h >>> k)%64 := Nat.mod_mod_of_dvd _ (by decide)
  rw [index,Nat.and_one_is_mod,Nat.mod_eq_of_lt (by unfold modulus; omega)]
  let v := x >>> ((h >>> k)%64) &&& x >>> (h%64)
  have zero : (v%2 == 0) = !v.testBit 0 := by
    rw [Nat.testBit_zero]
    rcases (show v%2 = 0 ∨ v%2 = 1 by omega) with hv|hv <;> rw [hv] <;> decide
  rw [zero]
  simp [v,Bool.and_comm]

def bloomWord (s : State) :=
  let mask := peek 4 s.mem ((s.reg bx+0x330)%modulus)
  let index := s.reg 12%u32/64 &&& mask
  peek 8 s.mem ((s.reg dx+index*8)%modulus)

def bloomTest (s : State) :=
  let shift := peek 4 s.mem ((s.reg bx+0x334)%modulus)%32
  let x := bloomWord s
  let v := s.reg 12%u32
  x.testBit (v%64) && x.testBit ((v >>> shift)%64)

attribute [local irreducible] peek in
private theorem bits (ok : check b) {s : State} (pc : s.pc = 0xa2cf)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.pc = 0xa2fe ∧ u.done = false ∧ u.reg 12 = s.reg 12 ∧
      u.reg di = s.reg di ∧ u.reg bx = s.reg bx ∧ u.mem = s.mem ∧ u.zf = !bloomTest s := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  hashStep ok 0xa2cf (move ax 12 false)
  hashStep ok 0xa2d2 (load cx (.base bx 0x334) 4)
  hashStep ok 0xa2d8 shr6
  hashStep ok 0xa2db (andLoad ax (.base bx 0x330))
  hashStep ok 0xa2e1 (load ax (.indexed dx ax 3))
  hashStep ok 0xa2e5 (move dx 12 false)
  hashStep ok 0xa2e8 (shrCL dx false)
  hashStep ok 0xa2ea (move cx dx false)
  hashStep ok 0xa2ec (move dx ax)
  hashStep ok 0xa2ef (shrCL dx true)
  hashStep ok 0xa2f2 (move cx 12 false)
  hashStep ok 0xa2f5 (shrCL ax true)
  hashStep ok 0xa2f8 (andReg dx ax)
  hashStep ok 0xa2fb (mask dx 1)
  refine ⟨_,.refl _,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  let v := r 12%u32
  let shift := peek 4 m ((r bx+0x334)%modulus)%32
  let mask := peek 4 m ((r bx+0x330)%modulus)
  let x := peek 8 m ((r dx+(v%u32/64 &&& mask)*8)%modulus)
  change ((((x >>> ((((v%u32) >>> shift)%u32)%64)) &&& (x >>> (v%64))) &&& 1)%modulus == 0) = _
  dsimp only [x,v]
  rw [Nat.mod_mod,hit]
  rfl

/-- GNU bloom rejection and the exact two bit indices used in do_lookup_x.
The layout hypotheses relate private link_map fields to the ELF table. -/
theorem bloom (ok : check b) {s : State} (pc : s.pc = 0xa2cf)
    (live : s.done = false) {t : HashIndex.Table} {words : Array Nat} {shift k : Nat}
    (gnu : t.format = .gnu words shift) (size : words.size = 2^k) (small : shift < 32)
    (field : peek 4 s.mem ((s.reg bx+0x334)%modulus) = shift)
    (mask : peek 4 s.mem ((s.reg bx+0x330)%modulus) = words.size-1)
    (data : ∀ i, i < words.size →
      peek 8 s.mem ((s.reg dx+i*8)%modulus) = words.getD i 0)
    (name : NameBytes) (hash : s.reg 12%u32 = HashIndex.gnuHash name) :
    ∃ u, Steps b h s u ∧ u.done = false ∧ u.reg 12 = s.reg 12 ∧ u.reg di = s.reg di ∧
      u.reg bx = s.reg bx ∧ u.mem = s.mem ∧
      u.pc = if t.bloomOK name then 0xa540 else 0xa304 := by
  have word : bloomWord s = words.getD (HashIndex.gnuHash name/64%words.size) 0 := by
    simp only [bloomWord,mask,hash,size,Nat.and_two_pow_sub_one_eq_mod]
    apply data
    rw [size]
    exact Nat.mod_lt _ (Nat.pow_pos (by decide))
  have test : bloomTest s = t.bloomOK name := by
    simp only [bloomTest,field,Nat.mod_eq_of_lt small,word,hash,HashIndex.Table.bloomOK,gnu]
  obtain ⟨v,hv,p,d,v12,vdi,vbx,m,z⟩ := bits (h := h) ok pc live
  rw [test] at z
  suffices ∃ u, Steps b h v u ∧ u.done = false ∧ u.reg 12 = s.reg 12 ∧ u.reg di = s.reg di ∧
      u.reg bx = s.reg bx ∧ u.mem = s.mem ∧
      u.pc = if t.bloomOK name then 0xa540 else 0xa304 by
    obtain ⟨u,hu,a⟩ := this
    exact ⟨_,hv.trans hu,a⟩
  cases e : t.bloomOK name <;> rw [e] at z
  · refine cond ok 0xa2fe false false 0x23c true p d (by decide) rfl z ?_
    exact ⟨_,.refl _,d,v12,vdi,vbx,m,rfl⟩
  · refine cond ok 0xa2fe false false 0x23c false p d (by decide) rfl z ?_
    exact ⟨_,.refl _,d,v12,vdi,vbx,m,rfl⟩

attribute [local irreducible] peek in
/-- DIV has a zero high half and a nonzero divisor, so the quotient fits.
A zero bucket head jumps back to the next DSO. -/
theorem bucket (ok : check b) {s : State} (pc : s.pc = 0xa540)
    (live : s.done = false) (positive : 0 < s.reg di%u32) :
    let index := s.reg 12%u32 % (s.reg di%u32)
    let base := peek 8 s.mem ((s.reg bx+0x340)%modulus)
    let row := peek 4 s.mem ((base+index*4)%modulus)
    ∃ u, Steps b h s u ∧ u.done = false ∧ u.mem = s.mem ∧ u.reg ax = row ∧
      u.pc = if row%u32 == 0 then 0xa304 else 0xa559 := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live positive ⊢
  subst p d
  let idx := r 12%u32 % (r di%u32)
  let base := peek 8 m ((r bx+0x340)%modulus)
  let row := peek 4 m ((base+idx*4)%modulus)
  have index : (0%u32*u32+r 12%u32%u32)%(r di%u32) = idx := by simp [idx]
  have addr : peek 4 m ((base+((0%u32*u32+r 12%u32%u32)%(r di%u32))*4)%modulus) = row := by
    rw [index]
  have _fit : r 12%u32 / (r di%u32) < u32 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (by decide))
  hashStep ok 0xa540 (move ax 12 false)
  hashStep ok 0xa543 (clear dx)
  hashStep ok 0xa545 (divReg di)
  hashStep ok 0xa547 (load ax (.base bx 0x340))
  hashStep ok 0xa54e (load ax (.indexed ax dx 2) 4)
  hashStep ok 0xa551 (test ax false)
  cases hz : row%u32 == 0
  · refine cond ok 0xa553 true false (-0x255) false rfl rfl (by decide) rfl ?_ ?_
    · exact (congrArg (fun n => n%u32 == 0) addr).trans hz
    exact ⟨_,.refl _,rfl,rfl,addr,rfl⟩
  · refine cond ok 0xa553 true false (-0x255) true rfl rfl (by decide) rfl ?_ ?_
    · exact (congrArg (fun n => n%u32 == 0) addr).trans hz
    exact ⟨_,.refl _,rfl,rfl,addr,rfl⟩

private theorem xor_zero (x y : Nat) : (x ^^^ y == 0) = (x == y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro eq
    simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using
      congrArg (fun n => n ^^^ y) eq
  · rintro rfl
    exact Nat.xor_self _

/-- The chain comparison ignores exactly the end-of-chain bit. -/
theorem fingerprint (ok : check b) {s : State} (pc : s.pc = 0xa5ad)
    (live : s.done = false) :
    let v := peek 4 s.mem ((s.reg 13+0)%modulus)
    ∃ u, Steps b h s u ∧ u.done = false ∧ u.mem = s.mem ∧ u.reg bp = v ∧
      u.pc = if v%u32/2 == s.reg 12%u32/2 then 0xa5ba else 0xa5a0 := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  let v := peek 4 m ((r 13+0)%modulus)
  have reduced : (((v%u32%u32 ^^^ r 12%u32)%u32)/2 == 0) = (v%u32/2 == r 12%u32/2) := by
    have small : (v%u32 ^^^ r 12%u32) < u32 := Nat.xor_lt_two_pow
      (Nat.mod_lt _ (by decide : u32 > 0)) (Nat.mod_lt _ (by decide : u32 > 0))
    rw [Nat.mod_mod,Nat.mod_eq_of_lt small,Nat.xor_div_two,xor_zero]
  hashStep ok 0xa5ad (load bp (.base 13 0) 4)
  hashStep ok 0xa5b1 (move ax bp false)
  hashStep ok 0xa5b3 (xorReg ax 12)
  hashStep ok 0xa5b6 shr1
  cases hz : v%u32/2 == r 12%u32/2
  · refine cond ok 0xa5b8 false true (-0x1a) false rfl rfl (by decide) rfl (reduced.trans hz) ?_
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0xa5b8 false true (-0x1a) true rfl rfl (by decide) rfl (reduced.trans hz) ?_
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl⟩

theorem terminator (ok : check b) {s : State} (pc : s.pc = 0xa5a0)
    (live : s.done = false) :
    ∃ u, Steps b h s u ∧ u.done = false ∧ u.mem = s.mem ∧
      u.reg 13 = (s.reg 13+4)%modulus ∧
      u.pc = if s.reg bp%2 == 0 then 0xa5ad else 0xad16 := by
  obtain ⟨r,m,p,z,tp,mt,f,d,es⟩ := s
  simp only at pc live ⊢
  subst p d
  have eq : ((r bp &&& 1)%modulus == 0) = (r bp%2 == 0) := by
    rw [Nat.and_one_is_mod,Nat.mod_eq_of_lt (by unfold modulus; omega)]
  hashStep ok 0xa5a0 (incPtr 13 4)
  hashStep ok 0xa5a4 (mask bp 1)
  cases hz : r bp%2 == 0
  · refine cond ok 0xa5a7 false false 0x769 false rfl rfl (by decide) rfl (eq.trans hz) ?_
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl⟩
  · refine cond ok 0xa5a7 false false 0x769 true rfl rfl (by decide) rfl (eq.trans hz) ?_
    exact ⟨_,.refl _,rfl,rfl,rfl,rfl⟩

end Relr.Dynamic.Glibc.Lookup
