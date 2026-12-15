import DynPltArchRust

/-! Effective-address decoding for PLT call stubs.
The input to each decoder consists of unsigned instruction fields or
complete words from the file. The signed operations model the ISA's
sign extension after masking off opcode and register fields. -/
namespace Relr.Dynamic.PltArch

def signed (m v : Int) := (v + m/2) % m - m/2

def rvDecode (pc : Int) (a b : Int) :=
  pc + signed 1048576 (a/4096)*4096 + signed 4096 (b/1048576)

def laDecode (pc a b : Int) :=
  pc/4096*4096 + signed 1048576 (a/32) * 4096 + signed 4096 (b/1024)

def page (pc a : Int) :=
  pc/4096*4096 + signed 2097152 ((a/32 % 524288)*4 + a/536870912 % 4)*4096

def a64Decode (pc a b : Int) := page pc a + b/1024 % 4096 * 8

def armDecode (pc top a b c : Int) :=
  (pc + 12 + top % 256 * 268435456 + a % 256 * 1048576 +
    b % 256 * 4096 + c % 4096) % 4294967296

def powerDecode (base a b : Int) :=
  base + signed 65536 a*65536 + signed 65536 b

def prefixDecode (pc a b : Int) :=
  pc + signed 17179869184 (a % 262144 * 65536 + b % 65536)

def branchDecode (pc a : Int) := pc + signed 67108864 a

def sparcDecode (pc a : Int) := pc + 4 + signed 524288 a * 4

def zDecode (pc a : Int) := pc + signed 4294967296 a * 2

def m68Decode (pc a : Int) := (pc + 8 + a) % 4294967296

def shDecode (pic : Bool) (got literal : Int) :=
  ((if pic then got else 0) + literal) % 4294967296

set_option maxHeartbeats 1200000

theorem riscv (pc slot : Int) (n : Bool)
    (lower : -2147485696 ≤ slot-pc) (upper : slot-pc < 2147481600) :
    let ws := Rust.rv n pc slot
    rvDecode pc ws[0]! ws[1]! = slot ∧ ws[0]! % 4096 = 0xe17 ∧
      ws[1]! % 1048576 = (if n then 0xe2e03 else 0xe3e03) ∧
      ws[2]! = 0xe0367 ∧ ws[3]! = 0x13 := by
  cases n <;> simp [Rust.rv,rvDecode,signed] <;> omega

theorem loong (pc slot : Int) (n : Bool)
    (lower : -524288 ≤ (slot+2048)/4096-pc/4096)
    (upper : (slot+2048)/4096-pc/4096 < 524288) :
    let ws := Rust.la n pc slot
    laDecode pc ws[0]! ws[1]! = slot ∧
      ws[0]! % 32 + ws[0]! / 33554432 * 33554432 = 0x1a00000f ∧
      ws[1]! % 1024 + ws[1]! / 4194304 * 4194304 = (if n then 0x288001ef else 0x28c001ef) ∧
      ws[2]! = 0x4c0001ed ∧ ws[3]! = 0x2a0000 := by
  cases n <;> simp [Rust.la,laDecode,signed] <;> omega

private theorem splitAdr (lo hi : Int) (h : 0 ≤ lo) (i : lo < 4) (j : 0 ≤ hi) (k : hi < 524288) :
    let x := 2415919120 + lo * 536870912 + hi * 32
    x / 32 % 524288 * 4 + x / 536870912 % 4 = hi * 4 + lo := by
  dsimp
  have quotient : (2415919120 + lo * 536870912 + hi * 32) / 32 = 75497472 + lo * 16777216 + hi := by omega
  have next : (75497472 + lo * 16777216 + hi) / 524288 = 144 + lo*32 := by omega
  have last : (2415919120 + lo * 536870912 + hi * 32) / 536870912 = 4 + lo := by omega
  rw [quotient,last]
  omega

theorem aarch64 (pc slot : Int) (aligned : slot % 8 = 0)
    (lower : -1048576 ≤ slot/4096-pc/4096) (upper : slot/4096-pc/4096 < 1048576) :
    let ws := Rust.a64 pc slot
    a64Decode pc ws[0]! ws[1]! = slot ∧ page pc ws[0]! + ws[2]!/1024 % 4096 = slot ∧
      ws[1]! % 1024 = 529 ∧ ws[2]! % 1024 = 528 ∧ ws[3]! = 0xd61f0220 := by
  simp [Rust.a64,a64Decode,page,signed]
  rw [splitAdr _ _ (by omega) (by omega) (by omega) (by omega)]
  omega

theorem armShort (pc slot : Int) (lo : 0 ≤ slot) (hi : slot < 4294967296)
    (reach : (slot-(pc+12)) % 4294967296 < 268435456) :
    let ws := Rust.arm false pc slot
    armDecode pc 0 ws[1]! ws[2]! ws[3]! = slot ∧
    ws[0]! = 0x46c04778 ∧ ws[1]! / 256 = 0xe28fc6 ∧
    ws[2]! / 256 = 0xe28cca ∧ ws[3]! / 4096 = 0xe5bcf := by
  simp [Rust.arm,armDecode]
  omega

theorem armLong (pc slot : Int) (lo : 0 ≤ slot) (hi : slot < 4294967296) :
    let ws := Rust.arm true pc slot
    armDecode pc ws[1]! ws[2]! ws[3]! ws[4]! = slot ∧
    ws[0]! = 0x46c04778 ∧ ws[1]! / 256 = 0xe28fc2 ∧ ws[2]! / 256 = 0xe28cc6 ∧
    ws[3]! / 256 = 0xe28cca ∧ ws[4]! / 4096 = 0xe5bcf := by
  simp [Rust.arm,armDecode]
  omega

theorem power32 (pc slot : Int) (lo : 0 ≤ slot) (hi : slot < 4294967296) :
    let ws := Rust.p32 pc slot
    powerDecode (pc+8) ws[0]! ws[1]! % 4294967296 = slot ∧
    ws[0]! / 65536 = 0x3d6c ∧ ws[1]! / 65536 = 0x396b := by
  simp [Rust.p32,Rust.ha,powerDecode,signed]
  omega

theorem power64 (base slot : Int) (v1 : Bool) (al : (slot-base) % 4 = 0)
    (lo : -2147516416 ≤ slot-base) (hi : slot-base < 2147450880) :
    let ws := Rust.toc v1 base slot
    powerDecode base ws[0]! ws[1]! = slot ∧
    ws[0]! / 65536 = (if v1 then 0x3d62 else 0x3d82) ∧
    ws[1]! / 65536 = (if v1 then 0x396b else 0xe98c) := by
  cases v1 <;> simp [Rust.toc,Rust.ha,powerDecode,signed] <;> omega

theorem powerTail (pc dest : Int) (al : (dest-pc)%4 = 0)
    (lo : -33554432 ≤ dest-pc) (hi : dest-pc < 33554432) :
    branchDecode pc (Rust.branch pc dest) = dest := by
  unfold branchDecode Rust.branch signed
  omega

theorem power10 (pc slot : Int) (lo : -8589934592 ≤ slot-pc) (hi : slot-pc < 8589934592) :
    let ws := Rust.power10 pc slot
    prefixDecode pc ws[0]! ws[1]! = slot ∧ ws[0]! / 262144 = 0x104 ∧ ws[1]! / 65536 = 0xe580 := by
  simp [Rust.power10,prefixDecode,signed]
  omega

theorem sparc (plt pc : Int) (lo : plt ≤ pc) (hi : pc < plt+1048576) (al : (pc-plt)%4 = 0) :
    let ws := Rust.sparc plt pc
    ws[0]! % 4194304 = pc-plt ∧ sparcDecode pc ws[1]! = plt+32 := by
  simp [Rust.sparc,sparcDecode,signed]
  omega

theorem sparcLarge (pc data : Int) (lo : -4096 ≤ data-(pc+4)) (hi : data-(pc+4) < 4096) :
    pc+4 + signed 8192 (Rust.large pc data) = data := by
  unfold Rust.large signed
  omega

theorem sh4 (pic : Bool) (got i : Int) (lo : 0 ≤ got) (nonneg : 0 ≤ i)
    (hi : got + (3+i)*4 < 4294967296) (fits : i*12 < 4294967296) :
    let ws := Rust.sh pic got i
    ws[0]! = 0xd004 ∧ shDecode pic got ws[1]! = got + (3+i)*4 ∧ ws[2]! = i*12 := by
  cases pic <;> simp [Rust.sh,shDecode] <;> omega

theorem s390 (pc slot : Int) (aligned : (slot-pc)%2 = 0)
    (lo : -4294967296 ≤ slot-pc) (hi : slot-pc < 4294967296) :
    let ws := Rust.s390 pc slot
    ws[0]! = 0xc0 ∧ ws[1]! = 0x10 ∧ zDecode pc ws[2]! = slot := by
  simp [Rust.s390,zDecode,signed]
  omega

theorem m68k (pc slot : Int) (lo : 0 ≤ slot) (hi : slot < 4294967296) :
    let ws := Rust.m68 pc slot
    ws.take 4 = [0x4e,0xfb,1,0x71] ∧ m68Decode pc ws[4]! = slot := by
  simp [Rust.m68,m68Decode]
  omega

/-- RV and LA entries transfer control at offset 8, recording the
address immediately after the jump. PLT0 subtracts its own address
and 44 before shifting the remainder to recover the byte index. -/
theorem lazyIndex (plt i : Int) (narrow : Bool) :
    let entry := plt + 32 + 16*i
    (entry + 12 - plt - 44) / (if narrow then 4 else 2) = i * (if narrow then 4 else 8) := by
  cases narrow <;> simp <;> omega

def x86Decode (got mode disp : Int) :=
  ((if mode == 0xa3 then got else 0) + disp) % 4294967296

/-- The displacement counts from the end of the near jump. For a split
IBT PLT, entry is the address of the lazy stub, not the bound stub. -/
theorem i386 (pic ibt separate : Bool) (got i plt entry : Int)
    (nonneg : 0 ≤ got) (index : 0 ≤ i) (fits : i*8 < 4294967296)
    (address : got+(3+i)*4 < 4294967296) (lo : 0 ≤ plt) (hi : plt < 4294967296) :
    let size : Int := if separate then 14 else if ibt then 24 else 16
    let xs := Rust.x86 pic got i plt entry (Rust.x86Size ibt separate)
    xs[0]! = 255 ∧ x86Decode got xs[1]! xs[2]! = got+(3+i)*4 ∧
    xs[3]! = 104 ∧ xs[4]! = i*8 ∧ xs[5]! = 233 ∧
    (entry + size + xs[6]!) % 4294967296 = plt := by
  cases pic <;> simp [Rust.x86,Rust.x86Size,x86Decode] <;> omega

theorem i386Retpoline (pic : Bool) (plt entry : Int) (lo : 0 ≤ plt) (hi : plt+32 < 4294967296) :
    let load : Int := if pic then 7 else 6
    let xs := Rust.retpoline pic plt entry
    (entry+load+5+xs[0]!) % 4294967296 = plt+32 ∧
    (entry+load+10+xs[1]!) % 4294967296 = plt + (if pic then 18 else 17) ∧
    (entry+load+20+xs[2]!) % 4294967296 = plt := by
  cases pic <;> simp [Rust.retpoline] <;> omega


/-- ARM rotates a modified immediate right by twice its four-bit rotation.
For the writer's non-wrapping byte placements this is a left shift. -/
def armValue (x : Int) :=
  let k := (16 - x / 256 % 16) % 16
  x % 256 * 2 ^ (2*k).toNat

def armSign (x v : Int) := if x/8388608 % 2 = 1 then v else -v

def armFarDecode (pc a b c : Int) :=
  (pc+12 + armSign a (armValue a) + armSign b (armValue b) + armSign c (c % 4096)) % 4294967296

def term (plus : Bool) (b k : Int) :=
  let v := b * 2 ^ (2*k).toNat
  if plus then v else -v

private theorem modified (first plus : Bool) (b k : Int) (h : 0 ≤ b ∧ b < 256)
    (s : 0 ≤ k ∧ k ≤ 12) :
    let x := Rust.armOp first plus b k
    armSign x (armValue x) = term plus b k := by
  have byte : Rust.armOp first plus b k % 256 = b := by
    cases first <;> cases plus <;> simp [Rust.armOp] <;> omega
  have rot : (16 - Rust.armOp first plus b k / 256 % 16) % 16 = k := by
    cases first <;> cases plus <;> simp [Rust.armOp] <;> omega
  dsimp [armValue]
  rw [byte,rot]
  cases plus <;> cases first <;> simp [armSign,Rust.armOp,term] <;> omega

private theorem lastImm (l : Int) (ok : Rust.armFits l) :
    armSign (Rust.armLast l) (Rust.armLast l % 4096) = l := by
  unfold Rust.armFits at ok
  unfold Rust.armLast armSign
  split <;> split <;> omega

/-- Every successful far search witness reaches the slot. The proof
does not require that the search finds a witness for every offset. -/
theorem armFallback (pc slot a b k j : Int) (addA addB : Bool)
    (ha : 0 ≤ a ∧ a < 256) (hb : 0 ≤ b ∧ b < 256)
    (hk : 0 ≤ k ∧ k ≤ 12) (hj : 0 ≤ j ∧ j ≤ 12)
    (lo : 0 ≤ slot) (hi : slot < 4294967296) :
    let l := signed 4294967296 (slot - (pc+12) - term addA a k - term addB b j)
    Rust.armFits l →
      armFarDecode pc (Rust.armOp true addA a k) (Rust.armOp false addB b j) (Rust.armLast l) = slot := by
  intro l fit
  unfold armFarDecode
  rw [modified true addA a k ha hk, modified false addB b j hb hj, lastImm l fit]
  dsimp [l,signed]
  omega

end Relr.Dynamic.PltArch
