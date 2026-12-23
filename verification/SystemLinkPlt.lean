import SystemLinkRules

/-! The code of PLT entries. An entry jumps to the address in its slot. Until
the loader has bound a function, the slot leads through `.plt` to the
loader, which finds the entry's number from the registers. -/
namespace SystemLink.Plt

/-- Where the parts of the table are. -/
structure Place where
  /-- The start of `.plt`, which starts with the code that calls the loader. -/
  start : Nat
  /-- The start of `.plt.sec`, which has the entries. -/
  entries : Nat
  /-- The start of `.got.plt`, whose first words belong to the loader. -/
  slots : Nat
  /-- The address that PowerPC code keeps in its TOC register. -/
  toc : Nat
  /-- Functions bound by the loader. -/
  count : Nat
  /-- The code can be loaded anywhere. -/
  moves : Bool := false

end Plt

namespace Machine

/-- Bytes in an entry of `.plt.sec`. -/
def stubSize : Machine → Nat
  | .x86 | .riscv | .loongarch | .x32 => 16
  | .i386 | .sparc => 32
  | .s390 | .m68k => 16
  | .sh => 20
  | .ppc32 => 36
  | .aarch64 | .arm => 24
  | .power => 48

/-- Calls enter here. On PowerPC an entry starts with code for a call through
a pointer, which finds its own address in r12. The code for direct calls
follows. It saves the caller's TOC pointer. -/
def stubCall : Machine → Nat
  | .power => 16
  | _ => 0

/-- Bytes in `.plt`, for a number of functions. -/
def lazySize (m : Machine) (n : Nat) : Nat :=
  match m with
  | .x86 | .x32 => 16*(n+1)
  | .i386 => 32+16*n
  | .s390 => 32+24*n
  | .m68k => 20+12*n
  | .ppc32 => 64
  | .sh | .sparc => 0
  | .aarch64 | .riscv | .loongarch | .arm => 32
  | .power => 64+4*n

end Machine

namespace Plt
variable (p : Place)

/-- What a slot holds before its function is bound. -/
def unbound (m : Machine) (i : Nat) : Nat :=
  match m with
  | .x86 | .x32 => p.start+16*(i+1)
  | .i386 => p.start+32+16*i
  | .s390 => p.start+32+24*i
  | .m68k => p.start+20+12*i
  | .ppc32 => p.start
  | .sh | .sparc => 0
  | .aarch64 | .riscv | .loongarch | .arm => p.start
  | .power => p.start+64+4*i

private def words (ws : List Nat) : ByteArray := join (ws.map (le 4))

/-- Fill in an immediate with the rule of a relocation. -/
private def fill (m : Machine) (code : Nat) (word : Nat) (v : Int) : Nat :=
  ((m.rule code).map fun r => r.insert word v).getD word

/-- Displacement from the end of a four-byte operand. -/
private def next (target field : Nat) : ByteArray :=
  le 4 (((target : Int) - (field+4)) % 2^32).toNat

/-- The first entry passes the module and the relocation index to the loader. -/
private def x86Lazy : ByteArray := Id.run do
  let start := p.start
  let mut out := join [⟨#[0xff,0x35]⟩,next (p.slots+8) (start+2),⟨#[0xff,0x25]⟩,next (p.slots+16) (start+8),
    ⟨#[0x0f,0x1f,0x40,0x00]⟩]
  for i in [:p.count] do
    out := out ++ join [⟨#[0xf3,0x0f,0x1e,0xfa,0x68]⟩,le 4 i,⟨#[0xe9]⟩,next start (start+16*(i+1)+10),⟨#[0x66,0x90]⟩]
  return out

/-- endbr64, then a jump through the slot. -/
private def x86Stub (stub slot : Nat) : ByteArray :=
  join [⟨#[0xf3,0x0f,0x1e,0xfa,0xff,0x25]⟩,next slot (stub+6),⟨#[0x66,0x0f,0x1f,0x44,0x00,0x00]⟩]

/-- Push the word at an address relative to eax, which holds `here`. -/
private def i386Push (target here : Nat) : ByteArray := join [⟨#[0xff,0xb0]⟩,le 4 (((target : Int)-here) % 2^32).toNat]

/-- Jump to the address in a slot. Code that can move finds itself with a call
and jumps with a return, because no register is free: a caller need not have
the address of the GOT in ebx, and any other can hold an argument. -/
private def i386Stub (stub slot : Nat) : ByteArray :=
  if !p.moves then join [⟨#[0xf3,0x0f,0x1e,0xfb,0xff,0x25]⟩,le 4 slot,⟨Array.replicate 22 0x90⟩] else
  -- push eax twice, call the next instruction, pop eax, push the slot, pop into the first word, pop eax
  join [⟨#[0xf3,0x0f,0x1e,0xfb,0x50,0x50,0xe8,0,0,0,0,0x58]⟩,i386Push slot (stub+11),
    ⟨#[0x8f,0x44,0x24,0x04,0x58,0xc3]⟩,⟨Array.replicate 8 0x90⟩]

/-- The first entry passes the module, and each of the others the position of
its relocation in bytes. -/
private def i386Lazy : ByteArray := Id.run do
  let first := if !p.moves then
      join [⟨#[0xff,0x35]⟩,le 4 (p.slots+4),⟨#[0xff,0x25]⟩,le 4 (p.slots+8),⟨Array.replicate 20 0x90⟩]
    else
      let here := p.start+8
      join [⟨#[0x50,0x50,0x50,0xe8,0,0,0,0,0x58]⟩,i386Push (p.slots+4) here,⟨#[0x8f,0x44,0x24,0x08]⟩,
        i386Push (p.slots+8) here,⟨#[0x8f,0x44,0x24,0x04,0x58,0xc3,0x90]⟩]
  let mut out := first
  for i in [:p.count] do
    out := out ++ join [⟨#[0xf3,0x0f,0x1e,0xfb,0x68]⟩,le 4 (8*i),⟨#[0xe9]⟩,next p.start (p.start+32+16*i+10),⟨#[0x66,0x90]⟩]
  return out

/-- A distance in the code, as a word. -/
private def distance (target from_ : Nat) : Nat := (((target : Int)-from_) % 2^32).toNat

/-- ldr ip, [pc, #4]; add ip, ip, pc; ldr pc, [ip]; the distance. The loader's
part takes the address of the slot from ip. Thumb code enters behind it and
switches with bx pc; nop. A branch back follows. -/
private def arm32Stub (stub slot : Nat) : ByteArray :=
  words [0xe59fc004,0xe08cc00f,0xe59cf000,distance slot (stub+12),0x46c04778,0xeafffff9]

/-- push {lr}; ldr lr, [pc, #4]; add lr, pc, lr; ldr pc, [lr, #8]!; the distance -/
private def arm32Lazy : ByteArray :=
  words [0xe52de004,0xe59fe004,0xe08fe00e,0xe5bef008,distance p.slots (p.start+16),0,0,0]

/-! The code of the big-endian machines. -/

private def big (n v : Nat) : ByteArray := ({big := true} : Relr.Elf.Format).encode n v
private def bigWords (ws : List Nat) : ByteArray := join (ws.map (big 4))

/-- larl %r1, slot; lg %r1, 0(%r1); br %r1 -/
private def s390Stub (stub slot : Nat) : ByteArray :=
  join [⟨#[0xc0,0x10]⟩,big 4 (distance slot stub/2),⟨#[0xe3,0x10,0x10,0x00,0x00,0x04,0x07,0xf1,0x07,0x07]⟩]

/-- The loader finds the module and the position of the relocation in the frame
of the caller. Each entry stores the position behind its code. -/
private def s390Lazy : ByteArray := Id.run do
  -- stg %r1, 56(%r15); larl %r1, .got.plt; mvc 48(8,%r15), 8(%r1); lg %r1, 16(%r1); br %r1
  let mut out := join [⟨#[0xe3,0x10,0xf0,0x38,0x00,0x24,0xc0,0x10]⟩,big 4 (distance p.slots (p.start+6)/2),
    ⟨#[0xd2,0x07,0xf0,0x30,0x10,0x08,0xe3,0x10,0x10,0x10,0x00,0x04,0x07,0xf1,0x07,0x07,0x07,0x07,0x07,0x07]⟩]
  for i in [:p.count] do
    let at_ := p.start+32+24*i
    -- basr %r1, 0; lgf %r1, 12(%r1); jg .plt
    out := out ++ join [⟨#[0x0d,0x10,0xe3,0x10,0x10,0x0c,0x00,0x14,0xc0,0xf4]⟩,
      big 4 (((p.start : Int)-(at_+8))/2 % 2^32).toNat,big 4 (24*i),⟨Array.replicate 6 0x07⟩]
  return out

/-- jmp ([slot, %pc]), which counts from the second halfword -/
private def m68kStub (stub slot : Nat) : ByteArray :=
  join [⟨#[0x4e,0xfb,0x01,0x71]⟩,big 4 (distance slot (stub+2)),⟨#[0x4e,0x71,0x4e,0x71,0x4e,0x71,0x4e,0x71]⟩]

private def m68kLazy : ByteArray := Id.run do
  -- move.l %d0, -(%sp); move.l (.got.plt+4, %pc), -(%sp); jmp ([.got.plt+8, %pc])
  let mut out := join [⟨#[0x2f,0x00,0x2f,0x3b,0x01,0x70]⟩,big 4 (distance (p.slots+4) (p.start+4)),⟨#[0x4e,0xfb,0x01,0x71]⟩,
    big 4 (distance (p.slots+8) (p.start+12)),⟨#[0x4e,0x71]⟩]
  for i in [:p.count] do
    -- move.l #position, %d0; bra.l .plt
    out := out ++ join [⟨#[0x20,0x3c]⟩,big 4 (12*i),⟨#[0x60,0xff]⟩,big 4 (distance p.start (p.start+20+12*i+8))]
  return out

/-- mova the distance, r0; mov.l the distance, r1; add r0, r1; mov.l @r1, r1;
jmp @r1; nop. No caller keeps anything in these registers. -/
private def shStub (stub slot : Nat) : ByteArray :=
  join [⟨#[0x03,0xc7,0x03,0xd1,0x0c,0x31,0x12,0x61,0x2b,0x41,0x09,0x00,0x09,0x00,0x09,0x00]⟩,le 4 (distance slot (stub+16))]

/-- mflr r0; bcl 20, 31, .+4; mflr r12; mtlr r0: r12 has the address of the third. -/
private def here : List Nat := [0x7c0802a6,0x429f0005,0x7d8802a6,0x7c0803a6]

private def high (d : Nat) : Nat := (d+0x8000)/2^16%2^16

/-- addis r11, r12, 0; addi r11, r11, 0; lwz r12, 0(r11); mtctr r12; bctr. The
loader's part takes the address of the slot from r11. -/
private def ppc32Stub (stub slot : Nat) : ByteArray :=
  let d := distance slot (stub+8)
  bigWords (here ++ [0x3d6c0000+high d,0x396b0000+d%2^16,0x818b0000,0x7d8903a6,0x4e800420])

/-- The first slot goes to r12, and the position of the relocation to r11. -/
private def ppc32Lazy : ByteArray :=
  let d := distance (p.slots+12) (p.start+8)
  bigWords (here ++ [0x3d8c0000+high d,0x398c0000+d%2^16,0x7d6c5850,0x1d6b0003,0x800cfff8,0x7c0903a6,0x818cfffc,0x4e800420,
    0x60000000,0x60000000,0x60000000,0x60000000])

/-- mov %o7, %g5; call .+8; sethi the distance, %g1; or; ldx [%o7+%g1], %g1;
jmp %o7+%g1; mov %g5, %o7. The slot of a function in this file has its address. -/
private def sparcStub (stub slot : Nat) (apart : Bool) : ByteArray :=
  let d := distance slot (stub+4)
  bigWords [0x8a10000f,0x40000002,0x03000000+d/1024,0x82106000+d%1024,0xc25bc001,if apart then 0x81c3c001 else 0x81c04000,0x9e100005,0x01000000]

/-- adrp, ldr and add leave the address of the slot in x16. -/
private def arm (at_ slot : Nat) : List Nat :=
  [fill .aarch64 275 0x90000010 (page slot - page at_),fill .aarch64 286 0xf9400211 slot,fill .aarch64 277 0x91000210 slot]

/-- bti c and a jump through the slot. -/
private def armStub (stub slot : Nat) : ByteArray :=
  words ([0xd503245f] ++ arm (stub+4) slot ++ [0xd61f0220,0xd503201f])

private def armLazy : ByteArray :=
  words ([0xd503245f,0xa9bf7bf0] ++ arm (p.start+8) (p.slots+16) ++ [0xd61f0220,0xd503201f,0xd503201f])

/-- auipc and ld bring the slot into t3. The jump leaves its own address in
t1, from which the loader's part finds the number of the entry. -/
private def riscvStub (stub slot : Nat) : ByteArray :=
  let d := (slot : Int)-stub
  words [fill .riscv 23 0x00000e17 d,fill .riscv 27 0x000e3e03 d,0x000e0367,0x00000013]

private def riscvLazy : ByteArray :=
  let d := (p.slots : Int)-p.start
  let first := (p.entries : Int)-p.start+12
  words [fill .riscv 23 0x00000397 d,0x41c30333,fill .riscv 27 0x0003be03 d,fill .riscv 27 0x00030313 (-first),
    fill .riscv 27 0x00038293 d,0x00135313,0x0082b283,0x000e0067]

/-- The same on LoongArch with pcaddu12i, ld.d and jirl. -/
private def loongStub (stub slot : Nat) : ByteArray :=
  let d := (slot : Int)-stub
  words [fill .loongarch 121 0x1c00000f d,fill .loongarch 72 0x28c001ef d,0x4c0001ed,0x03400000]

private def loongLazy : ByteArray :=
  let d := (p.slots : Int)-p.start
  let first := (p.entries : Int)-p.start+12
  words [fill .loongarch 121 0x1c00000e d,0x0011bdad,fill .loongarch 72 0x28c001cf d,fill .loongarch 72 0x02c001ad (-first),
    fill .loongarch 72 0x02c001cc d,0x004505ad,0x28c0218c,0x4c0001e0]

/-- addis, ld, mtctr and bctr. The first half counts from r12, which has the
address of the entry, and the second from the TOC pointer. -/
private def powerStub (stub slot : Nat) : ByteArray :=
  let load := fun (base : Nat) (d : Int) => [fill .power 6 (0x3d800000+base*0x10000) d,fill .power 57 0xe98c0000 d,0x7d8903a6,0x4e800420]
  words (load 12 ((slot : Int)-stub) ++ [0xf8410018] ++ load 2 ((slot : Int)-p.toc) ++ [0x60000000,0x60000000,0x60000000])

/-- The entries for each function follow the code that they jump to. It finds
their number from r12, and the slots from the distance stored before it. -/
private def powerLazy : ByteArray :=
  join [le 8 (((p.slots : Int)-(p.start+16)) % 2^64).toNat,
    words ([0x7c0802a6,0x429f0005,0x7d6802a6,0xe84bfff0,0x7c0803a6,0x7d8b6050,0x7d625a14,0x380cffd0,0xe98b0000,
      0x7800f082,0x7d8903a6,0xe96b0008,0x4e800420,0x60000000] ++
      (List.range p.count).map fun i => fill .power 10 0x48000000 (8-((64+4*i : Nat) : Int)))]

/-- The entry at address `stub`, and whether its function is in another module. -/
def entry (m : Machine) (stub slot : Nat) (apart : Bool) : ByteArray :=
  match m with
  | .x86 | .x32 => x86Stub stub slot
  | .i386 => i386Stub p stub slot
  | .arm => arm32Stub stub slot
  | .s390 => s390Stub stub slot
  | .m68k => m68kStub stub slot
  | .sh => shStub stub slot
  | .ppc32 => ppc32Stub stub slot
  | .sparc => sparcStub stub slot apart
  | .aarch64 => armStub stub slot
  | .riscv => riscvStub stub slot
  | .loongarch => loongStub stub slot
  | .power => powerStub p stub slot

/-- The code that calls the loader. -/
def lazy (m : Machine) : ByteArray :=
  match m with
  | .x86 | .x32 => x86Lazy p
  | .i386 => i386Lazy p
  | .arm => arm32Lazy p
  | .s390 => s390Lazy p
  | .m68k => m68kLazy p
  | .ppc32 => ppc32Lazy p
  | .sh | .sparc => .empty
  | .aarch64 => armLazy p
  | .riscv => riscvLazy p
  | .loongarch => loongLazy p
  | .power => powerLazy p

/-- Four bytes, lowest first. -/
theorem le_four (n : Nat) :
    (le 4 n).data = #[n.toUInt8,(n/256).toUInt8,(n/256/256).toUInt8,(n/256/256/256).toUInt8] := by
  simp [le,List.range',show (ByteArray.emptyWithCapacity 4).data = #[] from rfl]

theorem entry_x86 (stub slot : Nat) (apart : Bool) {d : Nat} (far : (((slot : Int) - ((stub+6 : Nat)+4)) % 2^32).toNat = d) :
    (entry p .x86 stub slot apart).data = #[0xf3,0x0f,0x1e,0xfa,0xff,0x25,d.toUInt8,(d/256).toUInt8,(d/256/256).toUInt8,
      (d/256/256/256).toUInt8,0x66,0x0f,0x1f,0x44,0x00,0x00] := by
  subst far
  simp [entry,x86Stub,next,join,ByteArray.data_append,le_four]


/-! ## The first call -/

/-- The displacement of a four-byte operand that ends its instruction. -/
def gap (target field : Nat) : Nat := (((target : Int) - (field+4)) % 2^32).toNat

/-- Four bytes, lowest first. -/
def four (n : Nat) : List UInt8 := [n.toUInt8,(n/256).toUInt8,(n/256/256).toUInt8,(n/256/256/256).toUInt8]

private theorem fold_keep {α : Type} {f : α → ByteArray} (xs : List α) (a : ByteArray) {k : Nat} (lt : k < a.size) :
    (xs.foldl (fun o x => o ++ f x) a).data[k]? = a.data[k]? := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih _ (by rw [ByteArray.size_append]; omega),ByteArray.data_append,
      Array.getElem?_append_left (show k < a.data.size from lt)]

private theorem fold_get {α : Type} {f : α → ByteArray} {n : Nat} (xs : List α) (size : ∀ x, (f x).size = n) (a : ByteArray)
    {i j : Nat} {x : α} (at_ : xs[i]? = some x) (small : j < n) :
    (xs.foldl (fun o x => o ++ f x) a).data[a.size+n*i+j]? = (f x).data[j]? := by
  induction xs generalizing a i with
  | nil => simp at at_
  | cons y xs ih =>
    rw [List.foldl_cons]
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero,Option.some.injEq] at at_
      subst at_
      have := size y
      rw [fold_keep _ _ (by rw [ByteArray.size_append]; omega),ByteArray.data_append,
        Array.getElem?_append_right (show a.data.size ≤ _ from by change a.size ≤ _; omega)]
      congr 1
      change a.size+n*0+j-a.size = j
      omega
    | succ i =>
      have := ih (a ++ f y) (i := i) (by simpa using at_)
      rw [ByteArray.size_append,size y] at this
      rw [← this]
      congr 1
      rw [Nat.mul_succ]
      omega

/-- The code that an entry leads to before its function is bound: ENDBR64, a push of the
number of the entry, and a jump to the start of `.plt`. -/
theorem lazy_x86 {i j : Nat} (lt : i < p.count) (small : j < 16) : (lazy p .x86).data[16*(i+1)+j]? =
    ([0xf3,0x0f,0x1e,0xfa,0x68] ++ four i ++ [0xe9] ++ four (gap p.start (p.start+16*(i+1)+10)) ++ [0x66,0x90])[j]? := by
  have made := fold_get (n := 16) (f := fun i => join [⟨#[0xf3,0x0f,0x1e,0xfa,0x68]⟩,le 4 i,⟨#[0xe9]⟩,
      next p.start (p.start+16*(i+1)+10),⟨#[0x66,0x90]⟩]) (List.range' 0 p.count)
    (fun i => by simp [join,ByteArray.size,next,le_four]) (join [⟨#[0xff,0x35]⟩,next (p.slots+8) (p.start+2),⟨#[0xff,0x25]⟩,
      next (p.slots+16) (p.start+8),⟨#[0x0f,0x1f,0x40,0x00]⟩]) (i := i) (j := j) (x := i) (by simp [lt]) small
  have first : (join [⟨#[0xff,0x35]⟩,next (p.slots+8) (p.start+2),⟨#[0xff,0x25]⟩,
      next (p.slots+16) (p.start+8),⟨#[0x0f,0x1f,0x40,0x00]⟩]).size = 16 := by simp [join,ByteArray.size,next,le_four]
  rw [first,show 16+16*i+j = 16*(i+1)+j by omega] at made
  simp only [lazy,x86Lazy,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  refine Eq.trans ?_ (made.trans ?_)
  · simp [pure]
  · rw [← Array.getElem?_toList]
    simp [join,next,le_four,four,gap]

/-- The start of `.plt` pushes the second word of the GOT and jumps through the third. -/
theorem lazy_x86_start {j : Nat} (small : j < 16) : (lazy p .x86).data[j]? =
    ([0xff,0x35] ++ four (gap (p.slots+8) (p.start+2)) ++ [0xff,0x25] ++ four (gap (p.slots+16) (p.start+8)) ++
      [0x0f,0x1f,0x40,0x00])[j]? := by
  have made := fold_keep (f := fun i => join [⟨#[0xf3,0x0f,0x1e,0xfa,0x68]⟩,le 4 i,⟨#[0xe9]⟩,
      next p.start (p.start+16*(i+1)+10),⟨#[0x66,0x90]⟩]) (List.range' 0 p.count) (join [⟨#[0xff,0x35]⟩,next (p.slots+8) (p.start+2),⟨#[0xff,0x25]⟩,
      next (p.slots+16) (p.start+8),⟨#[0x0f,0x1f,0x40,0x00]⟩]) (k := j) (by simpa [join,ByteArray.size,next,le_four] using small)
  simp only [lazy,x86Lazy,Id.run,Std.Legacy.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind]
  refine Eq.trans ?_ (made.trans ?_)
  · simp [pure]
  · rw [← Array.getElem?_toList]
    simp [join,next,le_four,four,gap]

end SystemLink.Plt
