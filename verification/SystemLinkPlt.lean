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

end Plt

namespace Machine

/-- Bytes in an entry of `.plt.sec`. -/
def stubSize : Machine → Nat
  | .x86 | .riscv | .loongarch => 16
  | .aarch64 => 24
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
  | .x86 => 16*(n+1)
  | .aarch64 | .riscv | .loongarch => 32
  | .power => 64+4*n

end Machine

namespace Plt
variable (p : Place)

/-- What a slot holds before its function is bound. -/
def unbound (m : Machine) (i : Nat) : Nat :=
  match m with
  | .x86 => p.start+16*(i+1)
  | .aarch64 | .riscv | .loongarch => p.start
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

/-- The entry at address `stub`. -/
def entry (m : Machine) (stub slot : Nat) : ByteArray :=
  match m with
  | .x86 => x86Stub stub slot
  | .aarch64 => armStub stub slot
  | .riscv => riscvStub stub slot
  | .loongarch => loongStub stub slot
  | .power => powerStub p stub slot

/-- The code that calls the loader. -/
def lazy (m : Machine) : ByteArray :=
  match m with
  | .x86 => x86Lazy p
  | .aarch64 => armLazy p
  | .riscv => riscvLazy p
  | .loongarch => loongLazy p
  | .power => powerLazy p

/-- Four bytes, lowest first. -/
theorem le_four (n : Nat) :
    (le 4 n).data = #[n.toUInt8,(n/256).toUInt8,(n/256/256).toUInt8,(n/256/256/256).toUInt8] := by
  simp [le,List.range',show (ByteArray.emptyWithCapacity 4).data = #[] from rfl]

theorem entry_x86 (stub slot : Nat) {d : Nat} (far : (((slot : Int) - ((stub+6 : Nat)+4)) % 2^32).toNat = d) :
    (entry p .x86 stub slot).data = #[0xf3,0x0f,0x1e,0xfa,0xff,0x25,d.toUInt8,(d/256).toUInt8,(d/256/256).toUInt8,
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
