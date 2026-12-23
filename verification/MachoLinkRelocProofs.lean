import MachoLinkReloc

/-! What `MachoLink.Reloc.apply` guarantees. Reading back a stored field
gives the address that the relocation's formula names, nothing else in
the section changes, and code that wants a symbol's address gets it both
through a cell and after the load of the cell is replaced. -/
namespace MachoLink.Reloc
open CoreLink

/-- Every type that a record can have has a formula, except SUBTRACTOR,
which `fold` joins to the record after it. -/
theorem rule_total (arch : Arch) (code : Nat) (kind : FixupKind) (h : kind.code = code) :
    (rule arch kind).isSome = ((shape arch code).isSome && code != subtractor arch) := by
  subst h
  obtain ⟨code,width,pcrel,minus⟩ := kind
  by_cases small : code < 12
  · have : code ∈ List.range 12 := List.mem_range.mpr small
    simp only [List.range,List.range.loop,List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> cases arch <;> rfl
  · obtain ⟨n,rfl⟩ : ∃ n, code = n+12 := ⟨code-12,by omega⟩
    cases arch <;> rfl

theorem lower_reads {form : Form} {direct : Bool} {old new : Nat} {at_ target : Int}
    (h : lower form direct old at_ target = .ok new) :
    form.read new at_ = some (form.expects target) := by
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  exact Form.read_write h

/-! ### Loads of a cell -/

/-- What the machine finds in eight bytes of memory. -/
abbrev Memory := Int → Option Int

/-- The register's value after `adrp` at `at_` and the `ldr` or `add` that
uses its result. -/
def pairValue (memory : Memory) (page low : Nat) (at_ : Int) : Option Int := do
  let base ← Form.page.read page at_
  let rest ← Form.low.read low 0
  let i := BitVec.ofNat 32 low
  if isLoad i then memory (base+rest)
  else if i &&& 0xffc00000 = 0x91000000 then some (base+rest) else none

/-- The register's value after an x86-64 `mov` (8b) or `lea` (8d) whose
displacement field is at `at_` and ends the instruction. -/
def moveValue (memory : Memory) (opcode displacement : Nat) (at_ : Int) : Option Int := do
  let a ← (Form.relative 4).read displacement at_
  if opcode = 0x8b then memory a else if opcode = 0x8d then some a else none

/-- The aim of a load is either a cell with the address, or the address. -/
theorem cell_aim {r : Resolved} {c : Option Int} {load direct : Bool} {target : Int}
    (h : cell r c load 0 = .ok (.address target direct)) :
    (c = some target ∧ direct = false) ∨
      (c = none ∧ direct = true ∧ r.home = .image target ∧ r.coalesced = false) := by
  unfold cell at h
  split at h
  · cases h; left; simp
  · rename_i home
    obtain ⟨_,h⟩ := require_then h
    obtain ⟨k,h⟩ := require_then h
    obtain ⟨_,h⟩ := require_then h
    cases h
    right
    exact ⟨rfl,rfl,home,by simpa using k⟩
  · cases h

theorem insert_mask (i m : BitVec 32) (v : BitVec 12)
    (h : (List.range' 10 12).all (fun n => !m.getLsbD n) = true) :
    insert i 10 v &&& m = i &&& m := by
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  rw [BitVec.getLsbD_and,BitVec.getLsbD_and,insert_get _ _ _ _ hn]
  split
  · rename_i k
    have := List.all_eq_true.mp h n (List.mem_range'_1.mpr ⟨k.1,by omega⟩)
    simp at this
    simp [this]
  · rfl

/-- Storing a page offset does not turn one instruction into another. -/
theorem low_keeps {old new : Nat} {at_ target : Int}
    (h : Form.low.write old at_ target = .ok new) :
    BitVec.ofNat 32 new &&& 0xffc00000 = BitVec.ofNat 32 old &&& 0xffc00000 := by
  dsimp only [Form.write] at h
  split at h
  · obtain ⟨_,h⟩ := require_then h
    cases h
    rw [ofNat_toNat]
    exact insert_mask _ _ _ (by decide)
  · cases h

theorem compute_add (i : BitVec 32) : compute i &&& 0xffc00000 = 0x91000000 := by
  unfold compute
  apply BitVec.eq_of_getLsbD_eq
  intro n hn
  have : ∀ n < 32, ((0x3ff : BitVec 32).getLsbD n && (0xffc00000 : BitVec 32).getLsbD n) = false ∧
      ((0x91000000 : BitVec 32).getLsbD n && (0xffc00000 : BitVec 32).getLsbD n) =
        (0x91000000 : BitVec 32).getLsbD n := by decide
  obtain ⟨a,b⟩ := this n hn
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_or,Bool.and_or_distrib_right,Bool.and_assoc,a,b,
    Bool.and_false,Bool.or_false]

/-- An arm64 GOT or thread-local load leaves the symbol's address in the
register, through the cell or without it. An image is moved by whole pages. -/
theorem arm64_load {r : Resolved} {c : Option Int} {load direct : Bool}
    {address target at_ from_ slide : Int} {page low newPage newLow : Nat} {memory : Memory}
    (aimed : cell r c load 0 = .ok (.address target direct))
    (home : c = none → r.home = .image address)
    (instruction : isLoad (BitVec.ofNat 32 low) = true)
    (first : lower .page direct page at_ target = .ok newPage)
    (second : lower .low direct low from_ target = .ok newLow)
    (pages : slide % 4096 = 0)
    (filled : ∀ a, c = some a → memory (a+slide) = some (address+slide)) :
    pairValue memory newPage newLow (at_+slide) = some (address+slide) := by
  have readPage : Form.page.read newPage (at_+slide) = some (pageOf target+slide) := by
    have := lower_reads first
    simp only [Form.read,Form.expects,Option.some.injEq,pageOf] at this ⊢
    omega
  have readLow : Form.low.read newLow 0 = some (target % 4096) := lower_reads second
  have sum : pageOf target+slide+target % 4096 = target+slide := by unfold pageOf; omega
  unfold pairValue
  simp only [readPage,readLow,bind,Option.bind,sum]
  rcases cell_aim aimed with ⟨rfl,rfl⟩ | ⟨rfl,rfl,at_home,_⟩
  · have same := low_keeps (old := low) (at_ := from_) second
    have : isLoad (BitVec.ofNat 32 newLow) = true := by
      unfold isLoad at instruction ⊢
      rwa [same]
    simp only [this,ite_true]
    exact filled _ rfl
  · obtain ⟨old,made,second⟩ := bind_ok.mp second
    obtain ⟨_,made⟩ := require_then made
    cases made
    have same := low_keeps second
    rw [ofNat_toNat,compute_add] at same
    have : isLoad (BitVec.ofNat 32 newLow) = false := by
      unfold isLoad
      rw [same]
      decide
    simp only [this,Bool.false_eq_true,ite_false,same,ite_true]
    cases (home rfl).symm.trans at_home
    rfl

/-- The same for x86-64. The caller stores the opcode that `direct` asks
for, as `loadToLea` does. -/
theorem x64_load {r : Resolved} {c : Option Int} {load direct : Bool}
    {address target at_ slide : Int} {old displacement : Nat} {memory : Memory}
    (aimed : cell r c load 0 = .ok (.address target direct))
    (home : c = none → r.home = .image address)
    (stored : lower (.relative 4) direct old at_ target = .ok displacement)
    (filled : ∀ a, c = some a → memory (a+slide) = some (address+slide)) :
    moveValue memory (if direct then 0x8d else 0x8b) displacement (at_+slide) =
      some (address+slide) := by
  have read : (Form.relative 4).read displacement (at_+slide) = some (target+slide) := by
    have := lower_reads stored
    simp only [Form.read,Form.expects,Option.some.injEq] at this ⊢
    omega
  unfold moveValue
  simp only [read,bind,Option.bind]
  rcases cell_aim aimed with ⟨rfl,rfl⟩ | ⟨rfl,rfl,at_home,_⟩
  · simpa using filled _ rfl
  · cases (home rfl).symm.trans at_home
    simp

/-! ### Whole fixups -/

theorem loadToLea_patch {data : ByteArray} {offset : Nat} {p : Patch}
    (h : loadToLea data offset = .ok p) : 3 ≤ offset ∧ p = ⟨offset-2,1,0x8d⟩ := by
  obtain ⟨a,h⟩ := require_then h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,h⟩ := require_then h
  cases h
  exact ⟨by simpa using a,rfl⟩

/-- The numbers that a field can state for an aim. A thread-local
descriptor states an offset into the initial data. -/
def Aim.states (s : Site) (a : Aim) (v : Int) : Prop :=
  a = .constant v ∨ (∃ direct, a = .address v direct) ∨
    ∃ address direct, a = .address address direct ∧ s.within address = some v

/-- Patches that put a value in a field and change nothing else but, on
x86-64, the opcode before it. -/
structure Stored (c : Context) (s : Site) (f : Fixup) (form : Form) (value : Int)
    (patches : List Patch) : Prop where
  means : ∃ word, ⟨f.offset,form.width,word⟩ ∈ patches ∧
    form.read word s.address = some (form.expects value)
  only : ∀ p ∈ patches, (p.offset = f.offset ∧ p.width = form.width) ∨
    (c.arch = .x64 ∧ 3 ≤ f.offset ∧ p = ⟨f.offset-2,1,0x8d⟩)

theorem store_stored {c : Context} {s : Site} {f : Fixup} {data : ByteArray} {form : Form}
    {old : Nat} {v : Int} {direct : Bool} {out : Output}
    (h : store c s f data form old v direct = .ok out) :
    ∃ patches, out = .store patches ∧ Stored c s f form v patches := by
  obtain ⟨word,low,h⟩ := bind_ok.mp h
  have reads := lower_reads low
  split at h
  · rename_i x64
    obtain ⟨p,lea,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨room,rfl⟩ := loadToLea_patch lea
    refine ⟨_,rfl,⟨word,by simp,reads⟩,?_⟩
    intro p mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · right
      simp only [Bool.and_eq_true,beq_iff_eq] at x64
      exact ⟨x64.2,room,rfl⟩
    · exact .inl ⟨rfl,rfl⟩
  · cases h
    refine ⟨_,rfl,⟨word,by simp,reads⟩,?_⟩
    intro p mem
    simp only [List.mem_singleton] at mem
    subst mem
    exact .inl ⟨rfl,rfl⟩

/-- What a finished fixup says about the formula it came from. -/
def Means (c : Context) (s : Site) (f : Fixup) (form : Form) (a : Aim) : Output → Prop
  | .store patches => ∃ v, a.states s v ∧ Stored c s f form v patches
  | .pointer p => p.offset = f.offset ∧ form = .number 8 ∧
      ((∃ v direct, a = .address v direct ∧ p.to = .here v) ∨
        ∃ i addend, a = .bound i addend ∧ p.to = .bound i addend)

theorem emit_means {c : Context} {s : Site} {f : Fixup} {data : ByteArray} {old : Nat}
    {form : Form} {a : Aim} {out : Output} (h : emit c s f data old form a = .ok out) :
    Means c s f form a out := by
  have direct {v : Int} {d : Bool} (states : a.states s v)
      (h : store c s f data form old v d = .ok out) : Means c s f form a out := by
    obtain ⟨patches,rfl,k⟩ := store_stored h
    exact ⟨v,states,k⟩
  unfold emit at h
  dsimp only at h
  split at h
  · obtain ⟨k,h⟩ := require_then h
    cases h
    exact ⟨rfl,by simpa using k,.inr ⟨_,_,rfl,rfl⟩⟩
  · obtain ⟨_,h⟩ := require_then h
    obtain ⟨_,h⟩ := require_then h
    exact direct (.inl rfl) h
  · split at h
    · split at h
      · rename_i within
        obtain ⟨_,h⟩ := require_then h
        exact direct (.inr (.inr ⟨_,_,rfl,within⟩)) h
      · split at h
        · obtain ⟨k,h⟩ := require_then h
          cases h
          exact ⟨rfl,by simpa using k,.inl ⟨_,_,rfl,rfl⟩⟩
        · exact direct (.inr (.inl ⟨_,rfl⟩)) h
    · exact direct (.inr (.inl ⟨_,rfl⟩)) h

/-- Every fixup that `apply` accepts is done right: the finished bytes,
read by `Form.read`, or the pointer handed to dyld, state the value that
`aim` computed from the relocation's formula. -/
theorem apply_means {c : Context} {s : Site} {f : Fixup} {data : ByteArray} {out : Output}
    (h : apply c s f data = .ok out) :
    legal c.arch f ∧ ∃ stored r a, field data f.offset f.kind.width = .ok stored ∧
      aim c s f stored = .ok (r,a) ∧ r.form.width = f.kind.width ∧ Means c s f r.form a out := by
  obtain ⟨shaped,h⟩ := require_then h
  obtain ⟨stored,read,h⟩ := bind_ok.mp h
  obtain ⟨⟨r,a⟩,aimed,h⟩ := bind_ok.mp h
  obtain ⟨width,h⟩ := require_then h
  exact ⟨shaped,stored,r,a,read,aimed,by simpa using width,emit_means h⟩

/-- An x86-64 load that computes its address becomes `leaq`, whose operand is the address. -/
theorem apply_opcode {c : Context} {s : Site} {f : Fixup} {data : ByteArray} {out : Output} {stored past : Nat}
    {r : Rule} {t : Int} (h : apply c s f data = .ok out) (arch : c.arch = .x64)
    (read : field data f.offset f.kind.width = .ok stored) (aimed : aim c s f stored = .ok (r,.address t true))
    (form : r.form = .relative past) : 3 ≤ f.offset ∧
      ∃ word, out = .store [⟨f.offset-2,1,0x8d⟩,⟨f.offset,4,word⟩] ∧ (Form.relative past).read word s.address = some t := by
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨old,same,h⟩ := bind_ok.mp h
  cases read.symm.trans same
  obtain ⟨_,same,h⟩ := bind_ok.mp h
  cases aimed.symm.trans same
  obtain ⟨_,h⟩ := require_then h
  simp only [emit,form] at h
  obtain ⟨word,low,h⟩ := bind_ok.mp h
  simp only [arch,beq_self_eq_true,Bool.and_true,ite_true] at h
  obtain ⟨p,lea,h⟩ := bind_ok.mp h
  cases h
  obtain ⟨room,rfl⟩ := loadToLea_patch lea
  exact ⟨room,word,rfl,lower_reads low⟩

/-- Only arm64e signs pointers. -/
theorem apply_plain {c : Context} {s : Site} {f : Fixup} {data : ByteArray} {p : Pointer}
    (h : apply c s f data = .ok (.pointer p)) (arch : c.arch ≠ .arm64e) : p.auth = none := by
  obtain ⟨_,h⟩ := require_then h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  obtain ⟨_,h⟩ := require_then h
  have stored {form : Form} {old : Nat} {v : Int} {d : Bool} (h : store c s f data form old v d = .ok (.pointer p)) :
      p.auth = none := by
    obtain ⟨_,eq,_⟩ := store_stored h
    cases eq
  unfold emit at h
  have unsigned : (c.arch == .arm64e) = false := by simpa using arch
  simp only [unsigned,Bool.false_and,Bool.false_eq_true,ite_false] at h
  split at h
  · obtain ⟨_,h⟩ := require_then h
    cases h; rfl
  · obtain ⟨_,h⟩ := require_then h
    obtain ⟨_,h⟩ := require_then h
    exact stored h
  · split at h
    · split at h
      · obtain ⟨_,h⟩ := require_then h
        exact stored h
      · split at h
        · obtain ⟨_,h⟩ := require_then h
          cases h; rfl
        · exact stored h
    · exact stored h

end MachoLink.Reloc
