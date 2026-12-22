import MachoLinkTables

/-! Import stubs. Each jumps to the address that dyld has stored in a
slot of the GOT. -/
namespace MachoLink.Tables
open CoreLink

def stubSize : Arch → Nat
  | .x64 => 6
  | .arm64 => 12
  | .arm64e => 16

/-- A distance as a two's complement field of `n` bits. -/
def reach (n source target : Nat) : Result Nat := do
  require (source ≤ target+2^(n-1) && target < source+2^(n-1)) "a stub is too far from its slot"
  return if source ≤ target then target-source else 2^n+target-source

/-- Where a distance leads. -/
def land (n source distance : Nat) : Nat :=
  if distance < 2^(n-1) then source+distance else source+distance-2^n

/-- `adrp xR, page`. -/
def adrp (register distance : Nat) : List (Nat × Nat) :=
  [(5,register),(19,distance/4),(5,0x10),(2,distance%4),(1,1)]

/-- `ldr x16, [x16, #low]`. -/
def loadSlot (low : Nat) : List (Nat × Nat) := [(5,16),(5,16),(12,low/8),(10,0x3e5)]

/-- `add x17, x17, #low`. -/
def addLow (low : Nat) : List (Nat × Nat) := [(5,17),(5,17),(12,low),(10,0x244)]

/-- The instructions of a stub at `address` that jumps through `slot`. -/
def stub (arch : Arch) (address slot : Nat) : Result (List UInt8) :=
  match arch with
  | .x64 => do -- jmpq *slot(%rip)
    return le 2 0x25ff ++ le 4 (← reach 32 (address+6) slot)
  | .arm64 => do -- adrp x16, page; ldr x16, [x16, #low]; br x16
    require (slot%8 = 0) "a slot is not aligned"
    let d ← reach 21 (address/4096) (slot/4096)
    return le 4 (pack (adrp 16 d)) ++ (le 4 (pack (loadSlot (slot%4096))) ++ le 4 0xd61f0200)
  | .arm64e => do -- adrp x17, page; add x17, x17, #low; ldr x16, [x17]; braa x16, x17
    require (slot%8 = 0) "a slot is not aligned"
    let d ← reach 21 (address/4096) (slot/4096)
    return le 4 (pack (adrp 17 d)) ++ (le 4 (pack (addLow (slot%4096))) ++
      (le 4 0xf9400230 ++ le 4 0xd71f0a11))

/-- The slot that a stub at `p`, loaded at `address`, jumps through. -/
def readStub (arch : Arch) (b : ByteArray) (p address : Nat) : Result Nat :=
  let word := fun i => field b (p+4*i) 4
  let page := fun (register w : Nat) => match unpack [5,19,5,2,1] w with
    | [r,high,o,low,x] =>
      if r = register ∧ o = 0x10 ∧ x = 1 then .ok (4096*land 21 (address/4096) (4*high+low))
      else .error "a stub does not start with adrp"
    | _ => .error "a stub does not start with adrp"
  match arch with
  | .x64 => do
    require ((← field b p 2) = 0x25ff) "a stub is not an indirect jump"
    return land 32 (address+6) (← field b (p+2) 4)
  | .arm64 => do
    let start ← page 16 (← word 0)
    match unpack [5,5,12,10] (← word 1) with
    | [t,n,low,o] =>
      require (t = 16 && n = 16 && o = 0x3e5 && (← word 2) = 0xd61f0200) "a stub does not load and jump"
      return start+8*low
    | _ => .error "a stub does not load and jump"
  | .arm64e => do
    let start ← page 17 (← word 0)
    match unpack [5,5,12,10] (← word 1) with
    | [d,n,low,o] =>
      require (d = 17 && n = 17 && o = 0x244 && (← word 2) = 0xf9400230 && (← word 3) = 0xd71f0a11)
        "a stub does not load and jump"
      return start+low
    | _ => .error "a stub does not load and jump"

/-- One stub after another, from `address`. -/
def writeStubs (arch : Arch) (address : Nat) : List Nat → Result (List UInt8)
  | [] => .ok []
  | slot :: r => do return (← stub arch address slot) ++ (← writeStubs arch (address+stubSize arch) r)

def readStubs (arch : Arch) (b : ByteArray) : Nat → Nat → Nat → Result (List Nat)
  | 0, _, _ => .ok []
  | n+1, p, address => do
    return (← readStub arch b p address) :: (← readStubs arch b n (p+stubSize arch) (address+stubSize arch))

theorem land_reach32 (h : reach 32 s t = .ok d) : land 32 s d = t ∧ d < 2^32 := by
  simp only [reach,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨_,_⟩,rfl⟩ := h
  unfold land
  split <;> split <;> omega

theorem land_reach21 (h : reach 21 s t = .ok d) : land 21 s d = t ∧ d < 2^21 := by
  simp only [reach,bind_ok,require_ok,pure_ok,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨_,⟨_,_⟩,rfl⟩ := h
  unfold land
  split <;> split <;> omega

theorem read_packed {r : List (Nat × Nat)} (h : Holds b p (le 4 (pack r))) (ok : fits r)
    (width : (r.map (·.1)).sum = 32) :
    field b p 4 = .ok (pack r) ∧ unpack (r.map (·.1)) (pack r) = r.map (·.2) := by
  have := pack_lt ok
  rw [width] at this
  exact ⟨field_le h (by omega),unpack_pack ok⟩

theorem readStub_holds (w : stub arch address slot = .ok l) (h : Holds b p l) :
    l.length = stubSize arch ∧ readStub arch b p address = .ok slot := by
  cases arch with
  | x64 =>
    simp only [stub,bind_ok,pure_ok] at w
    obtain ⟨d,hd,rfl⟩ := w
    have ⟨lands,small⟩ := land_reach32 hd
    have ⟨a,c⟩ := holds_append.mp h
    rw [le_length] at c
    refine ⟨by simp [stubSize],?_⟩
    simp only [readStub,field_le a (by omega),field_le c (by omega),bind_ok,require_ok,pure_ok]
    exact ⟨_,rfl,(),by simp,_,rfl,lands⟩
  | arm64 =>
    simp only [stub,bind_ok,pure_ok,require_ok,decide_eq_true_eq] at w
    obtain ⟨_,aligned,d,hd,rfl⟩ := w
    have ⟨lands,small⟩ := land_reach21 hd
    have ⟨a,h⟩ := holds_append.mp h
    have ⟨c,e⟩ := holds_append.mp h
    simp only [le_length,Nat.add_assoc] at c e
    have ⟨a,ua⟩ := read_packed a (by simp [adrp]; omega) rfl
    have ⟨c,uc⟩ := read_packed c (by simp [loadSlot]; omega) rfl
    have e := field_le e (by omega)
    simp only [adrp,loadSlot,List.map_cons,List.map_nil] at ua uc a c
    refine ⟨by simp [stubSize],?_⟩
    simp [readStub,a,c,e,ua,uc,show 4*(d/4)+d%4 = d by omega,lands]
    omega
  | arm64e =>
    simp only [stub,bind_ok,pure_ok,require_ok,decide_eq_true_eq] at w
    obtain ⟨_,aligned,d,hd,rfl⟩ := w
    have ⟨lands,small⟩ := land_reach21 hd
    have ⟨a,h⟩ := holds_append.mp h
    have ⟨c,h⟩ := holds_append.mp h
    have ⟨e,f⟩ := holds_append.mp h
    simp only [le_length,Nat.add_assoc] at c e f
    have ⟨a,ua⟩ := read_packed a (by simp [adrp]; omega) rfl
    have ⟨c,uc⟩ := read_packed c (by simp [addLow]; omega) rfl
    have e := field_le e (by omega)
    have f := field_le f (by omega)
    simp only [adrp,addLow,List.map_cons,List.map_nil] at ua uc a c
    refine ⟨by simp [stubSize],?_⟩
    simp [readStub,a,c,e,f,ua,uc,show 4*(d/4)+d%4 = d by omega,lands]
    omega

theorem writeStubs_length : ∀ {slots address l}, writeStubs arch address slots = .ok l →
    l.length = stubSize arch*slots.length
  | [], _, l, h => by simp [writeStubs] at h; simp [← h]
  | s :: r, address, l, h => by
    simp only [writeStubs,bind_ok,pure_ok] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    have := (readStub_holds hx (holds_file x)).1
    simp [this,writeStubs_length hy,Nat.mul_add,Nat.add_comm]

/-- Stubs jump through the slots that they were written for. -/
theorem readStubs_write : ∀ {slots address l p}, writeStubs arch address slots = .ok l → Holds b p l →
    readStubs arch b slots.length p address = .ok slots
  | [], _, _, _, _, _ => rfl
  | s :: r, address, l, p, h, at_ => by
    simp only [writeStubs,bind_ok,pure_ok] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    have ⟨a,c⟩ := holds_append.mp at_
    have ⟨size,first⟩ := readStub_holds hx a
    rw [size] at c
    simp only [List.length_cons,readStubs,first,readStubs_write hy c,bind_ok,pure_ok]
    exact ⟨_,rfl,_,rfl,rfl⟩

end MachoLink.Tables
