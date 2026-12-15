import DynPltX86

/-! Byte contracts for x86-64 retpolines and the GNU descriptor trampoline.
The two PLT formats below are independent of the ordinary classic path. -/
namespace Relr.Dynamic.PltExtra
open PltX86

def rel (dst next : Nat) := octets 4 (disp dst next)
def operand (xs : List Nat) (off : Nat) := value ((xs.drop off).take 4)
def target (pc : Nat) (xs : List Nat) (off : Nat) :=
  rip (pc+off+4) (operand xs off)

private theorem little {x : Nat} (h : x < 2^32) : value (octets 4 x) = x := by
  have s := readSerialized 4 false [x] (by simpa using h)
  have len : (octets 4 x).length = 4 := rfl
  simpa [serialize,order,readWords,List.take_of_length_le (Nat.le_of_eq len)] using s

private theorem field {x p a : Nat} {bs : List Nat} (bias : Nat)
    (ok : fits x (p+a+4)) (bytes : (bs.drop a).take 4 = rel x (p+a+4)) :
    target (bias+p) bs a = bias+x := by
  unfold target operand
  rw [bytes,rel,little (x := disp x (p+a+4)) (Nat.mod_lt _ (by decide : 0 < 2^32)),Nat.add_assoc bias,
    Nat.add_assoc bias]
  exact displacement ok bias

def descriptor (p g slot : Nat) : List Nat :=
  [243,15,30,250,255,53] ++ rel (g+8) (p+10) ++ [255,37] ++ rel slot (p+16)

theorem descriptorTargets {p g slot : Nat} (bias : Nat) (a : fits (g+8) (p+10))
    (b : fits slot (p+16)) :
    let code := descriptor p g slot
    code.length = 16 ∧ target (bias+p) code 6 = bias+(g+8) ∧
      target (bias+p) code 12 = bias+slot := by
  exact ⟨rfl,field bias a rfl,field bias b rfl⟩

def spin : List Nat := [243,144,15,174,232,235,249]
def tail64 : List Nat := [76,137,28,36,195] ++ List.replicate 11 204

def headCode (p g : Nat) : Bool → List Nat
  | true => [232,11,0,0,0] ++ spin ++ List.replicate 4 204 ++ tail64
  | false => [255,53] ++ rel (g+8) (p+6) ++ [76,139,29] ++ rel (g+16) (p+13) ++
    [232,14,0,0,0] ++ spin ++ List.replicate 7 204 ++ tail64

def entry (p pc slot i : Nat) (now : Bool) :=
  [76,139,29] ++ rel slot (pc+7) ++
  if now then [233] ++ rel p (pc+12) ++ List.replicate 4 204
  else [232] ++ rel (p+32) (pc+12) ++ [233] ++ rel (p+18) (pc+17) ++
    [104] ++ octets 4 i ++ [233] ++ rel p (pc+27) ++ List.replicate 5 204

theorem eagerHeader (p g bias : Nat) :
    let bs := headCode p g true
    bs.length = 32 ∧ target (bias+p) bs 1 = bias+p+16 ∧
      (bs.drop 5).take 7 = spin ∧ bs.drop 16 = tail64 := by
  exact ⟨rfl,by change bias+p+1+4+11 = _; omega,rfl,rfl⟩

theorem lazyHeader {p g : Nat} (bias : Nat) (a : fits (g+8) (p+6))
    (b : fits (g+16) (p+13)) :
    let bs := headCode p g false
    bs.length = 48 ∧ target (bias+p) bs 2 = bias+(g+8) ∧ target (bias+p) bs 9 = bias+(g+16) ∧
      target (bias+p) bs 14 = bias+p+32 ∧ (bs.drop 18).take 7 = spin ∧ bs.drop 32 = tail64 := by
  exact ⟨rfl,field bias a rfl,field bias b rfl,by change bias+p+14+4+14 = _; omega,rfl,rfl⟩

theorem eagerEntry {p pc slot : Nat} (i bias : Nat) (a : fits slot (pc+7))
    (b : fits p (pc+12)) :
    let bs := entry p pc slot i true
    bs.length = 16 ∧ target (bias+pc) bs 3 = bias+slot ∧ target (bias+pc) bs 8 = bias+p := by
  exact ⟨rfl,field bias a rfl,field bias b rfl⟩

theorem lazyEntry {p pc slot i : Nat} (bias : Nat) (a : fits slot (pc+7))
    (b : fits (p+32) (pc+12)) (c : fits (p+18) (pc+17)) (d : fits p (pc+27))
    (small : i < 2^31) :
    let bs := entry p pc slot i false
    bs.length = 32 ∧ target (bias+pc) bs 3 = bias+slot ∧
      target (bias+pc) bs 8 = bias+(p+32) ∧ target (bias+pc) bs 13 = bias+(p+18) ∧
      (bs.drop 17).head? = some 104 ∧ operand bs 18 = i ∧ target (bias+pc) bs 23 = bias+p := by
  exact ⟨rfl,field bias a rfl,field bias b rfl,field bias c rfl,rfl,
    little (by omega : i < 2^32),field bias d rfl⟩

/-- The call pushes a return address. The tail replaces it with r11 before ret. -/
def finish (r11 : Nat) (stk : List Nat) (code : List Nat) : Option (Nat × List Nat) :=
  match code,stk with
  | 76::137::28::36::195::_, _::xs => some (r11,xs)
  | _,_ => none

theorem tail (r11 returnPC : Nat) (stk : List Nat) :
    finish r11 (returnPC::stk) tail64 = some (r11,stk) := rfl


/-- On a matching thunk destination, execute the call and tail. The lazy
landing pad pushes its immediate before entering the shared PLT header. -/
def dispatch (h e : List Nat) (p pc : Nat) (now : Bool)
    (mem : Nat → Nat) (stk : List Nat) : Option (Nat × List Nat) := do
  let dest := mem (target pc e 3)
  if now then
    guard (target pc e 8 == p && target p h 1 == p+16)
    finish dest ((p+5)::stk) (h.drop 16)
  else
    guard (target pc e 8 == p+32)
    let (addr,xs) ← finish dest ((pc+12)::stk) (h.drop 32)
    if addr != pc+17 then return (addr,xs)
    guard (target pc e 23 == p && target p h 14 == p+32)
    let stack := mem (target p h 2) :: operand e 18 :: xs
    finish (mem (target p h 9)) ((p+18)::stack) (h.drop 32)

theorem eager {p pc slot : Nat} (i bias g : Nat) (a : fits slot (pc+7))
    (b : fits p (pc+12)) (mem : Nat → Nat) (stk : List Nat) :
    dispatch (headCode p g true) (entry p pc slot i true) (bias+p) (bias+pc) true mem stk =
      some (mem (bias+slot),stk) := by
  obtain ⟨_,jump,_,code⟩ := eagerHeader p g bias
  obtain ⟨_,load,branch⟩ := eagerEntry i bias a b
  simp [dispatch,load,jump,code,branch,tail,guard]

theorem lazyCall {p pc slot i g : Nat} (bias : Nat) (a : fits slot (pc+7))
    (b : fits (p+32) (pc+12)) (c : fits (p+18) (pc+17)) (d : fits p (pc+27))
    (small : i < 2^31) (u : fits (g+8) (p+6)) (v : fits (g+16) (p+13))
    (mem : Nat → Nat) (stk : List Nat) :
    dispatch (headCode p g false) (entry p pc slot i false) (bias+p) (bias+pc) false mem stk =
      if mem (bias+slot) = bias+pc+17 then
        some (mem (bias+(g+16)),mem (bias+(g+8)) :: i :: stk)
      else some (mem (bias+slot),stk) := by
  obtain ⟨_,link,resolver,jump,_,code⟩ := lazyHeader bias u v
  obtain ⟨_,load,branch,_,_,index,back⟩ := lazyEntry bias a b c d small
  rw [← Nat.add_assoc] at branch
  by_cases eq : mem (bias+slot) = bias+pc+17 <;>
    simp [dispatch,load,branch,link,resolver,jump,code,back,index,tail,guard,eq]

def invoke (code : List Nat) (pc rax : Nat) (mem : Nat → Nat) (stk : List Nat) :=
  (mem (target pc code 12),rax,mem (target pc code 6)::stk)

theorem descriptorCall {p g slot : Nat} (bias rax : Nat) (a : fits (g+8) (p+10))
    (b : fits slot (p+16)) (mem : Nat → Nat) (stk : List Nat) :
    invoke (descriptor p g slot) (bias+p) rax mem stk =
      (mem (bias+slot),rax,mem (bias+(g+8))::stk) := by
  obtain ⟨_,link,jump⟩ := descriptorTargets bias a b
  simp [invoke,link,jump]

end Relr.Dynamic.PltExtra
