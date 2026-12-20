import DynAbi

/-! Big-endian PLT entries which are not ordinary pointer relocations. -/
namespace Relr.Dynamic.Special

open Store

abbrev modulus : Nat := 0x10000000000000000

def put (p w x : Nat) := Write.mk p (order true (octets w (x % (256^w))))

/-- Publish the first word last, as in the ELFv1 descriptor copy and
the multi-instruction SPARC fixups. -/
def writes (p w : Nat) : List Nat → List Write
  | [] => []
  | x :: xs => writes (p+w) w xs ++ [put p w x]

def fetch (m : File) (p w : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => value (order true (read m p w)) :: fetch m (p+w) w n

private theorem fetch_above (m : File) (p w x q n : Nat) (h : p+w ≤ q) :
    fetch (applyWrite m (put p w x)) q w n = fetch m q w n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    simp only [fetch, ih (q+w) (by omega), read_disjoint m (put p w x) q w
      (Or.inl (by simpa [put] using h))]

theorem publish (m : File) (p w : Nat) (xs : List Nat) :
    fetch (queue m (writes p w xs)) p w xs.length = xs.map (· % (256^w)) := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [writes, queue_append, queue_cons, queue_nil, List.length_cons, fetch,
      fetch_above _ p w x (p+w) _ (by omega), ih, List.map_cons]
    exact congrArg (· :: xs.map (· % (256^w))) (read_word _ _ _ _ true
      (Nat.mod_lt x (Nat.pow_pos (by decide))))

theorem preserve (m : File) (p w : Nat) (xs : List Nat) (q : Nat)
    (h : q < p ∨ p + xs.length*w ≤ q) : queue m (writes p w xs) q = m q := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul] at h
    rw [writes, queue_append, queue_cons, queue_nil, unchanged _ _ q
      (by simp only [put, word_size]; omega), ih _ (by omega)]

private theorem offsets (p w : Nat) (xs : List Nat) (a : Write) (h : a ∈ writes p w xs) :
    p ≤ a.offset := by
  induction xs generalizing p with
  | nil => simp [writes] at h
  | cons x xs ih =>
    rw [writes, List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · exact Nat.le_trans (Nat.le_add_right p w) (ih _ h)
    · exact Nat.le_refl p

/-- The first word still contains its original bytes after *every*
proper prefix of the ordered stores, including in a live PLT entry. -/
theorem first_last (m : File) (p w x : Nat) (xs : List Nat) (n : Nat)
    (h : n < (writes p w (x::xs)).length) :
    read (queue m ((writes p w (x::xs)).take n)) p w = read m p w := by
  rw [writes, List.length_append, List.length_singleton] at h
  rw [writes, List.take_append_of_le_length (by omega)]
  apply read_frame
  intro a ha
  exact Or.inr (offsets (p+w) w xs a (List.mem_of_mem_take ha))

/-- A foreign descriptor may belong to an as yet unrelocated DSO.
Supply its bias only in that case. Zero covers the null IFUNC result
and unresolved weak reference. -/
def descriptor (m : File) (addr adjustment : Nat) : List Nat :=
  if addr = 0 then [0,0,0]
  else (fetch m addr 8 3).map (· + adjustment)

def ppc (m : File) (site addr adjustment : Nat) :=
  queue m (writes site 8 (descriptor m addr adjustment))

theorem descriptor_exact (m : File) (site addr adjustment : Nat) :
    fetch (ppc m site addr adjustment) site 8 3 =
      (if addr = 0 then [0,0,0]
       else (fetch m addr 8 3).map (fun x => (x + adjustment) % modulus)) ∧
    ∀ q, q < site ∨ site + 24 ≤ q → ppc m site addr adjustment q = m q := by
  have len : (descriptor m addr adjustment).length = 3 := by
    unfold descriptor
    split <;> simp [fetch]
  constructor
  · have h := publish m site 8 (descriptor m addr adjustment)
    rw [len] at h
    rw [ppc, h]
    unfold descriptor
    split <;> rfl
  · intro q h
    apply preserve
    rw [len]
    exact h

/-- The large SPARC stub saves the call PC and adds the bound word to it.
Its signed RELA addend is the negated *link-time* call PC. -/
def high (m : File) (site target bias addend : Nat) :=
  queue m (writes site 8 [target + addend + modulus - bias])

theorem high_exact (m : File) (site target bias call : Nat)
    (hb : bias < modulus) (ht : target < modulus) (hc : call < modulus) :
    let out := high m site target bias (modulus - call)
    (bias + call + value (order true (read out site 8))) % modulus = target ∧
    ∀ q, q < site ∨ site + 8 ≤ q → out q = m q := by
  dsimp only [high]
  constructor
  · have hw := publish m site 8 [target + (modulus - call) + modulus - bias]
    simp only [List.length_cons, List.length_nil, fetch, List.map_cons,
      List.map_nil, List.cons.injEq, and_true] at hw
    rw [hw]
    change (bias + call + (target + (modulus - call) + modulus - bias) % modulus) %
      modulus = target
    unfold modulus at *
    omega
  · intro q h
    exact preserve _ _ _ _ q h

/-- Two’s complement 64-bit byte distance from the entry, including wrap. -/
def disp (p s : Nat) := (s + modulus - p) % modulus

/-- The jump instruction's PC differs from the entry in the CALL case.
A live (lazy) entry retains its first SETHI except for a single branch. -/
def patch (site target : Nat) (live : Bool) : Nat × List Nat :=
  let p := if live then site+4 else site
  let d := disp site target
  let delta := target + 0x100000000 - (p+4)
  let hi := target / 0x100000000
  let lo := target % 0x100000000
  if d < 0x100000 ∨ modulus - 0x100000 ≤ d then
    (site,[0x30480000 + d / 4 % 0x80000])
  else if d < 0x800000 ∨ modulus - 0x800000 ≤ d then
    (site,[0x30800000 + d / 4 % 0x400000])
  else if hi = 0 then
    (p,[0x03000000 + target / 1024, 0x81c06000 + target % 1024])
  else if 0x80000000 < delta ∧ delta < 0x180000000 then
    (p,[0x8210000f,0x40000000 + delta % 0x100000000 / 4,0x9e100001])
  else if hi % 1024 = 0 then
    (p,[0x03000000 + hi / 1024,0x0b000000 + lo / 1024,0x83287020,
        0x8a116000 + lo % 1024,0x81c04005])
  else
    (p,[0x03000000 + hi / 1024,0x0b000000 + lo / 1024,0x82106000 + hi % 1024,
        0x8a116000 + lo % 1024,0x83287020,0x81c04005])

/-- Decode the signed word displacement of a branch or CALL. -/
def relative (pc field sign : Nat) :=
  (pc + modulus + 4 * field - (if field < sign then 0 else 8*sign)) % modulus

/-- A small unbound slot reaches PLT1 even at the final site before
the distance crosses the signed 19-bit word displacement limit. -/
theorem resolver_reach (base i : Nat) (room : base+0x100000 ≤ modulus) (small : i < 32764) :
    let entry := base+(i+4)*32
    let branch := 0x30680000 + (0x80000-(entry+4-(base+32))/4)
    branch / 0x80000 = 0x30680000 / 0x80000 ∧
      relative (entry+4) (branch % 0x80000) 0x40000 = base+32 := by
  dsimp only [relative,modulus] at *
  split <;> omega

/-- The data word of every large entry is in bounds after its six
instructions. The positive displacement from CALL fits signed LDX
simm13, including for a shortened final group. -/
theorem indirect_reach (base i n : Nat) (large : 32764 ≤ i) (inside : i < n) :
    let block := (i-32764)/160
    let within := (i-32764)%160
    let start := base + 0x100000 + block*5120
    let count := min 160 (n-32764-block*160)
    let call := start+within*24+4
    let slot := start+count*24+within*8
    call+20 ≤ slot ∧ slot-call < 4096 ∧ slot+8 ≤ base+(n+4)*32 := by
  dsimp only
  omega

/-- Decode exactly the generated control transfers. In the CALL form
the MOV pair saves and restores the caller's %o7 in the delay slot. -/
def transfer (pc : Nat) : List Nat → Option Nat
  | [b] =>
    if 0x30480000 ≤ b ∧ b < 0x30500000 then some (relative pc (b % 0x80000) 0x40000)
    else if 0x30800000 ≤ b ∧ b < 0x30c00000 then some (relative pc (b % 0x400000) 0x200000)
    else none
  | [a,b] =>
    if a / 0x400000 = 12 ∧ b / 1024 = 0x81c06000 / 1024 then
      some (a % 0x400000 * 1024 + b % 1024)
    else none
  | [a,b,c] =>
    if a = 0x8210000f ∧ b / 0x40000000 = 1 ∧ c = 0x9e100001 then
      some (relative (pc+4) (b % 0x40000000) 0x20000000)
    else none
  | [a,b,c,d,e] =>
    if a / 0x400000 = 12 ∧ b / 0x400000 = 44 ∧ c = 0x83287020 ∧
        d / 1024 = 0x8a116000 / 1024 ∧ e = 0x81c04005 then
      some (a % 0x400000 * 0x40000000000 + b % 0x400000 * 1024 + d % 1024)
    else none
  | [a,b,c,d,e,f] =>
    if a / 0x400000 = 12 ∧ b / 0x400000 = 44 ∧ c / 1024 = 0x82106000 / 1024 ∧
        d / 1024 = 0x8a116000 / 1024 ∧ e = 0x83287020 ∧ f = 0x81c04005 then
      some ((a % 0x400000 * 1024 + c % 1024) * 0x100000000 +
        b % 0x400000 * 1024 + d % 1024)
    else none
  | _ => none

/-- Bounds and decoded target of the instruction sequence. -/
def CorrectPatch (site target : Nat) (r : Nat × List Nat) : Prop :=
  site ≤ r.1 ∧ r.1 + r.2.length * 4 ≤ site + 28 ∧
    (∀ x ∈ r.2, x < 0x100000000) ∧ transfer r.1 r.2 = some target

private theorem patchCases {site target : Nat} {q : Prop} [Decidable q]
    {yes no : Nat × List Nat} (left : q → CorrectPatch site target yes)
    (right : ¬q → CorrectPatch site target no) :
    CorrectPatch site target (if q then yes else no) := by
  split
  · exact left ‹_›
  · exact right ‹_›

private theorem transfer_if {q : Prop} [Decidable q] (x y : Option Nat) (t : Nat) :
    (if q then x else y) = some t ↔ (q → x = some t) ∧ (¬q → y = some t) := by
  by_cases h : q <;> simp [h]

private theorem relative_eq (pc field sign t : Nat) :
    relative pc field sign = t ↔
      (field < sign → (pc + modulus + 4 * field) % modulus = t) ∧
      (¬field < sign → (pc + modulus + 4 * field - 8*sign) % modulus = t) := by
  unfold relative
  by_cases h : field < sign <;> simp [h]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem patch_exact (site target : Nat) (live : Bool) (h : target < modulus)
    (hs : site+32 ≤ modulus) (hp : site % 4 = 0) (ht : target % 4 = 0) :
    CorrectPatch site target (patch site target live) := by
  let p := if live then site+4 else site
  have place : p = site ∨ p = site + 4 := by dsimp only [p]; split <;> simp
  have align : p % 4 = 0 := by omega
  have range : site ≤ p ∧ p ≤ site + 4 := by omega
  clear place
  simp +instances only [patch, disp, modulus] at *
  change (if live = true then site+4 else site) % 4 = 0 at align
  change site ≤ (if live = true then site+4 else site) ∧ (if live = true then site+4 else site) ≤ site+4 at range
  generalize (if live = true then site+4 else site) = start at *
  clear p
  iterate 5
    apply patchCases <;> intro
    rotate_left
  all_goals
    simp +instances only [CorrectPatch, List.length_cons, List.length_nil, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, transfer, relative_eq, modulus, and_true, true_and,
      transfer_if, Option.some.injEq, reduceCtorEq]
  all_goals omega

def small (m : File) (site target : Nat) (live : Bool) : File :=
  let r := patch site target live
  queue m (writes r.1 4 r.2)

theorem small_exact (m : File) (site target : Nat) (live : Bool) (h : target < modulus)
    (hs : site+32 ≤ modulus) (hp : site % 4 = 0) (ht : target % 4 = 0) :
    let r := patch site target live
    let out := small m site target live
    transfer r.1 (fetch out r.1 4 r.2.length) = some target ∧
    ∀ q, q < site ∨ site + 28 ≤ q → out q = m q := by
  have prop := patch_exact site target live h hs hp ht
  dsimp only [small]
  generalize patch site target live = z at *
  obtain ⟨lo,hi,fit,correct⟩ := prop
  constructor
  · rw [publish, List.map_congr_left (f := fun x => x % (256^4)) (g := id) (fun x hx => Nat.mod_eq_of_lt (fit x hx)),
        List.map_id]
    exact correct
  · intro q hout
    apply preserve
    omega

end Relr.Dynamic.Special
