import WasmLinkMeaningModule

/-! Reading back the code of functions that a linker writes: `ops?` gives the instructions whose bytes were written. -/
namespace WasmLink.Meaning
open CoreLink

theorem toList_data (b : ByteArray) : b.toList = b.data.toList := by
  have loop : ∀ n i (r : List UInt8), b.size-i = n → ByteArray.toList.loop b i r = r.reverse ++ b.data.toList.drop i := by
    intro n
    induction n with
    | zero =>
      intro i r h
      unfold ByteArray.toList.loop
      rw [ite_eq_right (by omega), List.drop_eq_nil_of_le (by simp; omega), List.append_nil]
    | succ n ih =>
      intro i r h
      have hi : i < b.data.toList.length := by simp; omega
      unfold ByteArray.toList.loop
      rw [ite_eq_left (by omega), ih _ _ (by omega), List.drop_eq_getElem_cons hi, List.reverse_cons, List.append_assoc]
      congr 2
      simp only [List.singleton_append, List.cons.injEq, and_true, Array.getElem_toList]
      change b.data[i]! = _
      exact getElem!_pos ..
  exact (loop _ 0 [] rfl).trans (by simp)

/-- An unsigned number in as few bytes as possible. -/
def numberBytes (n : Nat) : Bytes := (putUnsigned n).data.toList

theorem numberBytes_eq (n : Nat) : numberBytes n = if n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n%128+128)::numberBytes (n/128) := by
  unfold numberBytes
  rw [putUnsigned]
  split <;> simp [single]

theorem uleb_number : ∀ {k n : Nat} {rest : Bytes}, n < 128^(k+1) → uleb (k+1) (numberBytes n++rest) = some (n, rest)
  | k, n, rest, h => by
    rw [numberBytes_eq]
    split
    · rename_i small
      have : (UInt8.ofNat n).toNat = n := by simp; omega
      simp only [List.cons_append, List.nil_append, uleb, this, small, ite_true]
    · rename_i large
      have byte : (UInt8.ofNat (n%128+128)).toNat = n%128+128 := by simp; omega
      cases k with
      | zero => simp at h; omega
      | succ k =>
        have := uleb_number (k := k) (n := n/128) (rest := rest) (by rw [Nat.pow_succ] at h; omega)
        rw [List.cons_append, uleb, byte, ite_eq_right (by omega), this]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

/-- A signed number in as few bytes as possible. -/
def signedBytes (n : Int) : Bytes := (putSigned n).data.toList

theorem signedBytes_eq (n : Int) : signedBytes n = if -64 ≤ n ∧ n < 64 then [UInt8.ofNat (n%128).toNat] else
    UInt8.ofNat ((n%128).toNat+128)::signedBytes (n/128) := by
  unfold signedBytes
  rw [putSigned]
  split <;> simp [single]

theorem sleb_signed : ∀ {k : Nat} {n : Int} {rest : Bytes}, -64*128^k ≤ n → n < 64*128^k → sleb (k+1) (signedBytes n++rest) = some (n, rest)
  | k, n, rest, low, high => by
    rw [signedBytes_eq]
    split
    · rename_i small
      have e : (UInt8.ofNat (n%128).toNat).toNat = (n%128).toNat := by simp; omega
      simp only [List.cons_append, List.nil_append, sleb, e]
      split
      · simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
      · rw [ite_eq_left (by omega)]
        simp only [Option.some.injEq, Prod.mk.injEq, and_true]; omega
    · rename_i large
      have e : (UInt8.ofNat ((n%128).toNat+128)).toNat = (n%128).toNat+128 := by simp; omega
      cases k with
      | zero => simp at low high; omega
      | succ k =>
        rw [Int.pow_succ] at low high
        have := sleb_signed (k := k) (n := n/128) (rest := rest) (by omega) (by omega)
        rw [List.cons_append, sleb, e, ite_eq_right (by omega), ite_eq_right (by omega), this]
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        omega

/-- What `Op.const` calls a number of 32 or 64 bits, signed or not. -/
def residue (wide : Bool) (n : Int) : Nat := (n % 2^(if wide then 64 else 32)).toNat

/-- The bytes of an instruction. Compilers and linkers differ in the hint about alignment. -/
inductive Writes : Op → Bytes → Prop
  | unreachable : Writes .unreachable [0x00]
  | block : Writes .block [0x02, 0x40]
  | «end» : Writes .«end» [0x0b]
  | br : n < 2^32 → Writes (.br n) (0x0c::numberBytes n)
  | brTable : depths.length < 2^32 → (∀ d ∈ depths, d < 2^32) → last < 2^32 →
      Writes (.brTable depths last) (0x0e::(numberBytes depths.length++depths.flatMap numberBytes++numberBytes last))
  | call : n < 2^32 → Writes (.call n) (0x10::numberBytes n)
  | drop : Writes .drop [0x1a]
  | localGet : n < 2^32 → Writes (.localGet n) (0x20::numberBytes n)
  | localSet : n < 2^32 → Writes (.localSet n) (0x21::numberBytes n)
  | localTee : n < 2^32 → Writes (.localTee n) (0x22::numberBytes n)
  | globalGet : n < 2^32 → Writes (.globalGet n) (0x23::numberBytes n)
  | globalSet : n < 2^32 → Writes (.globalSet n) (0x24::numberBytes n)
  | store : align < 64 → offset < 2^64 → Writes (.store wide offset) ((if wide then 0x37 else 0x36)::(numberBytes align++numberBytes offset))
  | const : -2^((if wide then 64 else 32)-1) ≤ n → n < 2^((if wide then 64 else 32)-1) →
      Writes (.const wide (residue wide n)) ((if wide then 0x42 else 0x41)::signedBytes n)
  | add : Writes (.add wide) [if wide then 0x7c else 0x6a]
  | copy : n < 2^32 → Writes (.copy n) (0xfc::8::(numberBytes n++[0]))
  | dropData : n < 2^32 → Writes (.dropData n) (0xfc::9::numberBytes n)
  | fill : Writes .fill [0xfc, 11, 0]
  | notify : Writes .notify [0xfe, 0x00, 2, 0]
  | wait : Writes .wait [0xfe, 0x01, 2, 0]
  | mark : Writes .mark [0xfe, 0x17, 2, 0]
  | exchange : Writes .exchange [0xfe, 0x48, 2, 0]

theorem uleb_index {n : Nat} {rest : Bytes} (h : n < 2^32) : uleb 5 (numberBytes n++rest) = some (n, rest) := uleb_number (by omega)

theorem ulebs_numbers : ∀ {ns : List Nat} {rest : Bytes}, (∀ n ∈ ns, n < 2^32) → ulebs ns.length (ns.flatMap numberBytes++rest) = some (ns, rest)
  | [], rest, _ => rfl
  | n::ns, rest, h => by
    simp only [List.length_cons, ulebs, List.flatMap_cons, List.append_assoc]
    rw [uleb_index (h n List.mem_cons_self)]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [ulebs_numbers fun m h' => h m (List.mem_cons_of_mem _ h')]
    rfl

theorem Writes.reads {o : Op} {b rest : Bytes} (h : Writes o b) : op? (b++rest) = some (o, rest) := by
  cases h with
  | unreachable | block | «end» | drop | fill | notify | wait | mark | exchange => rfl
  | br h | call h | localGet h | localSet h | localTee h | globalGet h | globalSet h | dropData h =>
    simp only [List.cons_append, op?, uleb_index h, Option.map_some]
  | brTable few small last =>
    simp only [List.cons_append, op?, List.append_assoc, uleb_index few, Option.bind_eq_bind, Option.bind_some,
      ulebs_numbers small, uleb_index last, Option.pure_def]
  | store a o =>
    have : ∀ {align offset : Nat}, align < 64 → offset < 2^64 → memoryOffset (numberBytes align++numberBytes offset++rest) = some (offset, rest) := by
      intro align offset a o
      simp only [memoryOffset, List.append_assoc, uleb_index (show align < 2^32 by omega), Option.bind_some, a, ite_true]
      exact uleb_number (by omega)
    rename_i wide
    cases wide <;> simp only [List.cons_append, ite_true, Bool.false_eq_true, ite_false, op?, this a o, Option.map_some]
  | const low high =>
    rename_i wide n
    cases wide <;> simp only [ite_true, Bool.false_eq_true, ite_false] at low high ⊢ <;>
      simp only [List.cons_append, op?, Format.read]
    · rw [show (32+6)/7 = 4+1 from rfl, sleb_signed (by omega) (by omega)]
      simp only [Option.bind_some, low, high, and_self, ite_true, Option.map_some]
      rfl
    · rw [show (64+6)/7 = 9+1 from rfl, sleb_signed (by omega) (by omega)]
      simp only [Option.bind_some, low, high, and_self, ite_true, Option.map_some]
      rfl
  | add => rename_i wide; cases wide <;> rfl
  | copy h =>
    simp only [List.cons_append, op?, List.append_assoc, uleb_index h, Option.bind_some, List.nil_append]

theorem Writes.some {o b} (h : Writes o b) : 0 < b.length := by cases h <;> simp

/-- A minimal number doesn't look like the padding that `instructions?` skips. -/
theorem signedBytes_short (n : Int) (rest tail : Bytes) : signedBytes n++rest ≠ 0x80::0x00::tail := by
  intro h
  rw [signedBytes_eq] at h
  split at h
  · have := congrArg UInt8.toNat (List.cons.inj h).1
    simp at this; omega
  · have first := congrArg UInt8.toNat (List.cons.inj h).1
    have next := (List.cons.inj h).2
    rw [signedBytes_eq] at next
    simp at first
    split at next <;>
    · have := congrArg UInt8.toNat (List.cons.inj next).1
      simp at this; omega

theorem Writes.step {o b} (h : Writes o b) {rest : Bytes} (more : rest ≠ []) {n done} :
    instructions?.go (n+1) (b++rest) done = instructions?.go n rest (o::done) := by
  have read := h.reads (rest := rest)
  have last : b++rest ≠ [0x0b] := by
    cases h <;> simp [more] <;> intro e <;> split at e <;> simp at e
  have nop : ∀ r, b++rest ≠ 0x01::r := by
    intro r
    cases h <;> simp <;> intro e <;> split at e <;> simp at e
  have padding : ∀ r, b++rest ≠ 0x41::0x80::0x00::0x1a::r := by
    intro r
    cases h <;> simp [signedBytes_short] <;> intro e <;> split at e <;> simp at e
  rw [instructions?.go.eq_def]
  split
  · exact absurd (by assumption) last
  · exact absurd (by assumption) (nop _)
  · exact absurd (by assumption) (padding _)
  · rename_i e _ _ _; cases e; simp only [read, Option.bind_some]
  · rename_i no _ _ _; exact (no n rfl).elim

/-- Bytes of instructions, one after the other. -/
inductive WritesAll : List Op → Bytes → Prop
  | nil : WritesAll [] []
  | cons : Writes o b → WritesAll os bs → WritesAll (o::os) (b++bs)

theorem WritesAll.append {os ps b c} (h : WritesAll os b) (k : WritesAll ps c) : WritesAll (os++ps) (b++c) := by
  induction h with
  | nil => exact k
  | cons h _ ih => rw [List.append_assoc]; exact .cons h ih

theorem WritesAll.one {o b} (h : Writes o b) : WritesAll [o] b := by simpa using WritesAll.cons h .nil

theorem WritesAll.go {os b} (h : WritesAll os b) : ∀ {fuel done}, b.length ≤ fuel →
    instructions?.go fuel (b++[0x0b]) done = some (done.reverse++os) := by
  induction h with
  | nil => intro fuel done _; cases fuel <;> simp [instructions?.go]
  | cons h _ ih =>
    intro fuel done room
    have := h.some
    rw [List.length_append] at room
    obtain ⟨fuel, rfl⟩ : ∃ f, fuel = f+1 := ⟨fuel-1, by omega⟩
    rw [List.append_assoc, h.step (by simp), ih (by omega)]
    simp

/-- **A function of a linker's own is read as the instructions that were written.** -/
theorem WritesAll.ops {os b} (h : WritesAll os b) : ops? (0::(b++[0x0b])) = some os := by
  simp only [ops?, instructions?]
  rw [h.go (by simp)]
  simp

/-- The number that a constant of 32 or 64 bits stands for. -/
def signedOf (wide : Bool) (n : Nat) : Int := if n < 2^((if wide then 64 else 32)-1) then n else (n : Int)-2^(if wide then 64 else 32)

/-- How Bald writes an instruction. Like wasm-ld, it says of every store that its address is a multiple of 4. -/
def Op.code : Op → Bytes
  | .unreachable => [0x00]
  | .block => [0x02, 0x40]
  | .«end» => [0x0b]
  | .br n => 0x0c::numberBytes n
  | .brTable depths last => 0x0e::(numberBytes depths.length++depths.flatMap numberBytes++numberBytes last)
  | .call n => 0x10::numberBytes n
  | .drop => [0x1a]
  | .localGet n => 0x20::numberBytes n
  | .localSet n => 0x21::numberBytes n
  | .localTee n => 0x22::numberBytes n
  | .globalGet n => 0x23::numberBytes n
  | .globalSet n => 0x24::numberBytes n
  | .store wide n => (if wide then 0x37 else 0x36)::(numberBytes 2++numberBytes n)
  | .const wide n => (if wide then 0x42 else 0x41)::signedBytes (signedOf wide n)
  | .add wide => [if wide then 0x7c else 0x6a]
  | .copy n => 0xfc::8::(numberBytes n++[0])
  | .dropData n => 0xfc::9::numberBytes n
  | .fill => [0xfc, 11, 0]
  | .notify => [0xfe, 0x00, 2, 0]
  | .wait => [0xfe, 0x01, 2, 0]
  | .mark => [0xfe, 0x17, 2, 0]
  | .exchange => [0xfe, 0x48, 2, 0]

/-- Whether the numbers of an instruction fit. -/
def Op.Fits : Op → Prop
  | .br n | .call n | .localGet n | .localSet n | .localTee n | .globalGet n | .globalSet n | .copy n | .dropData n => n < 2^32
  | .brTable depths last => depths.length < 2^32 ∧ (∀ d ∈ depths, d < 2^32) ∧ last < 2^32
  | .store _ n => n < 2^64
  | .const wide n => n < 2^(if wide then 64 else 32)
  | _ => True

theorem Op.Fits.writes {o : Op} (h : o.Fits) : Writes o o.code := by
  cases o with
  | unreachable => exact .unreachable
  | block => exact .block
  | «end» => exact .«end»
  | br => exact .br h
  | brTable => exact .brTable h.1 h.2.1 h.2.2
  | call => exact .call h
  | drop => exact .drop
  | localGet => exact .localGet h
  | localSet => exact .localSet h
  | localTee => exact .localTee h
  | globalGet => exact .globalGet h
  | globalSet => exact .globalSet h
  | store wide => exact .store (by decide) h
  | const wide n =>
    have h : n < 2^(if wide then 64 else 32) := h
    have back : residue wide (signedOf wide n) = n := by
      cases wide <;> simp only [residue, signedOf, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> split <;> omega
    have := Writes.const (wide := wide) (n := signedOf wide n)
      (by cases wide <;> simp only [signedOf, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> split <;> omega)
      (by cases wide <;> simp only [signedOf, ite_true, Bool.false_eq_true, ite_false] at h ⊢ <;> split <;> omega)
    rwa [back] at this
  | add => exact .add
  | copy => exact .copy h
  | dropData => exact .dropData h
  | fill => exact .fill
  | notify => exact .notify
  | wait => exact .wait
  | mark => exact .mark
  | exchange => exact .exchange

/-- **A function that Bald makes of some instructions is read as just these.** -/
theorem ops_code {os : List Op} (h : ∀ o ∈ os, o.Fits) : ops? (0::(os.flatMap Op.code++[0x0b])) = some os := by
  refine WritesAll.ops ?_
  induction os with
  | nil => exact .nil
  | cons o os ih => exact .cons (h o List.mem_cons_self).writes (ih fun p m => h p (List.mem_cons_of_mem _ m))

/-- The same for a function with one kind of local, as `code?` reads it. -/
theorem instructions_code {os : List Op} (h : ∀ o ∈ os, o.Fits) : instructions? (os.flatMap Op.code++[0x0b]) = some os := by
  have := ops_code h
  simpa only [ops?] using this

/-- A call to function `n` that drops `results` results. -/
def callOps (n results : Nat) : List Op := .call n::List.replicate results .drop

theorem callOps_fits {n results : Nat} (h : n < 2^32) : ∀ o ∈ callOps n results, o.Fits := by
  intro o m
  rcases List.mem_cons.mp m with rfl | m
  · exact h
  · rw [(List.mem_replicate.mp m).2]; trivial

end WasmLink.Meaning
