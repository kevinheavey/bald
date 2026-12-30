import PltWritten
import RelaxMeans

/-! Changed instructions of a section that the file has byte by byte (`Code`), for the claim about whole links. Each used the word in the GOT, and does without it now
([RelaxMeans]). Code at the instruction is enough: the field and all that `RelaxMeans` asks of the bytes follow. -/
namespace GotChanged
open SystemLink SystemLink.Meaning SystemLink.Stages FieldMeans RelaxMeans
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {fit : Fit}

theorem byte_at {a : Nat} {l : List Nat} (h : Code c a l) {k v : Nat} (is : l[k]? = some v) : c.number (a+k) 1 = some v := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp is
  rw [h.number k 1 (by decide) (by omega),List.take_one,List.head?_drop,List.getElem?_eq_getElem lt,is]
  simp [Relr.value]

theorem still_at {a : Nat} {l : List Nat} (h : Code c a l) (k n : Nat) (some_ : 0 < n) (fits : k+n ≤ l.length) : c.file.still (a+k) n = true := by
  have := h.fixed k n some_ fits
  unfold Case.constant at this
  simp only [Bool.and_eq_true] at this
  exact this.2

theorem word_small (y : Int) : CoreLink.Patch.word 4 y < 2^32 := by unfold CoreLink.Patch.word; omega

/-- The field of an instruction. -/
theorem holds_at {a : Nat} {l : List Nat} (h : Code c a l) {k : Nat} {y : Int} (fits : k+4 ≤ l.length) (is : (l.drop k).take 4 = four (CoreLink.Patch.word 4 y)) :
    Holds c (a+k) 4 y where
  number := by rw [h.number k 4 (by decide) fits,is,value_four (word_small y)]
  still := still_at h k 4 (by decide) fits

theorem length_four (n : Nat) : (four n).length = 4 := rfl

/-- **A load that became `lea`.** -/
theorem lea {y : Int} {m : Nat} (code : r.code = 41 ∨ r.code = 42 ∨ r.code = 43) (loads : Loads d r 0x8b m) (is : Code c (base+r.offset-2) ([0x8d,m]++four (CoreLink.Patch.word 4 y)))
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31)
    (moves : c.immobile (c.link.key file r.symbol) = false) (ok : c.stands (c.link.key file r.symbol) S 0 true = true) :
    c.field base file d r (rule fit) = some (r.offset-2,6) := by
  have far := loads.far
  refine RelaxMeans.lea code loads ⟨?_,?_⟩ small same low high ?_ moves ok
  · exact byte_at is (k := 0) rfl
  · have := byte_at is (k := 1) rfl
    unfold Is; rwa [show base+r.offset-1 = base+r.offset-2+1 by omega]
  · have := holds_at is (k := 2) (y := y) (by simp [length_four]) rfl
    rwa [show base+r.offset-2+2 = base+r.offset by omega] at this

/-- The bytes before a legacy field that would make it part of a store of AVX-512, whose last bytes look like a load. -/
def Store (d : Contribution) (r : Reloc) : Prop :=
  Relr.Elf.bytes d.data (r.offset-6) = 0x62 ∧ Relr.Elf.bytes d.data (r.offset-5) % 16 = 2 ∧ Relr.Elf.bytes d.data (r.offset-4) % 128 = 0x7d

/-- **The same for a relocation of the old kind.** The claim accepts it behind a REX prefix with W only, as the assembler promises nothing. -/
theorem lea_legacy {y : Int} {m p : Nat} (code : r.code = 9) (wide : Was d r 3 p ∧ p/8 = 9) (no : ¬Store d r) (loads : Loads d r 0x8b m)
    (is : Code c (base+r.offset-2) ([0x8d,m]++four (CoreLink.Patch.word 4 y)))
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31)
    (moves : c.immobile (c.link.key file r.symbol) = false) (ok : c.stands (c.link.key file r.symbol) S 0 true = true) :
    c.field base file d r (rule fit) = some (r.offset-2,6) := by
  obtain ⟨far,addend,⟨w2,w1⟩,form⟩ := loads
  have back := target_back small same
  have read := signed_back (w := 4) (by omega) (x := y) low high
  have n2 : c.number (base+r.offset-2) 1 = some 0x8d := byte_at is (k := 0) rfl
  have n1 := byte_at is (k := 1) rfl
  have there := holds_at is (k := 2) (y := y) (by simp [length_four]) rfl
  rw [show base+r.offset-2+2 = base+r.offset by omega] at there
  rw [show base+r.offset-2+1 = base+r.offset-1 by omega] at n1
  obtain ⟨w3,wide⟩ := wide
  unfold Was at w3 w2 w1
  have calm : (Relr.Elf.bytes d.data (r.offset-6) == 0x62 && Relr.Elf.bytes d.data (r.offset-5) % 16 == 2 && Relr.Elf.bytes d.data (r.offset-4) % 128 == 0x7d) = false := by
    rw [Bool.eq_false_iff]
    simpa only [Store,Bool.and_eq_true,beq_iff_eq,ne_eq,and_assoc] using no
  unfold Case.field
  simp only [rule,Rule.whole,there.number,there.still,bind,Option.bind_some,read,back,Bool.true_and,w2,w1,n2,n1,Option.getD_some,form,moves,Bool.not_false,ok,calm]
  simp [code,addend,far,w3,wide]

/-- **A call that became a direct one**, behind the prefix. -/
theorem call {y : Int} (code : r.code = 9 ∨ r.code = 41) (far : 2 ≤ r.offset) (addend : r.addend = -4) (was : Was d r 2 0xff ∧ Was d r 1 0x15)
    (is : Code c (base+r.offset-2) ([0x67,0xe8]++four (CoreLink.Patch.word 4 y)))
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31)
    (ok : c.reaches (c.link.key file r.symbol) S = true) : c.field base file d r (rule fit) = some (r.offset-2,6) := by
  refine RelaxMeans.call code far addend was ⟨?_,?_⟩ small same low high ?_ ok
  · exact byte_at is (k := 0) rfl
  · have := byte_at is (k := 1) rfl
    unfold Is; rwa [show base+r.offset-1 = base+r.offset-2+1 by omega]
  · have := holds_at is (k := 2) (y := y) (by simp [length_four]) rfl
    rwa [show base+r.offset-2+2 = base+r.offset by omega] at this

/-- **A jump that became a direct one**, with a `nop` behind it. `y` is the distance from the old field, so the new one has one more. -/
theorem jump {y : Int} (code : r.code = 9 ∨ r.code = 41) (far : 2 ≤ r.offset) (addend : r.addend = -4) (was : Was d r 2 0xff ∧ Was d r 1 0x25)
    (is : Code c (base+r.offset-2) ([0xe9]++four (CoreLink.Patch.word 4 (y+1))++[0x90]))
    (small : S < 2^64) (same : y % 2^64 = ((S : Int)+r.addend-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y+1) (high : y+1 < 2^31)
    (ok : c.reaches (c.link.key file r.symbol) S = true) : c.field base file d r (rule fit) = some (r.offset-2,6) := by
  have length : ([0xe9]++four (CoreLink.Patch.word 4 (y+1))++[0x90]).length = 6 := rfl
  have field := is.number 2 4 (by decide) (by omega)
  rw [show base+r.offset-2+2 = base+r.offset by omega] at field
  refine RelaxMeans.jump code far addend was (byte_at is (k := 0) rfl) ?_ field ?_ (S := S) ?_ ok
  · have := is.has 5 [0x90] (by decide) (by simp [four])
    rw [show base+r.offset+3 = base+r.offset-2+5 by omega,this]; rfl
  · exact still_at is 0 6 (by decide) (by omega)
  · have there := (holds_at is (k := 1) (y := y+1) (by omega) rfl).number
    rw [show base+r.offset-2+1 = base+r.offset-1 by omega] at there
    unfold Case.leads Case.displacement
    rw [there,Option.map_some,signed_back (w := 4) (by omega) low high,Option.map_some]
    congr 1
    omega

/-- **An operand that became a number**, for an instruction without a prefix that changes. -/
theorem number {y : Int} {op m op' m' : Nat} (code : r.code = 41) (loads : Loads d r op m) (form : immediate op m = some (op',m'))
    (is : Code c (base+r.offset-2) ([op',m']++four (CoreLink.Patch.word 4 y))) (same : y % 2^64 = S) (low : -2^31 ≤ y) (high : y < 2^31)
    (stays : c.view.kind = 2 ∨ c.immobile (c.link.key file r.symbol) = true) (ok : c.stands (c.link.key file r.symbol) S 0 true = true) :
    c.field base file d r (rule fit) = some (r.offset-2,6) := by
  have far := loads.far
  have := RelaxMeans.number (c := c) (base := base) (file := file) (fit := fit) (p := 0) (.inl code) loads form ⟨byte_at is (k := 0) rfl,?_⟩ same low high ?_ stays ok
  · rwa [ite_eq_left code] at this
  · have := byte_at is (k := 1) rfl
    unfold Is; rwa [show base+r.offset-1 = base+r.offset-2+1 by omega]
  · have := holds_at is (k := 2) (y := y) (by simp [length_four]) rfl
    rwa [show base+r.offset-2+2 = base+r.offset by omega] at this

/-- **The same behind a prefix** (REX or REX2) with a bit of the register, `p` before. -/
theorem number_prefixed {y : Int} {op m op' m' p : Nat} (code : r.code = 42 ∨ r.code = 43) (far : 3 ≤ r.offset) (was : Was d r 3 p) (loads : Loads d r op m)
    (form : immediate op m = some (op',m')) (is : Code c (base+r.offset-3) ([moved r.code p,op',m']++four (CoreLink.Patch.word 4 y)))
    (same : y % 2^64 = S) (low : -2^31 ≤ y) (high : y < 2^31) (stays : c.view.kind = 2 ∨ c.immobile (c.link.key file r.symbol) = true)
    (ok : c.stands (c.link.key file r.symbol) S 0 true = true) : c.field base file d r (rule fit) = some (r.offset-3,7) := by
  have := RelaxMeans.number (c := c) (base := base) (file := file) (fit := fit) (.inr ⟨code,far,was,byte_at is (k := 0) rfl⟩) loads form ⟨?_,?_⟩ same low high ?_ stays ok
  · rwa [ite_eq_right (by omega)] at this
  · have := byte_at is (k := 1) rfl
    unfold Is; rwa [show base+r.offset-2 = base+r.offset-3+1 by omega]
  · have := byte_at is (k := 2) rfl
    unfold Is; rwa [show base+r.offset-1 = base+r.offset-3+2 by omega]
  · have := holds_at is (k := 3) (y := y) (by simp [length_four]) rfl
    rwa [show base+r.offset-3+3 = base+r.offset by omega] at this

#print axioms number
#print axioms number_prefixed
#print axioms lea
#print axioms lea_legacy
#print axioms call
#print axioms jump
end GotChanged
