import FieldMeans

/-! Accesses to thread-local variables that a linker leaves as they are meet the claim about whole links (`Case.access`): the instruction leads to a word of the GOT that holds
what it is for (`Spots.holds`), or the field has the offset itself. -/
namespace ThreadMeans
open SystemLink SystemLink.Meaning FieldMeans
variable {c : Case} {base file S : Nat} {d : Contribution} {r : Reloc} {next : Option Reloc} {from_ : Option Nat}

/-- The `n` bytes before the field are as in the input. -/
def Kept (c : Case) (base : Nat) (d : Contribution) (r : Reloc) (n : Nat) : Prop :=
  n ≤ r.offset ∧ c.has (base+r.offset-n) (if r.offset-n+n ≤ d.size then (List.range n).map (fun i => Relr.Elf.bytes d.data (r.offset-n+i)) else []) = true

/-- An instruction that ends with the field leads to `S`. -/
theorem leads {y : Int} (small : S < 2^64) (same : y % 2^64 = ((S : Int)-4-(base+r.offset : Nat)) % 2^64) (low : -2^31 ≤ y) (high : y < 2^31)
    (holds : Holds c (base+r.offset) 4 y) : c.leads (base+r.offset) = some S := by
  unfold Case.leads Case.displacement
  rw [holds.number,Option.map_some,Option.map_some,signed_back (w := 4) (by omega) low high]
  refine congrArg some ?_
  omega

/-- **General dynamic**: the argument of `__tls_get_addr` is the address of a pair of words for the variable. -/
theorem general (code : r.code = 19) (kept : Kept c base d r 3) (still : c.file.still (base+r.offset) 4 = true) (to : c.leads (base+r.offset) = some S)
    (ok : c.general S (c.link.key file r.symbol) = true) : ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = none := by
  obtain ⟨far,same⟩ := kept
  rw [Nat.sub_add_cancel far] at same
  refine ⟨{change := (r.offset,4), ok := true},?_,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  simp [code,far,same,still,to,ok]

/-- **Local dynamic**: the argument is the address of the pair for this module. -/
theorem module (code : r.code = 20) (kept : Kept c base d r 3) (still : c.file.still (base+r.offset) 4 = true) (to : c.leads (base+r.offset) = some S)
    (ok : c.self S = true) (zero : c.view.word c.bytes (S+8) = some (.fixed 0)) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = none ∧ t.start = some c.block.1 := by
  obtain ⟨far,same⟩ := kept
  rw [Nat.sub_add_cancel far] at same
  refine ⟨{change := (r.offset,4), ok := true, start := some c.block.1},?_,rfl,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  simp [code,far,same,still,to,ok,zero]

/-- How many bytes of the instruction come before the field, in the forms that load the offset from the thread pointer. -/
def before : Nat → Nat
  | 22 => 3
  | 44 => 4
  | _ => 6

/-- **Initial exec**: the instruction loads the distance from the thread pointer. -/
theorem initial (code : r.code = 22 ∨ r.code = 44 ∨ r.code = 50) (kept : Kept c base d r (before r.code)) (still : c.file.still (base+r.offset) 4 = true)
    (to : c.leads (base+r.offset) = some S) (ok : c.initial S (c.link.key file r.symbol) (r.addend+4) = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = none := by
  obtain ⟨far,same⟩ := kept
  rw [Nat.sub_add_cancel far] at same
  refine ⟨{change := (r.offset,4), ok := true},?_,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  rcases code with code | code | code <;> rw [code] at far same <;> simp only [before] at far same <;> simp [code,far,same,still,to,ok]

/-- **Local exec**: the field has the distance from the thread pointer itself, in a program. -/
theorem local_ {y : Int} (code : r.code = 23) (program : c.shared = false) (low : -2^31 ≤ y) (high : y < 2^31) (holds : Holds c (base+r.offset) 4 y)
    (ok : c.owns (c.link.key file r.symbol) ((c.block.2 : Int)+y) r.addend = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = none := by
  refine ⟨{change := (r.offset,4), ok := true},?_,rfl,rfl,rfl,rfl⟩
  have there : c.displacement (base+r.offset) 4 = some y := by
    unfold Case.displacement
    rw [holds.number,Option.map_some,signed_back (w := 4) (by omega) low high]
  unfold Case.access
  simp [code,program,holds.still,there,ok]

/-- **An offset in the block of the module**, in a shared library or in data, where it counts from the start of the block. -/
theorem offset {w : Nat} {y : Int} (code : r.code = 17 ∧ w = 8 ∨ r.code = 21 ∧ w = 4) (low : -2^(8*w-1) ≤ y) (high : y < 2^(8*w-1)) (holds : Holds c (base+r.offset) w y)
    (counts : d.code = true → from_ = some c.block.1 ∨ from_ = none ∧ c.shared = true) (ok : c.owns (c.link.key file r.symbol) ((c.block.1 : Int)+y) r.addend = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,w) ∧ t.joined = false ∧ t.descriptor = none := by
  refine ⟨{change := (r.offset,w), ok := true},?_,rfl,rfl,rfl,rfl⟩
  have there : c.displacement (base+r.offset) w = some y := by
    unfold Case.displacement
    rw [holds.number,Option.map_some,signed_back (by omega) low high]
  have still := holds.still
  have start : (if d.code = true then from_.getD (if c.shared = true then c.block.1 else c.block.2) else c.block.1) = c.block.1 := by
    cases h : d.code
    · rfl
    · rcases counts h with rfl | ⟨rfl,s⟩
      · rfl
      · simp [s]
  unfold Case.access
  rcases code with ⟨code,rfl⟩ | ⟨code,rfl⟩ <;> simp [code,still,there,start,ok]

/-- **A word with the distance**, which the loader writes if the file is a library. -/
theorem word (code : r.code = 18) (ok : c.initial (base+r.offset) (c.link.key file r.symbol) r.addend = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,8) ∧ t.joined = false ∧ t.descriptor = none := by
  refine ⟨{change := (r.offset,8), ok := true},?_,rfl,rfl,rfl,rfl⟩
  unfold Case.access
  simp [code,ok]

/-- **A descriptor**: the instruction has its address. -/
theorem descriptor {e : Entry} (code : r.code = 34 ∧ Kept c base d r 3 ∨ r.code = 45 ∧ Kept c base d r 4) (plain : r.addend = -4) (still : c.file.still (base+r.offset) 4 = true)
    (to : c.leads (base+r.offset) = some S) (listed : c.view.sites[S]? = some e) (request : c.view.machine.request e.code = some .descriptor)
    (named : c.label (c.link.key file r.symbol) ≠ Case.moduleBase)
    (ok : e.row ≠ 0 ∧ e.addend = 0 ∧ c.finds (c.link.key file r.symbol) e.row = true ∨ e.row = 0 ∧ c.owns (c.link.key file r.symbol) ((c.block.1 : Int)+e.addend) 0 = true) :
    ∃ t, c.access base file d r next from_ = some t ∧ t.ok = true ∧ t.change = (r.offset,4) ∧ t.joined = false ∧ t.descriptor = some true := by
  refine ⟨{change := (r.offset,4), ok := true, descriptor := some true},?_,rfl,rfl,rfl,rfl⟩
  have rest : r.addend+4 = 0 := by omega
  unfold Case.access
  rcases code with ⟨code,far,same⟩ | ⟨code,far,same⟩ <;> rw [Nat.sub_add_cancel far] at same <;>
    rcases ok with ⟨row,zero,finds⟩ | ⟨row,owns⟩ <;> first
      | (simp [code,far,same,still,to,listed,request,named,rest,row,zero,finds,guard]; done)
      | (simp [code,far,same,still,to,listed,request,named,rest,row,owns,guard]; done)

#print axioms leads
#print axioms general
#print axioms module
#print axioms initial
#print axioms local_
#print axioms offset
#print axioms word
#print axioms descriptor
end ThreadMeans
