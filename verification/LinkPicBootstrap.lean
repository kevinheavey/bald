import LinkPicImageProofs
import LinkPicStartupProofs
import RelrParsed

/-! Run both relocation loops in runtime coordinates. RELR adds the bias
to a mapped word. RELA advances by 24 bytes and overwrites a word using
the addend at byte 16. Relate these physical writes to ELF actions in
link-time coordinates, allowing the address addition to wrap. -/
namespace LinkReference.Pic.Bootstrap
open Relr Relr.Elf Relr.Mixed

def address (bias p : Nat) := (bias + p) % 2^64

/-- A RELA step installs the biased value. A RELR step increments a word. -/
def translate (bias : Nat) (a : Action) : Action :=
  ⟨address bias a.site,a.explicitValue.map (address bias)⟩

def records (b : ByteArray) (bias : Nat) (t : Table) :=
  (List.range (t.size / 24)).map fun i =>
    let p := t.offset + i*24
    Action.mk (address bias (number b p 8)) (some (address bias (number b (p+16) 8)))

def writes (b : ByteArray) (e : Parsed) (bias initial : Nat) : List Action :=
  let wire := Relr.Elf.payload b e.relr
  let words := readWords 8 false (wire.length / 8) wire
  (walk bias initial words).map (fun p => Action.mk (p % 2^64) none) ++
    (e.other.map (records b bias)).getD []

theorem schedule {fs : Manifest} {b : ByteArray} {e : Parsed}
    (ok : verifyRelative fs b) (parsed : Relr.Elf.parse b = .ok e) (bias initial : Nat) :
    writes b e bias initial = e.ops.map (translate bias) := by
  have trace := addresses ok parsed bias initial
  obtain ⟨_,read⟩ := Metadata.parse_sound parsed
  simp only [verifyRelative,parsed,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨width,cert⟩ := ok
  have wire : readWire 8 false (Relr.Elf.payload b e.relr) = packedSites fs := by
    simp only [certify,width,Bool.and_eq_true] at cert
    exact eq_of_beq cert.1.1.1.2
  rw [read.operations,List.map_append,Metadata.relrActions,width,wire]
  unfold writes
  dsimp only
  congr 1
  · have same := congrArg (List.map (fun p => Action.mk p none)) trace
    simpa only [List.map_map,Function.comp_def,address,translate,Option.map_none] using same
  · cases e.other <;> simp [Metadata.residual,Metadata.actionsAt,Metadata.action,Metadata.atRow,
      Metadata.stride,records,List.map_map,Function.comp_def,translate]

def store (bias : Nat) (mem : History.Memory) (a : Action) : History.Memory :=
  fun q => if q = a.site then a.explicitValue.getD (address bias (mem q)) else mem q

theorem same_address {p q : Nat} (hp : p < 2^64) (hq : q < 2^64) (bias : Nat) :
    address bias p = address bias q ↔ p = q := by
  unfold address
  omega

private theorem simulation (bias : Nat) (ops : List Action)
    (bounded : ∀ a ∈ ops, a.site < 2^64) (mapped words : History.Memory)
    (same : ∀ p < 2^64, mapped (address bias p) = words p) :
    ∀ p < 2^64, (ops.map (translate bias)).foldl (store bias) mapped (address bias p) =
      ops.foldl (eval 8 bias) words p := by
  induction ops generalizing mapped words with
  | nil => exact same
  | cons a ops ih =>
    rw [List.map_cons,List.foldl_cons,List.foldl_cons]
    apply ih (fun a ha => bounded a (List.mem_cons_of_mem _ ha))
    intro p hp
    have ha := bounded a (by simp)
    simp only [store,translate,same_address hp ha,same p hp,eval]
    split
    · cases a.explicitValue <;> simp [History.modulus,address,Nat.add_comm]
    · rfl

private theorem counts (bias : Nat) (ops : List Action)
    (bounded : ∀ a ∈ ops, a.site < 2^64) {p : Nat} (hp : p < 2^64) :
    visits (ops.map (translate bias)) (address bias p) = visits ops p := by
  unfold visits
  induction ops with
  | nil => rfl
  | cons a ops ih =>
    have ha := bounded a (by simp)
    simp only [List.map_cons,List.count_cons,ih (fun x hx => bounded x (by simp [hx])),
      translate,beq_iff_eq,same_address ha hp]

/-- Start from the program-header mapping, viewed at runtime addresses. -/
def initialMemory (b : ByteArray) (e : Parsed) (bias : Nat) : History.Memory :=
  fun q => (field b e (address (2^64 - bias % 2^64) q)).getD 0

def run (b : ByteArray) (e : Parsed) (bias initial : Nat) :=
  (writes b e bias initial).foldl (store bias) (initialMemory b e bias)

def Outcome (b : ByteArray) (e : Parsed) (fs : Manifest) (bias initial : Nat) : Prop :=
  (∀ f ∈ fs,
      visits (writes b e bias initial) (address bias f.site) = (if f.kind = .fixed then 0 else 1) ∧
      run b e bias initial (address bias f.site) = intended 8 bias f) ∧
    (∀ p < 2^64, (∀ f ∈ fs, f.site ≠ p) →
      visits (writes b e bias initial) (address bias p) = 0 ∧
      run b e bias initial (address bias p) = (field b e p).getD 0)

/-- Starting from the actual table bytes, at every bias and for every
initial cursor, each moving pointer receives one store of its intended
value. A fixed pointer receives none. Other word indices in the loader
model are unchanged. -/
theorem result {fs : Manifest} {b : ByteArray} {e : Parsed}
    (ok : verifyRelative fs b) (parsed : Relr.Elf.parse b = .ok e) (bias initial : Nat) :
    Outcome b e fs bias initial := by
  unfold Outcome
  have loaded := relative_correct ok parsed bias e.ops (List.Perm.refl _)
  have fit : ∀ f ∈ fs, f.site < 2^64 := by
    simp only [verifyRelative,parsed,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨width,cert⟩ := ok
    simp only [certify,width,Bool.and_eq_true,Mixed.check] at cert
    have all := cert.2.1.2
    simp [normalize] at all
    intro f mem
    have h := all f mem
    simp [sourceOk,History.modulus] at h
    omega
  have bounded : ∀ a ∈ e.ops, a.site < 2^64 := by
    intro a mem
    apply Classical.byContradiction
    intro outside
    have miss := (loaded.2 a.site (fun f m eq => outside (eq ▸ fit f m))).1
    have inList := List.mem_map_of_mem (f := Action.site) mem
    exact (List.count_eq_zero.mp miss) inList
  have init : ∀ p < 2^64, initialMemory b e bias (address bias p) = (field b e p).getD 0 := by
    intro p hp
    have inverse : address (2^64 - bias % 2^64) (address bias p) = p := by
      unfold address
      omega
    simp only [initialMemory,inverse]
  have same := simulation bias e.ops bounded _ _ init
  unfold run
  rw [schedule ok parsed]
  constructor
  · intro f mem
    rw [counts bias e.ops bounded (fit f mem),same _ (fit f mem)]
    exact (loaded.1 _ mem).2
  · intro p hp missing
    rw [counts bias e.ops bounded hp,same p hp]
    exact loaded.2 _ missing

/-- Recover the manifest from the successful link, including its choice
to keep slots if a direct displacement was out of range. -/
theorem linked {opts : Options} {r : Request} {b : ByteArray} (pie : opts.pie)
    (made : link opts r = .ok b) :
    ∃ j l relax fs e, input r = .ok j ∧ (relax = opts.relax ∨ relax = false) ∧
      manifest j l (LinkPlan.atId l (freshId j)) relax opts.pack = .ok fs ∧
      Relr.Elf.parse b = .ok e ∧ ∀ bias initial, Outcome b e fs bias initial := by
  obtain ⟨x,ready,_⟩ := LinkObjects.bind_read made
  obtain ⟨j,relax,inputs,mode,produced⟩ := prepared_pie ready pie
  simp only [produce,pie,ite_true] at produced
  obtain ⟨⟨plan,fs⟩,placed,same⟩ := LinkObjects.bind_read produced
  simp only [pure,Except.pure,Except.ok.injEq] at same
  subst x
  obtain ⟨l,_,spec⟩ := pie_fields placed
  obtain ⟨_,e,parsed,_⟩ := link_loaded ready made
  have valid := link_correct made
  simp only [Pic.check,ready,Bool.and_eq_true,Output.verified,Option.all_some] at valid
  exact ⟨j,l,relax,fs,e,inputs,mode,spec,parsed,result valid.2.1 parsed⟩

end LinkReference.Pic.Bootstrap
