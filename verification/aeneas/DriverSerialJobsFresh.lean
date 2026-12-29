import DriverSerialJobsWriter
import BaldStageTables

/-! Full candidate walk for a fresh dense build without ICF, a partial
output mask, decompression overrides or deletions. A missing placement,
invalid output index or failed range check rejects the walk. Only the
inner none denotes a section with no job. -/
open Aeneas Aeneas.Std Result bald_output_apply_x86_64_section
open BaldStage DriverSerialCaller
open _root_.bald_output_apply_types.bald_layout_placement
namespace DriverSerialJobs.Fresh
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev Header := SharedTypes.bald_elf_abi.Shdr
abbrev Output := SharedTypes.bald_layout_merge_types.OutputSection
abbrev Placement := SharedTypes.bald_layout_placement.Placement

/-- The low three placement codes are reserved. Use the extracted
decoder so that even its outer failure cannot appear as a skipped job. -/
def decode (p : Placement) : Option (Option Std.U32) :=
  match p.out_sec.output_section.match with
  | .ok id => some id
  | _ => none

theorem decoded (p : Placement) :
    ∃ id, decode p = some id ∧ ∀ i : Std.U32,
      id = some i ↔ 2 < p.out_sec.val ∧ i.val + p.out_sec.val = 2^32 - 1 := by
  obtain ⟨id,ran,eq⟩ := bald_output_apply_types.output_exact p.out_sec
  exact ⟨id,by simp only [decode,ran,Result.match.ok],eq⟩

def skip (o : Output) : Bool :=
  o.sh_type == 8#u32 || o.inputs &&& 4#u8 != 0#u8 || o.flags &&& 2048#u64 != 0#u64

def fits (o : Output) (p : Placement) (h : Header) : Prop :=
  p.offset.val + h.sh_size.val ≤ o.size.val ∧
  o.offset.val + (p.offset.val + h.sh_size.val) < 2^64 ∧
  o.offset.val + (p.offset.val + h.sh_size.val) ≤ Std.Usize.max ∧
  o.addr.val + p.offset.val < 2^64

instance (o : Output) (p : Placement) (h : Header) : Decidable (fits o p h) := by
  unfold fits
  infer_instance

def candidate (s : Sections) (v : Addresses) (f i : Nat) (h : Header) :
    Option (Option bald_output_build.Input) := do
  let p ← s.placements f i
  let some id ← decode p | return none
  if h.sh_type == 8#u32 || h.sh_size == 0#u64 then return none
  let o ← v.outputs[id.val]?
  if skip o then return none
  guard (i ≤ Std.Usize.max ∧ fits o p h)
  return some ⟨⟨BitVec.ofNat _ i⟩,id,⟨BitVec.ofNat 64 (o.offset.val + p.offset.val)⟩,h.sh_size⟩

theorem placed {s : Sections} {v : Addresses} {f i : Nat} {h : Header} {p : Placement}
    {id : Std.U32} {o : Output}
    (atInput : s.placements f i = some p) (ordinary : decode p = some (some id))
    (kind : h.sh_type ≠ 8#u32) (bytes : h.sh_size ≠ 0#u64)
    (atOutput : v.outputs[id.val]? = some o) (copy : skip o = false)
    (bound : i ≤ Std.Usize.max) (room : fits o p h) :
    ∃ e, candidate s v f i h = some (some e) ∧ e.index.val = i ∧ e.target = id ∧
      e.offset.val = o.offset.val + p.offset.val ∧ e.size = h.sh_size := by
  simp [candidate,atInput,ordinary,kind,bytes,atOutput,copy,bound,room,guard]
  constructor
  · change (BitVec.ofNat System.Platform.numBits i).toNat = i
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    simp only [Std.Usize.max,Std.Usize.numBits,UScalarTy.Usize_numBits_eq] at bound
    have : 0 < 2 ^ System.Platform.numBits := Nat.pow_pos (by decide)
    omega
  · change (BitVec.ofNat 64 (o.offset.val + p.offset.val)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    have := room.2.1
    omega

variable {τ : Type} [bald_output_apply_types.Foreign τ]

def file (s : Sections) (v : Addresses) (u : Parsed τ) (f : Nat) :
    Option (List bald_output_build.Input) := do
  let row ← u.file.sections.val.zipIdx.mapM fun x => candidate s v f x.2 x.1
  return row.filterMap id

/-- One chunk, retaining even files without live copies. -/
def scan (us : List (Parsed τ)) (s : Sections) (v : Addresses) : Option Chunks := do
  guard (us.length ≤ Std.U32.max ∧ v.outputs.length ≤ Std.U32.max ∧
    v.outputs.length ≤ Std.Usize.max ∧ us.length * v.outputs.length ≤ Std.Usize.max ∧
    (us.map fun u => u.file.sections.val.length).sum ≤ Std.U32.max)
  let fs ← us.zipIdx.mapM fun x => file s v x.1 x.2
  return [fs]

variable {σ L : Type} [Foreign σ] [hooks : Rust.Hooks σ]

def context (seed : Context σ L) (v : Addresses) : Context σ L :=
  { seed with
    offset := fun i => (v.outputs[i.val]?.map (·.offset)).getD 0#u64
    addr := fun i => (v.outputs[i.val]?.map (·.addr)).getD 0#u64 }

structure Setup (σ L : Type) [Foreign σ] [h : Rust.Hooks σ]
    (us : List (Parsed τ)) (s : Sections) (v : Addresses) where
  seed : Context σ L
  par : h.Par
  notes : LinkRoutes.Stores
  outside : ∀ chunks, scan us s v = some chunks → accepts (context seed v) chunks = true →
    ∀ x ∈ inputs chunks, External par (prepare (context seed v) x)

variable {us : List (Parsed τ)} {s : Sections} {v : Addresses}

def request (a : Setup σ L us s v) (chunks : Chunks) (found : scan us s v = some chunks) :
    Request σ L where
  ctx := context a.seed v
  chunks := chunks
  n := ⟨BitVec.ofNat _ v.outputs.length⟩
  par := a.par
  notes := a.notes
  outside := a.outside chunks found

abbrev Supply (σ L τ : Type) [Foreign σ] [Rust.Hooks σ] [bald_output_apply_types.Foreign τ] :=
  Settings → (files : List (Parsed τ)) → Binding τ → (sections : Sections) →
    (addresses : Addresses) → Setup σ L files sections addresses

def source (a : Supply σ L τ) : Source σ L τ :=
  fun x files b sections addresses =>
    match found : scan files sections addresses with
    | none => none
    | some chunks => some (request (a x files b sections addresses) chunks found)

theorem selected (a : Supply σ L τ) (x : Settings) (b : Binding τ)
    {chunks : Chunks} (found : scan us s v = some chunks) :
    source a x us b s v = some (request (a x us b s v) chunks found) := by
  unfold source
  split
  · rename_i no
    rw [found] at no
    contradiction
  · rename_i other eq
    rw [found] at eq
    cases eq
    rfl

#print axioms selected
#print axioms decoded
#print axioms placed
end DriverSerialJobs.Fresh
