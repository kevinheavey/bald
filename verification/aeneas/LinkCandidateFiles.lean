import LinkCandidateIssue
import LinkPatchPredict

/-! Supply build_patch_file with each changed object's current bytes
and its prior patch blob. The API parameter represents the decoder,
fingerprint construction and aggregate hash. It has no access to the
predicted plan or the contents of the output mapping. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result PatchPolicy bald_input_fingerprint
open PatchPolicy.bald_input_patch_spans.union

abbrev Blob := PatchCache.PatchBlobView
abbrev Arch := PatchCache.bald_elf_types.Arch
deriving instance DecidableEq for PatchCache.bald_elf_types.Arch

structure Current where
  arch : Arch
  headers : Std.U64
  strings : Std.U64
  sections : List SecFp
  targets : List (Option Std.U32)
  windows : Option (List WindowUnion)

structure Api where
  decode : Scan.Block → Option Blob
  fingerprint : Scan.Block → (Nat → Bool) → PatchCache.bald_input_window_proof.WindowProofs →
    Option Current
  aggregate : List SecFp → (Nat → Bool) → Std.U64

def index (i : Nat) : Std.U32 := ⟨BitVec.ofNat _ i⟩

theorem index_eq {i} (small : i < 2^32) : (index i).val = i := by
  change (BitVec.ofNat 32 i).toNat = i
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt small)

def cacheMode (p : Blob) (i : Nat) :=
  Cache.mode ((p.flags.val[(index i).val]?.map UScalar.val).getD 0)

def outputMode (p : Blob) (i : Nat) : Bool :=
  match cacheMode p i with | .Output => true | _ => false

def aggregated (p : Blob) (i : Nat) : Bool :=
  match cacheMode p i with | .Aggregate => true | _ => false

theorem callbacks (p : Blob) (i : Nat) :
    PatchCache.PatchBlobView.impl.check p (index i) = ok (cacheMode p i) ∧
    (outputMode p i ↔ cacheMode p i = .Output) ∧ (aggregated p i ↔ cacheMode p i = .Aggregate) := by
  refine ⟨Cache.reads p _,?_⟩
  cases h : cacheMode p i <;> simp [outputMode,aggregated,h]

def rows (p : Blob) (data : Scan.Block) (targets : List (Option Std.U32)) :
    Nat → List SecFp → List WindowUnion → Option (List Row)
  | _,[],_ => some []
  | _,_::_,[] => none
  | i,sec::secs,w::ws => do
    let target ← targets[i]?
    let tail ← rows p data targets (i+1) secs ws
    return ⟨p,data,index i,sec,target,w⟩::tail

theorem enumerated {p data targets start secs ws rs}
    (small : start + secs.length ≤ 2^32) (read : rows p data targets start secs ws = some rs) :
    rs.map Row.sec = secs ∧ rs.map (fun r => r.id.val) = List.range' start secs.length ∧
    rs.map Row.windows = ws.take secs.length ∧
    ∀ r ∈ rs, r.blob = p ∧ r.data = data ∧ targets[r.id.val]? = some r.target := by
  induction secs generalizing start ws rs with
  | nil => cases read; simp
  | cons x xs ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      simp only [rows,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at read
      obtain ⟨target,found,tail,more,rfl⟩ := read
      rw [List.length_cons] at small
      obtain ⟨a,b,c,d⟩ := ih (by omega) more
      simp [a,b,c,index_eq (i := start) (by omega),found,List.range']
      exact d

def candidate (api : Api) (blob data : Scan.Block) : Option (List Row) := do
  guard (!blob.val.isEmpty)
  let p ← api.decode blob
  let fp ← api.fingerprint data (outputMode p) p.window_proofs
  guard (fp.arch = p.arch)
  guard (fp.sections.length = p.sechash.val.length)
  guard (fp.sections.length ≤ 2^32)
  guard (fp.headers = p.shdr_hash)
  guard (fp.strings = p.strtab_hash)
  guard (api.aggregate fp.sections (aggregated p) = p.aggregate_hash)
  let ws ← fp.windows
  rows p data fp.targets 0 fp.sections ws

theorem complete {api blob data rs} (ok : candidate api blob data = some rs) :
    ∃ p fp ws, api.decode blob = some p ∧
      api.fingerprint data (outputMode p) p.window_proofs = some fp ∧
      fp.arch = p.arch ∧ fp.headers = p.shdr_hash ∧ fp.strings = p.strtab_hash ∧
      api.aggregate fp.sections (aggregated p) = p.aggregate_hash ∧
      fp.windows = some ws ∧ rs.map Row.sec = fp.sections ∧
      rs.map (fun r => r.id.val) = List.range' 0 p.sechash.val.length ∧
      rs.map Row.windows = ws.take fp.sections.length ∧
      ∀ r ∈ rs, r.blob = p ∧ r.data = data ∧ fp.targets[r.id.val]? = some r.target := by
  simp only [candidate,Option.bind_eq_bind,Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,p,read,fp,hashed,_,arch,_,count,_,small,_,headers,_,strings,_,agg,ws,found,loop⟩ := ok
  simp [guard] at arch count small headers strings agg
  obtain ⟨secs,ids,windows,placed⟩ := enumerated (by simpa using small) loop
  rw [count] at ids
  refine ⟨p,fp,ws,read,hashed,arch,?_,?_,?_,found,secs,ids,windows,placed⟩
  all_goals apply UScalar.eq_of_val_eq; assumption

abbrev Blobs := Nat → Option Scan.Block

def files (api : Api) (cached : Blobs) (before now : List ByteArray) : Option (List Row) := do
  guard (before.length == now.length)
  let parts ← (Predict.changes before now).mapM fun ((_,current),id) => do
    let patch ← cached id
    if h : current.size ≤ Std.Usize.max then
      candidate api patch (Field.buffer current h)
    else none
  return parts.flatten

end LinkPatch.Builder
#print axioms LinkPatch.Builder.callbacks
#print axioms LinkPatch.Builder.enumerated
#print axioms LinkPatch.Builder.complete
