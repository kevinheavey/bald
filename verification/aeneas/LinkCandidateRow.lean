import LinkBuilderPrevious
import LinkBuilderUnion

/-! Inputs of one iteration *before* the call to inspect. All cached
lookups and closure arguments are indexed from the same row. A quiet
row outside the ordinary jobs must be able to skip without running
either callback. -/
namespace LinkPatch.Builder
open Aeneas Aeneas.Std Result PatchPolicy bald_input_fingerprint bald_input_patch_compare
open PatchPolicy.bald_input_patch_spans.union Admission

structure Row where
  blob : PatchCache.PatchBlobView
  data : Scan.Block
  id : Std.U32
  sec : SecFp
  target : Option Std.U32
  windows : WindowUnion

namespace Row

/-- The entry of a key, which is the only one in a map built by Rust. -/
def entry {V : Type} (m : std.collections.hash.map.HashMap Std.U32 V) (k : Std.U32) : Option V :=
  (m.entries.find? fun e => decide (k = e.1)).map Prod.snd

def job (r : Row) : Region := entry r.blob.jobs r.id
def cuts (r : Row) : Removed := entry r.blob.deletions r.id

def table (r : Row) : Option Table :=
  if r.target.isSome then some .Relocations
  else if some r.id = r.blob.symtab_idx then some .Symbols
  else if some r.id = r.blob.eh_shndx then some .Frames
  else none

def compare : core.ops.function.FnOnce (Row × Scan.Block) Unit Comparison :=
  ⟨fun (r,prior) _ => do
    let v ← WindowUnion.impl.view r.windows
    @compare_output Scan.scans v r.sec r.data r.job r.cuts prior⟩

def which : core.ops.function.FnOnce Row Unit (Option Table) := ⟨fun r _ => ok r.table⟩

def quiet (old : Previous) (sec : SecFp) : Bool :=
  let same := decide (sec.body.len.val = old.size.val)
  decide (sec.body.len.val ≤ UScalar.max .U32) &&
    if old.flags.val &&& 128 ≠ 0 then same
    else match old.check with
      | .Output => false
      | .Aggregate | .Ignored => true
      | .Hashed => same && sec.sechash == old.sechash

theorem skipped {old : Previous} (r : Row) (prior : Scan.Block) (hit : quiet old r.sec) :
    PatchPolicy.inspect compare which old r.sec (r,prior) r = ok (some .Skip) := by
  rw [examine]
  simp only [quiet,Bool.and_eq_true,decide_eq_true_eq] at hit
  have fits := hit.1
  have skip := hit.2
  simp only [decideEdit,gt_iff_lt,not_lt.mpr fits,ite_false]
  by_cases silent : old.flags.val &&& 128 ≠ 0
  · simp [silent] at skip
    simp [silent,skip]
  · cases h : old.check <;> simp [silent,h] at skip ⊢
    simp [skip]

def input (r : Row) (prior : Scan.Block) (old : Previous) (atJob : Std.U64 × Std.U64) : Input :=
  let v := view r.windows
  ⟨old,⟨v,r.sec,r.data,atJob,prior⟩,r.windows,length v⟩

def comparable : SectionCheck → Bool
  | .Hashed | .Output => true
  | .Ignored | .Aggregate => false

def eligible (r : Row) (prior : Scan.Block) (old : Previous) (atJob : Std.U64 × Std.U64) : Bool :=
  let i := r.input prior old atJob
  i.p.available && valid (i.p.job i.n).size 0 (Scan.windows i.n i.p.view) &&
    comparable old.check && old.flags.val &&& 1 != 0 && old.flags.val &&& 128 == 0 &&
    r.sec.body.len.val == old.size.val && r.sec.winhash == old.winhash

theorem admitted {r : Row} {prior old pair} (pass : r.eligible prior old pair) :
    Admitted (r.input prior old pair) := by
  simp only [eligible,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at pass
  obtain ⟨⟨⟨⟨⟨⟨fit,sorted⟩,kind⟩,flag⟩,present⟩,size⟩,stable⟩ := pass
  refine ⟨viewed _,⟨counted _,fit,sorted⟩,?_,flag,present,size,stable⟩
  change old.check = .Output ∨ old.check = .Hashed
  cases h : old.check <;> simp [h,comparable] at kind ⊢

theorem chosen {r : Row} {pair} (region : r.job = some pair)
    (full : r.cuts = none) (plain : r.table = none) (prior : Scan.Block) (old : Previous) :
    PatchPolicy.inspect compare which old r.sec (r,prior) r =
      inspectSection (r.input prior old pair) := by
  rw [examine,inspectSection,examine]
  simp only [compare,which,viewed,bind_ok,region,full,plain,input,scan,ordinary,Scan.run]

end Row
end LinkPatch.Builder
#print axioms LinkPatch.Builder.Row.skipped
#print axioms LinkPatch.Builder.Row.admitted
#print axioms LinkPatch.Builder.Row.chosen
