import IfuncShares

/-! The fixed-address GNU x86-64 calls in layout-dyn-inputs. With no
IFUNC work, gather never calls the origin resolver, writes a flag or
allocates a slot. It still computes the longest GOT demand list. -/
open Aeneas Aeneas.Std Result ControlFlow bald_layout_ifunc_aliases
namespace LinkReference.Equivalence.DriverNoIPLT
open bald_iplt_table (IpltTable)
open bald_got_key (GotTarget GotEntry)

abbrev Scan := bald_reloc_scan.ScanResult

def Ordinary (s : Scan) : Prop :=
  s.ifunc_targets.val = [] ∧ s.canonical_ifuncs = none

def gnu : stubs.Uses := ⟨false,false,true,false⟩
def initial : IpltTable := ⟨⟨[]⟩,.new _,⟨[]⟩,⟨[]⟩⟩

variable {σ : Type} [Foreign σ]

/-- Even with an arbitrary origin cache, and for arbitrary GOT requests,
the two IFUNC fields suffice for exact preservation of all four table
fields. Start with any table, so this also describes later batches. -/
theorem gather (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (o : origins.Origins (σ := σ)) (flags : Slice Std.U8) (scans : Slice Scan)
    (no : ∀ s ∈ scans.val, Ordinary s) (t : IpltTable)
    (own : std.collections.hash.set.HashSet GotTarget) :
    ∃ largest, stubs.gather scans (files,o) gnu flags t own =
      ok (some largest,flags,t,own) := by
  have rounds : ∀ (xs : List Scan) (n : Nat), scans.val.drop n = xs →
      ∀ (g : Slice GotEntry) (b : Bool), ∃ largest,
        stubs.gather_loop0 o ⟨scans,n⟩ gnu flags t own files o.known ⟨[]⟩ g b =
          ok (some largest,flags,t,own) := by
    intro xs
    induction xs with
    | nil =>
      intro n end_ g b
      refine ⟨(g,b),LoopRounds.last ?_⟩
      simp only [stubs.gather_loop0.body,LoopRounds.noItem scans n end_,bind_ok,uncurry]
    | cons s xs ih =>
      intro n rest g b
      obtain ⟨next,tail,mem⟩ := LoopRounds.item scans n s xs rest
      obtain ⟨empty,canonical⟩ := no s mem
      let best := if s.got.len > g.len then (alloc.vec.Vec.deref s.got,s.deferred_global_addresses)
        else (g,b)
      obtain ⟨largest,run⟩ := ih (n+1) tail best.1 best.2
      refine ⟨largest,(LoopRounds.more ?_).trans run⟩
      simp only [stubs.gather_loop0.body,next,bind_ok,uncurry]
      by_cases lt : s.got.len > g.len <;>
        simp [lt,best,canonical,alloc.vec.Vec.is_empty,empty]
  obtain ⟨largest,run⟩ := rounds scans.val 0 (by simp)
    (Array.to_slice (Std.Array.empty GotEntry)) false
  refine ⟨largest,?_⟩
  unfold stubs.gather
  simp only [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,
    lift,bind_ok,uncurry,SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  exact run

/-- GNU uses separate_direct, so retain_direct is called even when the
set of addresses is empty. Both earlier canonical branches are skipped. -/
theorem collected (files : Slice (bald_input_types.ObjectFile (σ := σ)))
    (o : origins.Origins (σ := σ)) (flags : Slice Std.U8) (scans : Slice Scan)
    (no : ∀ s ∈ scans.val, Ordinary s) :
    ∃ largest t direct, stubs.gather scans (files,o) gnu flags initial ⟨[]⟩ =
      ok (some largest,flags,t,direct) ∧ t.canonical.keys = [] ∧ direct.keys = [] ∧
      retain_direct t direct = ok t ∧ t = initial ∧ t.keys.val = [] := by
  obtain ⟨largest,run⟩ := gather files o flags scans no initial ⟨[]⟩
  exact ⟨largest,initial,⟨[]⟩,run,rfl,rfl,
    by simp [retain_direct,std.collections.hash.set.HashSet.is_empty],rfl,by simp [initial]⟩

#print axioms gather
#print axioms collected
end LinkReference.Equivalence.DriverNoIPLT
