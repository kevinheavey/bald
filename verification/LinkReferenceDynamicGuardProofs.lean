import LinkReferenceDynamicRuntimeAbi
import LinkReferenceCfaRows
import LinkReferenceDynamicCompareUnwind
import LinkReferenceDynamicRuntimeCallbacks
import LinkReferenceCfaProofs
import LinkReferenceDynamicRuntimeTemplate
import LinkReferenceDynamicTlsRuntimeProofs
import LinkReferenceDynamicRuntimeSharedSites

/-! The x86-64 glibc stack guard is addressed through FS, outside
the application's TLS template. Compiler-generated checks use
ordinary strong calls to versioned functions. -/
namespace LinkReference.Dynamic.RuntimeCompare.Unwind
open Relr.Store (read File)
open Relr.Dynamic.Runtime (Call Record)

variable {b : ByteArray} {m : Correspondence} {r : CallSite} {a : Import}

theorem checkedABI (source : a ∈ Libc.checks) :
    a ∈ Libc.functions ∧ a.provider = Libc.soname ∧ a.kind = 2 ∧
      ((a.name = ascii "__stack_chk_fail" ∧ a.version = some (ascii "GLIBC_2.4")) ∨
       (∃ name ∈ Libc.fortified, a.name = ascii name ∧ a.version = some (ascii "GLIBC_2.3.4"))) := by
  constructor
  · simp only [Libc.functions,List.mem_append,source,or_true]
  rcases List.mem_cons.mp source with rfl | more
  · exact ⟨rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  obtain ⟨name,mem,rfl⟩ := List.mem_map.mp more
  exact ⟨rfl,rfl,.inr ⟨name,mem,rfl,rfl⟩⟩

end LinkReference.Dynamic.RuntimeCompare.Unwind
