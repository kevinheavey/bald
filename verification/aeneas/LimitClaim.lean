import LimitFits
import LimitBytes
import WasmLinkLimited

/-! The limits that Bald gives a memory are those that the claim about whole links asks for (`WasmLink.Meaning.Limited`),
given what it read from the command line and where the heap may begin. -/
open Aeneas Aeneas.Std Result limits
open WasmLink.Meaning (Sized)
namespace Wasm.Limits

/-- The request holds what the settings of a link say. Memory with pages of one byte is not in the claim. -/
structure Speaks (s : WasmLink.Settings) (x : LimitErrors) : Prop where
  page : x.config.page = .Standard
  heap : x.config.heap.val = s.initialHeap
  initial : x.config.initial.map (fun n => (bytes n).val) = s.initialMemory
  maximum : match x.config.maximum with
    | .Bytes n => s.maxMemory = some (bytes n).val
    | .Fixed => s.maxMemory = none ∧ s.growableMemory = false
    | .Automatic => s.maxMemory = none ∧ s.growableMemory = true
  wide : x.memory64 = s.options.wide
  shared : x.shared = s.options.shared
  pic : x.pic = s.options.movable

/-- The reference's limits for a memory. -/
def meaning (m : MemoryType) : WasmLink.Limits where
  min := m.initial.val
  max := (cap m.growth).map (·.val)
  shared := match m.growth with | .Shared _ => true | _ => false
  wide := m.memory64
  page := match m.page with | .Byte => some 0 | .Standard => none

/-- **A memory that Bald accepts is as the claim asks,** if what has a fixed place ends where Bald lets the heap begin. -/
theorem limits_sized {s : WasmLink.Settings} {x : LimitErrors} (speaks : Speaks s x) {m : MemoryType}
    (run : MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Ok m)) :
    Sized s x.heap_base.val (meaning m) ∧ (meaning m).shared = s.options.shared := by
  obtain ⟨page,heap,first,maximum,wide,shared,pic⟩ := speaks
  rcases layout x with ⟨fit,run',lo,hi,p,w,sh⟩ | ⟨_,run',_⟩
  swap
  · rw [run'] at run; simp at run
  obtain rfl : descriptor x = m := by simpa [run'] using run
  have unit : span x = 65536 := by simp [span,page,pageSize]
  have min_ : (meaning (descriptor x)).min = initialPages x := lo
  have max_ : (meaning (descriptor x)).max = maxPages x := hi
  refine ⟨⟨w.trans wide,by simp [meaning,page],?_,?_,?_⟩,sh.trans shared⟩
  · -- Room for what is there and for the heap.
    rw [min_,initialPages,unit,← heap]
    change required x ≤ _ * 65536
    split
    · rw [Nat.ceilDiv_eq_add_pred_div]
      omega
    · rename_i n e
      obtain ⟨whole,low,_⟩ := fit.requested n e
      rw [unit] at whole
      omega
  · intro n h
    rw [← first] at h
    obtain ⟨k,e,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨whole,_⟩ := fit.requested k e
    rw [unit] at whole
    rw [min_,initialPages,e,unit]
    change _ * 65536 = _
    simp only
    omega
  · rw [max_,min_,maxPages]
    have pages : top x = s.options.mostMemory/WasmLink.Meaning.pageSize := by
      unfold top WasmLink.Meaning.Options.mostMemory
      rw [page,wide]
      cases s.options.wide <;> decide
    cases e : x.config.maximum <;> simp only [e] at maximum
    · simp only [maximum.1,maximum.2,WasmLink.Settings.usualLimit,fixed,shared,pic,pages,WasmLink.Meaning.pageSize]
      simp
    · simp only [maximum.1,maximum.2,WasmLink.Settings.usualLimit,fixed,shared,pic,pages,WasmLink.Meaning.pageSize]
      simp
    · simp only [maximum,unit,WasmLink.Meaning.pageSize]

/-- No limit is more than what the format has. -/
theorem most {x : LimitErrors} (f : Fits x) (page : x.config.page = .Standard) :
    (initialPages x ≤ if x.memory64 then 2^48 else 2^16) ∧ ∀ n, maxPages x = some n → n ≤ if x.memory64 then 2^48 else 2^16 := by
  have cap_ : capacity x = if x.memory64 then 2^48 else 2^16 := by
    unfold capacity
    rw [page]
    cases x.memory64 <;> decide
  have first := f.encodable
  rw [cap_] at first
  refine ⟨first,fun n h => ?_⟩
  have top_ : top x ≤ if x.memory64 then 2^48 else 2^16 := by
    unfold top
    rw [page]
    cases x.memory64 <;> decide
  unfold maxPages at h
  split at h
  · rename_i b e
    cases h
    exact cap_ ▸ (explicit_bounds f b e).2
  all_goals
    split at h
    · cases h; exact first
    · split at h
      · cases h; exact top_
      · cases h

/-- **A memory that Bald accepts is valid** (`Tidy.memories`). Memory with pages of one byte is not in the claim. -/
theorem limits_valid {x : LimitErrors} (page : x.config.page = .Standard) {m : MemoryType}
    (run : MemoryConfig.limits x.config x.heap_base x.memory64 x.shared x.pic = ok (.Ok m)) : (meaning m).memoryValid = true := by
  rcases layout x with ⟨fit,run',lo,hi,p,w,sh⟩ | ⟨_,run',_⟩
  swap
  · rw [run'] at run; simp at run
  obtain rfl : descriptor x = m := by simpa [run'] using run
  obtain ⟨first,last⟩ := most fit page
  have min_ : (meaning (descriptor x)).min = initialPages x := lo
  have max_ : (meaning (descriptor x)).max = maxPages x := hi
  have shared_ : (meaning (descriptor x)).shared = x.shared := sh
  have wide_ : (meaning (descriptor x)).wide = x.memory64 := w
  have page_ : (meaning (descriptor x)).page = none := by simp [meaning,page]
  simp only [WasmLink.Limits.memoryValid,WasmLink.Limits.valid,min_,max_,shared_,wide_,page_,Option.isNone_none,Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨first,?_⟩
  cases e : maxPages x with
  | some n => simpa using ⟨fit.grows n e,last n e⟩
  | none =>
    -- Shared memory always has a maximum.
    unfold maxPages at e
    split at e
    · cases e
    all_goals
      split at e
      · cases e
      · split at e
        · cases e
        · rename_i no; simpa using no

/-- **The names of the end of memory and of its first page** stand for what the claim asks (`Link.Made`). The end of 4 GiB is 0 as an
address, so Bald cuts it to the bits of an address. -/
theorem sizes_named {l : WasmLink.Meaning.Link} {out : WasmLink.Module} {im : WasmLink.Meaning.Image} {m : MemoryType} {all page : Std.U64}
    (run : sizes m = ok (all,page)) (one_ : WasmLink.Meaning.memory? out = some (meaning m)) (fixed : WasmLink.Meaning.isMovable out = false) :
    l.Made out im (all.val%2^WasmLink.Meaning.addressBits out) "__heap_end" ∧ l.Made out im page.val "__wasm_first_page_end" := by
  obtain ⟨_,_,run',one,whole⟩ := sizes_ok m
  obtain ⟨rfl,rfl⟩ : _ ∧ _ := by simpa using run.symm.trans run'
  have unit : unitOf m.page = 2^((meaning m).page.getD 16) := by cases p : m.page <;> simp [unitOf,meaning,p]
  constructor
  · have size : WasmLink.Meaning.memorySize out = m.initial.val*unitOf m.page := by
      rw [WasmLink.Meaning.memorySize_fixed fixed,unit]
      simp [WasmLink.Meaning.leastMemory,one_,meaning]
    unfold WasmLink.Meaning.Link.Made
    simp only
    rw [size,whole]
    unfold WasmLink.Meaning.addressBits
    split
    · exact Nat.mod_mod _ _
    · exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by decide))
  · unfold WasmLink.Meaning.Link.Made
    simp only
    rw [one_,one,unit]
    rfl

#print axioms limits_sized
#print axioms limits_valid
#print axioms sizes_named
end Wasm.Limits
