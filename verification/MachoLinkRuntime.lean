import MachoLinkRuntimeSign
import MachoLinkRuntimeStarts
import MachoLinkRuntimeThreads
import MachoLinkRuntimeUnwind

/-! What the kernel, dyld, the unwinder and debuggers find in the runtime
tables of a finished image, read from its bytes. The pointers that dyld
fills in come from the image checker. -/
namespace MachoLink.Runtime
open CoreLink

structure Contents where
  header : Header
  unwind : List Compact.Row
  starts : List Nat
  threads : Threads
  signature : Option Directory
  deriving Inhabited

structure Contents.Valid (c : Contents) (b : ByteArray) (pointers : List Pointer) : Prop where
  header : Header.read b = .ok c.header
  /-- The unwinder finds each row from every address in it. -/
  unwind : Unwinding b c.header pointers c.unwind
  starts : Starts.Valid b c.header c.starts
  /-- A debugger that knows only the starts does not merge two functions
  that unwind differently. -/
  separated : c.header.starts = none ∨
    ∀ r ∈ c.unwind, r.found.start < r.stop → r.found.encoding ≠ 0 → r.found.start ∈ c.starts
  threads : c.threads.Valid b c.header pointers
  /-- The kernel accepts every page of a signed image. -/
  signature : match c.header.signature, c.signature with
    | none, none => True
    | some blob, some d => d.Valid b c.header blob
    | _, _ => False

/-- Rows that start a function, as far as the unwinder can tell. -/
def functions (rows : List Compact.Row) : List Nat :=
  (rows.filter fun r => decide (r.found.start < r.stop ∧ r.found.encoding ≠ 0)).map (·.found.start)

def check (b : ByteArray) (pointers : List Pointer) : Result {c : Contents // c.Valid b pointers} :=
  match header : Header.read b with
  | .error e => .error e
  | .ok h => do
    let ⟨unwind,hu⟩ ← Unwinding.check b h pointers
    let ⟨starts,hs⟩ ← Starts.check b h
    let ⟨separated⟩ ← need (h.starts = none ∨ matched (· == ·) (functions unwind) starts = true)
      "a function with an unwind row is missing from the function starts"
    let ⟨threads,ht⟩ ← Threads.check b h pointers
    let separated := separated.imp_right fun ok r mem lt known => by
      obtain ⟨_,mem,eq⟩ := matched_mem _ _ ok r.found.start
        (List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,decide_eq_true ⟨lt,known⟩⟩,rfl⟩)
      exact beq_iff_eq.mp eq ▸ mem
    match signed : h.signature with
    | none => return ⟨⟨h,unwind,starts,threads,none⟩,header,hu,hs,separated,ht,by simp [signed]⟩
    | some blob => do
      let ⟨d,hd⟩ ← Directory.check b h blob
      return ⟨⟨h,unwind,starts,threads,some d⟩,header,hu,hs,separated,ht,by simp only [signed]; exact hd⟩

/-- For each code address of an accepted image, the unwinder finds the row that the check reports. -/
theorem Contents.Valid.unwinds {c : Contents} {b : ByteArray} {ps : List Pointer} (v : c.Valid b ps) :
    ∃ t, Tables.read b c.header = .ok t ∧
      ∀ r ∈ c.unwind, ∀ pc, r.found.start ≤ pc → pc < r.stop → t.find pc = some r.found :=
  let ⟨t,read,finds,_⟩ := v.unwind.tables
  ⟨t,read,finds⟩

/-- The kernel admits every byte before the signature of an accepted image. -/
theorem Contents.Valid.admits {c : Contents} {b : ByteArray} {ps : List Pointer} (v : c.Valid b ps)
    {blob : Blob} (signed : c.header.signature = some blob) :
    ∃ d, c.signature = some d ∧ ∀ p, p < blob.offset → d.Admits b p := by
  have h := v.signature
  rw [signed] at h
  cases eq : c.signature with
  | none => simp [eq] at h
  | some d => rw [eq] at h; exact ⟨d,rfl,h.admits⟩

/-- The parts of the common view that these tables hold. -/
def Contents.view (c : Contents) (b : ByteArray) (v : View) : View := { v with
  unwind := (c.unwind.map Compact.Row.view).toArray
  functionStarts := c.starts.toArray
  signature := c.signature.map (·.signature b) }

end MachoLink.Runtime
