import DriverProductionObserveCalls

/-! The default MmapMut::map_mut branch of bald-output-prepare::map_output.
This is a source model of memmap2 0.9.11 on Linux x86-64 (get_len,
validate_len, MmapInner::new and Deref), not a translation of libc.
A successful mmap supplies readable addresses. The length of the Rust
slice comes from file_len, independently of any page rounding by the OS.
The working handle is exclusive from metadata through the first view. -/
namespace DriverFreshCapacity
open LinkReference.Equivalence.DriverProductionObserve LinkRoutes

structure OS (F : Type) where
  metadata : F → Option Nat
  extend : F → Nat → Option ByteArray
  fileLen : F → ByteArray → Option Nat
  pages : F → ByteArray → Nat → Option (Nat → UInt8)

variable {F : Type} {os : OS F} {file : F} {disk mem : ByteArray} {n : Nat}

/-- Default options have no explicit length and offset zero. For a
zero-length slice the Unix mapping still requests at least one byte. -/
def mapMut (os : OS F) (file : F) (disk : ByteArray) : Option ByteArray := do
  let len ← os.fileLen file disk
  guard (len < 2^63)
  let read ← os.pages file disk (max len 1)
  return ⟨Array.ofFn fun i : Fin len => read i.val⟩

/-- Only successful external operations have postconditions. No
constraint on a page beyond EOF, even if the OS makes it readable. -/
structure Stable (os : OS F) (file : F) : Prop where
  measured : ∀ d k, os.fileLen file d = some k → k = d.size
  shared : ∀ d k read, os.pages file d k = some read →
    ∀ i, i < k → i < d.size → d.data[i]? = some (read i)

/-- In particular this discharges the separate spans premise of
DriverMappedBytes.whole for an Ops.mmap implemented by mapMut. -/
theorem spans (stable : Stable os file) (mapped : mapMut os file disk = some mem) :
    mem.size = disk.size ∧ ∀ i < mem.size, mem.data[i]? = disk.data[i]? := by
  simp only [mapMut,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at mapped
  obtain ⟨k,len,_,_,read,pages,rfl⟩ := mapped
  have measured := stable.measured _ _ len
  have size : (⟨Array.ofFn fun i : Fin k => read i.val⟩ : ByteArray).size = k :=
    Array.size_ofFn
  refine ⟨size.trans measured,?_⟩
  intro i hi
  rw [size] at hi
  rw [stable.shared _ _ _ pages i (by omega) (by omega)]
  simp [hi]

/-- The restricted post-settlement path has no retained map or tail,
and is below both PRODUCTION.populate_min_bytes and late_fallocate_min_bytes.
None also covers requests outside this projection. -/
def acquire (os : OS F) (file : F) (sym total : Nat) : Option ByteArray := do
  guard (0 < total ∧ total < 65536)
  let current ← os.metadata file
  guard (current = 0)
  let d ← os.extend file total
  guard (sym ≤ total)
  let b ← mapMut os file d
  guard (total ≤ b.size)
  return b.extract 0 total

/-- set_len on an empty regular file. No successful allocation, file
length query or page access is implied by this contract. -/
structure EmptyExtension (os : OS F) (file : F) : Prop where
  length : ∀ k d, os.extend file k = some d → d.size = k
  exposed : ∀ k d, os.extend file k = some d → ∀ i < k, d.data[i]? = some 0

theorem initial (stable : Stable os file) (extension : EmptyExtension os file)
    (empty : os.metadata file = some 0) (extended : os.extend file n = some disk)
    (mapped : mapMut os file disk = some mem) {sym : Nat}
    (small : 0 < n ∧ n < 65536) (splitAt : sym ≤ n) :
    disk.size = n ∧ mem.size = n ∧ mem = zeros n ∧
    acquire os file sym n = DriverFreshZeros.mapped mem.size n [] := by
  obtain ⟨span,reads⟩ := spans stable mapped
  have len := extension.length _ _ extended
  have cap := span.trans len
  have zero : mem = zeros n := by
    apply ByteArray.ext
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < n
    · rw [reads i (by omega),extension.exposed _ _ extended i hi]
      simp [zeros,hi]
    · have size : mem.data.size = n := cap
      simp [zeros,hi,Array.getElem?_eq_none (show mem.data.size ≤ i by omega)]
  refine ⟨len,cap,zero,?_⟩
  rw [DriverFreshZeros.mapped_eq (Nat.le_of_eq cap.symm) (by simp)]
  simp [acquire,small,empty,extended,splitAt,mapped,guard,cap]
  rw [zero]
  simpa using DriverFreshZeros.gap (n := n) (len := n) (jobs := []) (off := 0) (by omega)
    (by simp [DriverFreshZeros.Gap])

variable {T : Types} {ε G P R D L : Type} {c : Calls T}
  {x : T.Settings} {us : List T.Object} {b : T.Binding}
  {shape : T.Shape} {addr : T.Addresses}

/-- The native extent is queried before any file operation. Preserve
the original Sites everywhere except the fresh projection. -/
structure Input (L F : Type) where
  os : OS F
  handle : L → F
  total : L → Option Nat
  sym : L → Nat

def install (r : Sites T ε G P R D L) (i : Input L F) (failure : L → ε) :
    Sites T ε G P R D L :=
  { r with fresh := fun l =>
      match i.total l >>= acquire i.os (i.handle l) (i.sym l) with
      | some view => .ok view
      | none => .error (failure l) }

/-- The mapping obligations of Output, indexed by the actual slice.
No premise mentions the result of Sites.fresh or any later operation. -/
structure Fields (r : Sites T ε G P R D L) (l : L) (size : Nat) (mem : ByteArray) : Prop where
  exactSize : mem.size = size
  covers : size ≤ mem.size
  touch : ∀ j ∈ ([] : List Nat), j < mem.size
  mapped : (r.fresh l).toOption = DriverFreshZeros.mapped mem.size size []
  fresh : r.fresh l = .ok (zeros size)

theorem writer (w : Writers c x us b shape addr)
    (r : Sites T ε G P R D L) (i : Input L F) (failure : L → ε) (l : L)
    (wire : i.total l = c.extent x us b (c.sections shape) addr)
    (stable : Stable i.os (i.handle l)) (extension : EmptyExtension i.os (i.handle l))
    (empty : i.os.metadata (i.handle l) = some 0)
    (extended : i.os.extend (i.handle l) w.size = some disk)
    (mapped : mapMut i.os (i.handle l) disk = some mem)
    (small : 0 < w.size ∧ w.size < 65536) (splitAt : i.sym l ≤ w.size) :
    disk.size = w.size ∧ mem = zeros w.size ∧
    Fields (install r i failure) l w.size mem := by
  obtain ⟨len,cap,zero,view⟩ := initial stable extension empty extended mapped small splitAt
  have init := DriverFreshZeros.mapped_eq (Nat.le_of_eq cap.symm) (touches := []) (by simp)
  have ok : (install r i failure).fresh l = .ok (zeros w.size) := by
    simp [install,wire,w.extent,view,init]
  exact ⟨len,zero,cap,Nat.le_of_eq cap.symm,by simp,by rw [ok,init]; rfl,ok⟩

/-- The only successes needed are the four external returns on this
handle. Even the length returned by file_len is left unspecified. -/
theorem fromOS (w : Writers c x us b shape addr)
    (r : Sites T ε G P R D L) (i : Input L F) (failure : L → ε) (l : L)
    (wire : i.total l = c.extent x us b (c.sections shape) addr)
    (stable : Stable i.os (i.handle l)) (extension : EmptyExtension i.os (i.handle l))
    (empty : i.os.metadata (i.handle l) = some 0)
    (extended : i.os.extend (i.handle l) w.size = some disk)
    {k : Nat} (measured : i.os.fileLen (i.handle l) disk = some k)
    {read : Nat → UInt8} (pages : i.os.pages (i.handle l) disk w.size = some read)
    (small : 0 < w.size ∧ w.size < 65536) (splitAt : i.sym l ≤ w.size) :
    ∃ view, mapMut i.os (i.handle l) disk = some view ∧
      view.size = disk.size ∧ view = zeros w.size ∧
      Fields (install r i failure) l w.size view := by
  have size := (stable.measured _ _ measured).trans (extension.length _ _ extended)
  subst k
  have valid : w.size < 2^63 := by omega
  have len : max w.size 1 = w.size := by omega
  let view : ByteArray := ⟨Array.ofFn fun j : Fin w.size => read j.val⟩
  have mapped : mapMut i.os (i.handle l) disk = some view := by
    simp [mapMut,measured,valid,guard,len,pages,view]
  obtain ⟨_,zero,fields⟩ := writer w r i failure l wire stable extension empty extended mapped
    small splitAt
  exact ⟨view,mapped,(spans stable mapped).1,zero,fields⟩

/-- Partially apply the real constructor. Its remaining arguments start
at Output.bounded. No writer or identification result is discharged here. -/
def Fields.output {r : Sites T ε G P R D L} {p : Prepared c x us} {a : R} {d : D}
    (binding : r.postBinding d = r.binding a) (objects : r.postObjects d = us)
    (plan : Layout c x (r.postObjects d) (r.postBinding d) p.classes (c.kept p.dropped))
    (native : L) (checked : r.checked d = (r.layout d).bind r.emit)
    (assigned : r.layout d = .ok native)
    (jobs : Writers c x us (r.binding a) plan.frames plan.addresses)
    (staticImage : jobs.two = []) (noFrames : jobs.three = [])
    (frames : r.frames native = plan.frames) (addresses : r.addresses native = plan.addresses)
    (buffer : r.buffer native = (do
      let z ← r.fresh native
      let u ← r.content native z
      let t ← r.tables native u
      r.headers native t))
    (fields : Fields r native jobs.size mem) :=
  Output.mk (p := p) binding objects plan native checked assigned jobs staticImage noFrames
    frames addresses buffer mem.size [] fields.covers fields.touch fields.mapped

#print axioms Fields.output
#print axioms fromOS

#print axioms spans
#print axioms initial
#print axioms writer
end DriverFreshCapacity
