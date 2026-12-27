import IncrementalElfHistory
import CacheClaims

/-! The stream 92 boundary is CacheClaims.Read (CacheStage.opened for the
translated loader). The relation need not determine every header field here.
We prove it determines everything passed to our projection, including every
entry's individual permission bits. -/
namespace IncrementalElf.Persisted
open CacheImage CacheClaims

def pack (d : Bytes) : ByteArray := ⟨(d.map fun b => UInt8.ofBitVec b.bv).toArray⟩

def unpack (d : ByteArray) : Bytes := d.data.toList.map fun b => ⟨b.toBitVec⟩

theorem unpack_pack (d : Bytes) : unpack (pack d) = d := by
  simp only [unpack,pack,List.toList_toArray,List.map_map]
  exact List.map_id d

structure Format where
  hash : Checksum
  exe : Nat
  symbol : Nat
  align : Nat

def Format.read (f : Format) := Read f.hash f.exe f.symbol f.align

structure View where
  strict : Nat
  rename : Nat
  churn : Nat
  output : List Nat
  notes : Bytes
  inputs : List (Option Known)

def view (l : Loaded) : View :=
  ⟨l.header.strict,l.header.rename,l.header.churn,l.header.output,l.notes,l.inputs⟩

variable {f : Format} {d : Bytes} {l k : Loaded}

private theorem sameRow {i x y}
    (a : RowRead f.hash f.symbol f.align d i x) (b : RowRead f.hash f.symbol f.align d i y) :
    x = y := by
  obtain ⟨r,hr,_,a⟩ := a
  obtain ⟨s,hs,_,b⟩ := b
  obtain rfl := row_unique hr hs
  split at a <;> rename_i h <;> simp only [h,↓reduceIte] at b
  · obtain ⟨_,⟨u,n,t,p⟩,rfl,hu,hn,ht,hp⟩ := a
    obtain ⟨_,⟨v,m,w,q⟩,rfl,hv,hm,hw,hq⟩ := b
    simp only at hu hn ht hp hv hm hw hq
    subst u v
    have eq : ∀ a b : Bool, (a = true ↔ b = true) → a = b := by decide
    rw [eq n m (hn.trans hm.symm),eq t w (ht.trans hw.symm),eq p q (hp.trans hq.symm)]
  · exact a.trans b.symm

theorem determined (a : f.read d l) (b : f.read d k) : view l = view k := by
  have count := a.count.trans ((a.holds.count.symm.trans b.holds.count).trans b.count.symm)
  have inputs : l.inputs = k.inputs := by
    apply List.ext_getElem count
    intro i hi hj
    exact sameRow (f := f) (a.inputs i _ (List.getElem?_eq_getElem hi))
      (b.inputs i _ (List.getElem?_eq_getElem hj))
  have notes : l.notes = k.notes := by
    rw [a.notes,b.notes]
    simp only [notesOf,← a.holds.notesAt,← b.holds.notesAt,
      ← a.holds.notesLength,← b.holds.notesLength]
  unfold view
  rw [inputs,notes,← a.holds.strict,← b.holds.strict,← a.holds.rename,← b.holds.rename,
    ← a.holds.churn,← b.holds.churn,← a.holds.output,← b.holds.output]

variable {F N S : Type}

/-- Relational specification of reopening, not an implementation of mmap.
A missing read has no retained state. Every possible read gives the same answer. -/
noncomputable def reopen (f : Format) (project : View → Option (Retained F N)) : Reader F N :=
  fun b => open Classical in
    if h : ∃ l, f.read (unpack b) l then project (view h.choose) else none

variable {project : View → Option (Retained F N)}

theorem reopened (a : f.read d l) : reopen f project (pack d) = project (view l) := by
  unfold reopen
  split
  · rename_i h
    have raw : f.read (unpack (pack d)) l := by rw [unpack_pack]; exact a
    exact congrArg project (determined h.choose_spec raw)
  · rename_i h
    exact False.elim (h ⟨l,by rw [unpack_pack]; exact a⟩)

def publish {c : Contents} {a : Revision F N S}
    (image : Image f.hash f.exe f.symbol f.align c d)
    (fields : project (view (whole c)) = some ⟨a.cache,a.layout,a.record⟩) :
    Publication (reopen f project) a :=
  ⟨pack d,(reopened (f := f) (reads_back image)).trans fields⟩

/-- A bad notes seal rules out even the first patch from these bytes,
independently of any valid rows. No collision assumption is needed. -/
theorem bad_seal (empty : ∀ v : View, v.notes = [] → project v = none)
    (bad : (f.hash (part d (num d 72 8) (num d 80 8))).toNat ≠ num d 40 4) :
    reopen f project (pack d) = none := by
  by_cases h : ∃ l, f.read d l
  · obtain ⟨l,r⟩ := h
    rw [reopened r]
    apply empty
    change l.notes = []
    rw [r.notes,ite_eq_right]
    simp only [notesOf,← r.holds.notesAt,← r.holds.notesLength,bad,and_false,not_false_eq_true]
  · unfold reopen
    split
    · rename_i r
      rw [unpack_pack] at r
      contradiction
    · rfl

#print axioms determined
#print axioms reopened
#print axioms publish
#print axioms bad_seal
end IncrementalElf.Persisted
