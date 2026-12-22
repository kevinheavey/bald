import LinkArchiveSelected
import LinkArchiveExternal

/-! Form the unfiltered archive directory in declaration order.
A reference, a COMMON upgrade and a definition use the same original
spelling. Slot-based local identities stay out of the directory. -/
open Aeneas Aeneas.Std Result ArchiveProbe LinkResolve LinkObjects
namespace LinkReference.Archive
set_option maxHeartbeats 3400000

def Hashes.query (f : Hashes) (k : Nat) := f.route (bytesOfKey k)

theorem Hashes.physical (f : Hashes) {xs : List Nat} (bytes : ∀ b ∈ xs, b < 256) :
    f.query (LinkObjects.key xs) = f.route xs := by rw [query,bytes_of_key bytes]

structure Flags where
  multi : Nat → Keys.Stamp → Bool
  dup : Nat → Keys.Stamp → Bool

def providers (i : Input) :=
  ((i.archive.flatMap Object.defs).map Defn.key).filter external

def fromInput (i : Input) (f : Hashes) (flags : Flags) : Catalog :=
  ⟨(providers i).map f.query,flags.multi,flags.dup⟩

def uses (i : Input) (k : Nat) :=
  ∃ o ∈ i.regular ++ i.archive,
    (∃ x ∈ o.defs, x.key = k) ∨ (∃ x ∈ o.refs, x.key = k)

def Unambiguous (i : Input) (f : Hashes) : Prop :=
  ∀ a b, uses i a → uses i b → external a → external b →
    (f.query a).shard = (f.query b).shard →
    (f.query a).stamp = (f.query b).stamp → a = b

def probeKey (f : Hashes) (table : LazyTable) (k : Nat) : Result (Option Std.Usize) := do
  if external k then
    let q := f.query k
    LazyTable.Insts.Bald_resolve_namesKeyProbe.key table q.hash q.stamp.confirm q.len
  else ok none

def Catalog.id (t : Catalog) (f : Hashes) (k : Nat) :=
  if external k then t.result (f.query k) else none

variable {i : Input} {f : Hashes} {t : Catalog} {table : LazyTable} {flags : Flags}
    {a b k : Nat} {n : Std.Usize} {o : Object} {d : Demand} {live : List Object}

theorem used (sub : live ⊆ i.regular ++ i.archive) (h : d ∈ demands i.mode live) :
    uses i d.ref.key := by
  obtain ⟨mem,kind⟩ := demand_iff.mp h
  refine ⟨d.owner,sub mem,?_⟩
  rcases kind with ⟨_,ref⟩ | ⟨_,_,_,x,hx,eq,_⟩
  · exact .inr ⟨_,ref,rfl⟩
  · exact .inl ⟨_,hx,eq⟩

theorem Catalog.Fits.probe (fit : t.Fits) (built : t.Built table) (f : Hashes) (k : Nat) :
    probeKey f table k = ok (t.id f k) := by
  cases ext : external k <;> simp [probeKey,id,ext,fit.read built]

theorem assigned {f : Hashes} (hit : t.id f k = some n) :
    external k ∧ t.present (f.query k) ∧ t.candidate (f.query k) = n := by
  unfold Catalog.id at hit
  split at hit
  · rename_i ext
    refine ⟨ext,?_,by simp [Catalog.candidate,hit]⟩
    unfold Catalog.result at hit
    split at hit
    · assumption
    · contradiction
  · contradiction

theorem Catalog.Fits.slot (fit : t.Fits) (hit : t.id f k = some n) :
    0 < n.val ∧ n.val ≤ t.capacity := by
  obtain ⟨_,mem,rfl⟩ := assigned hit
  have pos := (fit.positive _).mpr mem
  exact ⟨pos,(fit.ranged _ pos).2.2⟩

theorem Unambiguous.same (ok : Unambiguous i f) (fit : t.Fits)
    (left : uses i a) (right : uses i b) (ha : t.id f a = some n) (hb : t.id f b = some n) :
    a = b := by
  obtain ⟨ext,ma,eq⟩ := assigned ha
  obtain ⟨ext',mb,eq'⟩ := assigned hb
  obtain ⟨shard,stamp⟩ := fit.unique ((fit.positive _).mpr ma) ((fit.positive _).mpr mb)
    (eq.trans eq'.symm)
  exact ok _ _ left right ext ext' shard stamp

theorem provider {x : Defn} (member : o ∈ i.archive) (defn : x ∈ o.defs)
    (named : external k) (eq : x.key = k) :
    ∃ n, (fromInput i f flags).id f k = some n := by
  have mem : k ∈ providers i := List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨_,List.mem_flatMap.mpr ⟨o,member,defn⟩,eq⟩,named⟩
  have hit : f.query k ∈ (fromInput i f flags).routes := List.mem_map_of_mem mem
  simp [Catalog.id,named,Catalog.result,Catalog.registered hit]

end LinkReference.Archive
