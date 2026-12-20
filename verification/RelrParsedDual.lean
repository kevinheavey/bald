import RelrParsedHistory
import RelrDualDisk

/-!
Recover the dual RELR + RELA state from the strict ELF64 reader. No
relocation list, dynamic offsets, or layout safety premises are supplied
by the caller. Explicit rows retain the order and addends in the file.
-/
namespace Relr.Elf.Metadata

open Mapping FileHistory Store MappedHistory History Refinement Mixed

variable {b : ByteArray} {e : Parsed} {ts : Tags} {fs : List Field}
  {t : Table} {anchor : Nat} {out : List Observation}

private theorem valid_octets (xs : List Nat) (h : ∀ x ∈ xs, x < 256) :
    value xs < 256 ^ xs.length ∧ octets xs.length (value xs) = xs := by
  induction xs with
  | nil => simp [value,octets]
  | cons x xs ih =>
    obtain ⟨bound,tail⟩ := List.forall_mem_cons.mp h
    obtain ⟨fit,ok⟩ := ih tail
    rw [List.length_cons, value, Nat.pow_succ, octets]
    rw [show (x + 256 * value xs) % 256 = x by omega,
      show (x + 256 * value xs) / 256 = value xs by omega,ok]
    exact ⟨by omega,rfl⟩

theorem file_octets (b : ByteArray) (a n : Nat) :
    ∀ x ∈ read (bytes b) a n, x < 256 := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  unfold bytes
  split
  · rename_i h
    exact (b.get _ h).toNat_lt_size
  · decide

theorem number_octets (b : ByteArray) (a n : Nat) :
    number b a n < 256^n ∧ octets n (number b a n) = read (bytes b) a n := by
  have h := valid_octets _ (file_octets b a n)
  rw [read_length] at h
  exact h

private theorem read_append (f : File) (a n m : Nat) :
    read f a (n+m) = read f a n ++ read f (a+n) m := by
  simp [Store.read, List.range_add, List.map_map, Function.comp_def, Nat.add_assoc]

def pair (b : ByteArray) (t : Table) (i : Nat) :=
  let p := atRow t 8 i
  (number b p 8, number b (p+16) 8)

def pairs (b : ByteArray) (t : Table) :=
  (List.range (t.size / 24)).map (pair b t)

theorem bounded (b : ByteArray) (t : Table) : Dual.Representable (pairs b t) := by
  intro r mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨(number_octets b _ 8).1,(number_octets b _ 8).1⟩

private theorem encode_step (r : Nat × Nat) (rs : Dual.Rows) : Dual.encodeRela (r::rs) =
    octets 8 r.1 ++ (octets 8 8 ++ (octets 8 r.2 ++ Dual.encodeRela rs)) := rfl

private theorem packed_row (b : ByteArray) (p : Nat) (tail : List Nat)
    (typ : number b (p+8) 8 = 8) :
    octets 8 (number b p 8) ++ (octets 8 8 ++ (octets 8 (number b (p+16) 8) ++ tail)) =
    read (bytes b) p 8 ++ (read (bytes b) (p+8) 8 ++ (read (bytes b) (p+16) 8 ++ tail)) := by
  have info := (number_octets b (p+8) 8).2
  rw [typ] at info
  rw [info,(number_octets b p 8).2,(number_octets b (p+16) 8).2]

private theorem rows_exact (b : ByteArray) (t : Table) (i n : Nat)
    (typ : ∀ j, i ≤ j → j < i+n → number b (atRow t 8 j+8) 8 = 8) :
    Dual.encodeRela ((List.range' i n).map (pair b t)) = read (bytes b) (atRow t 8 i) (24*n) := by
  induction n generalizing i with
  | zero => simp [Dual.encodeRela, Dual.triples, serialize,Store.read]
  | succ n ih =>
    have step : atRow t 8 (i+1) = atRow t 8 i + 24 := by
      change t.offset+(i+1)*24 = t.offset+i*24+24
      omega
    have more := ih (i+1) (by intro j l h; exact typ j (by omega) (by omega))
    rw [step] at more
    rw [List.range'_succ, List.map_cons, encode_step, more]
    rw [show 24*(n+1) = 8+(8+(8+24*n)) by omega, read_append,
      read_append _ _ 8 (8+24*n), read_append _ _ 8 (24*n)]
    exact packed_row _ _ _ (typ i (by omega) (by omega))

theorem Sound.residual_bytes (s : Sound b e ts) (w : e.width = 8) (h : e.other = some t) :
    payload b e.other = Dual.encodeRela (pairs b t) := by
  have spec := s.other
  rw [w, h, otherSpec, ite_eq_right (by decide), TableSpec] at spec
  have good := s.relative t h
  rw [w] at good
  rw [h,payload,pairs,List.range_eq_range',rows_exact _ _ _ _ (fun j _ hi => good j (by
    change j < t.size / 24; omega)),show 24*(t.size/24) = t.size by omega]
  rfl

theorem Sound.residual_ops (s : Sound b e ts) (m : Manifest b e fs) (h : e.other = some t) :
    e.ops = (packedSites fs).map (fun p => Action.mk p none) ++
      (pairs b t).map (fun r => Action.mk r.1 (some r.2)) := by
  rw [s.operations, relrActions, m.width, m.sites, h]
  simp only [residual, Option.map_some, Option.getD_some, actionsAt, pairs, List.map_map]
  rfl


private theorem expected_cover (fs : List Field) :
    ∀ p ∈ (expected fs).map Action.site, p ∈ fields fs := by
  unfold fields
  induction fs with
  | nil => simp [expected]
  | cons f fs ih =>
    intro p hp
    cases hk : f.kind <;> simp only [expected,hk,List.map_cons,List.mem_cons] at hp ⊢
    · exact Or.inr (ih p hp)
    · exact hp.imp id (ih p)
    · exact hp.imp id (ih p)

private theorem valid_dual {d : Dual.Layouts} {p : Dual.Plan}
    (m : Manifest b e fs) (c : Checkpoint b e fs d.relr)
    (left : p.relr = plan b e fs d.relr) (right : Dual.Representable p.rela)
    (slots : d.relr.fields = fields fs) (same : p.actions = e.ops) : Dual.Valid d p := by
  have perm := (permutation 8 _ _ _ m.mixed).map Action.site
  rw [← same, Dual.action_sites] at perm
  refine ⟨left.symm ▸ c.valid, right, ?_, perm.nodup_iff.mpr (unique 8 (by decide) fs (intervals _ _ m.sep))⟩
  rw [slots]
  exact fun x hx => expected_cover fs _ (perm.mem_iff.mp hx)

def layouts (b : ByteArray) (e : Parsed) (fs : List Field) : Dual.Layouts :=
  ⟨toMap b e fs (delta b e 36) (delta b e 35),
    e.dynamic.vaddr + delta b e 7, e.dynamic.vaddr + delta b e 8, region e⟩

def initial (b : ByteArray) (e : Parsed) (fs : List Field) : Dual.Plan :=
  ⟨plan b e fs (layouts b e fs).relr, (e.other.map (pairs b)).getD []⟩

/-- Both witnesses are executable projections of the input bytes. -/
theorem recovered (ok : audit b fs true true anchor = .ok (e,out)) (w : e.width = 8)
    (other : e.other.isSome) :
    let d := layouts b e fs
    let p := initial b e fs
    Dual.Static d ∧ Dual.Ready d p (bytes b) ∧ p.actions = e.ops := by
  simp only [initial]
  obtain ⟨t,ht⟩ := Option.isSome_iff_exists.mp other
  obtain ⟨ts,s⟩ := parse_sound (audit_sound ok).1
  obtain ⟨m,has⟩ := manifest ok w
  have c := checkpoint_at s m has
  have spec := s.other
  rw [w,ht,otherSpec,ite_eq_right (by decide),TableSpec] at spec
  have a := readback (t := t) s m spec.1 spec.2.1 spec.2.2.2.2.1 (by decide)
  let d := layouts b e fs
  simp only [ht, Option.map_some, Option.getD_some]
  let p : Dual.Plan := ⟨plan b e fs d.relr, pairs b t⟩
  have same : p.actions = e.ops := by
    rw [s.residual_ops m ht, Dual.Plan.actions]
    exact congrArg (fun xs => xs.map (fun x => Action.mk x none) ++
      (pairs b t).map (fun r => Action.mk r.1 (some r.2))) (m.sorted d.relr)
  have rep : Dual.Valid d p := valid_dual m c rfl (bounded b t) rfl same
  have encoded := s.residual_bytes w ht
  rw [ht] at encoded
  exact ⟨⟨c.check,a.check,c.reserved,m.separate⟩,
    ⟨rep,⟨c.tagged,a.address,a.length⟩,c.visible,a.visible,c.opened,a.contents.trans encoded⟩,
    same⟩

/-- Recover the initial physical state of the mixed-history theorem.
The two tables need not be adjacent or sorted relative to one another. -/
theorem dual_exact (ok : audit b fs true true anchor = .ok (e,out)) (w : e.width = 8)
    (other : e.other.isSome) :
    ∃ d p, Dual.Static d ∧ Dual.Ready d p (bytes b) ∧ d.relr.size = b.size ∧
      d.relr.segments = e.segments ∧ d.relr.fields = fs.map Field.site ∧
      d.region = region e ∧ p.actions = e.ops := by
  obtain ⟨static, ready, ops⟩ := recovered ok w other
  exact ⟨_, _, static, ready, rfl, rfl, rfl, rfl, ops⟩

theorem dual (ok : audit b fs true true anchor = .ok (e,out)) (w : e.width = 8)
    (other : e.other.isSome) :
    ∃ d p, Dual.Static d ∧ Dual.Ready d p (bytes b) ∧ d.relr.size < 2^64 ∧
      d.relr.segments = e.segments ∧ d.relr.fields = fs.map Field.site ∧
      d.region = region e ∧ p.actions = e.ops := by
  obtain ⟨d,p,static,ready,size,rest⟩ := dual_exact ok w other
  obtain ⟨_,s⟩ := parse_sound (audit_sound ok).1
  exact ⟨d,p,static,ready,by rw [size]; exact s.small,rest⟩

end Relr.Elf.Metadata
