import RelrReplay

/-! RELA tag lookup and the two production publication sequences.
Derive the room for `at + 8` from the current dynamic segment. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted
open decode Edit Reader Replay alloc.vec

namespace Residual
structure Fields where
  address : Nat
  size : Nat
  count : Option Nat

def publish (t : Fields) (a : Area) (n : Nat) (bytes : List Nat) : Queue :=
  put a.offset.val bytes ++ [(t.address, octets 8 a.vaddr.val), (t.size, octets 8 a.used.val)] ++
    (match t.count with
    | none => []
    | some p => [(p, octets 8 n)])

end Residual

namespace Mixed
abbrev Tag := Std.U64 × Std.U64

structure Source where
  address : Tag
  size : Tag
  number : Option Tag

def Source.fields (t : Source) : Residual.Fields :=
  ⟨t.address.1.val + 8, t.size.1.val + 8, t.number.map fun x => x.1.val + 8⟩

def Source.tagged (t : Source) := (t.address.2, t.size.2)
def Source.count (t : Source) := t.number.map Prod.snd

def expected (img : Image) : Option Source := do
  let d ← img.parsed.dynamic
  let a ← entry d 7#u64
  let z ← entry d 8#u64
  some ⟨a, z, entry d 0x6ffffff9#u64⟩

def lookup (img : Image) : Result (Option Source) := do
  match img.parsed.dynamic with
  | none => ok none
  | some d =>
    let addr ← d.get 7#u64
    let size ← d.get 8#u64
    let count ← d.get 0x6ffffff9#u64
    ok (do
      let a ← addr
      let z ← size
      some ⟨a, z, count⟩)

theorem lookupEq (img : Image) : lookup img = ok (expected img) := by
  unfold lookup expected
  cases img.parsed.dynamic <;> simp [dynamicGet]

#print axioms lookupEq

theorem addrTag : IScalar.hcast .U64 DT_RELA = 7#u64 := by rw [DT_RELA]; rfl
theorem sizeTag : IScalar.hcast .U64 DT_RELASZ = 8#u64 := by rw [DT_RELASZ]; rfl
theorem countTag : IScalar.hcast .U64 DT_RELACOUNT = 0x6ffffff9#u64 := by rw [DT_RELACOUNT]; rfl

theorem sourceEntries (img : Image) (src : Source) (found : expected img = some src) :
    ∃ d, img.parsed.dynamic = some d ∧ entry d 7#u64 = some src.address ∧
      entry d 8#u64 = some src.size ∧ entry d 0x6ffffff9#u64 = src.number := by
  cases hd : img.parsed.dynamic with
  | none => simp [expected, hd] at found
  | some d =>
    cases ha : entry d 7#u64 with
    | none => simp [expected, hd, ha] at found
    | some a =>
      cases hz : entry d 8#u64 with
      | none => simp [expected, hd, ha, hz] at found
      | some z =>
        simp [expected, hd, ha, hz] at found
        subst src
        exact ⟨d, rfl, ha, hz, rfl⟩

def TagRoom (img : Image) : Prop :=
  ∀ d, img.parsed.dynamic = some d → ∀ k x, entry d k = some x → x.1.val + 8 < 2^64

private theorem rowBound (s : Bytes) (p n : Nat) (h : p + n*16 ≤ s.val.length)
    (small : s.val.length + 16 < 2^64) (x : Reader.Entry) (mem : x ∈ Reader.rows s p n) :
    x.1.val + 8 < 2^64 := by
  induction n generalizing p with
  | zero => simp [Reader.rows] at mem
  | succ n ih =>
    rw [Reader.rows] at mem
    split at mem
    · contradiction
    · rcases List.mem_cons.mp mem with rfl | later
      · change (BitVec.ofNat 64 p).toNat + 8 < 2^64
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        omega
      · exact ih (p+16) (by omega) later

theorem tagRoom (s : Bytes) (small : s.val.length + 16 < 2^64)
    (room : DirectoryRoom s (programs s)) : TagRoom (imageFromBytes s) := by
  intro d hd k x hx
  simp [imageFromBytes, directory] at hd
  obtain ⟨seg, hs, rfl⟩ := hd
  simp only [entry, Option.map_eq_some_iff] at hx
  obtain ⟨r, hr, rfl⟩ := hx
  have mem := List.mem_of_find?_eq_some hr
  simp only [Reader.pack] at mem
  split at mem
  · rw [Vec.from_val] at mem
    exact rowBound _ _ _ (by have := room seg hs; omega) small r mem
  · simp [Vec.new] at mem

-- The missing-entry branch leaves the queue untouched.
theorem setMissing (img : Image) (w : Writes) (k : Std.I64) (v : Std.U64)
    (absent : (img.parsed.dynamic.bind fun d => entry d (IScalar.hcast .U64 k)) = none) :
    ∃ msg, set_tag img w k v = ok (.Err msg, w) := by
  cases hd : img.parsed.dynamic with
  | none =>
    simp [set_tag, Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref,
      hd, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some d =>
    rw [hd, Option.bind_some] at absent
    simp [set_tag, Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref,
      hd, core.result.Result.Insts.CoreOpsTry.branch, lift, dynamicGet, absent,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

-- Only the checked build uses the addition hypothesis.
set_option linter.unusedSimpArgs false in
theorem setTag (img : Image) (w : Writes) (k : Std.I64) (v : Std.U64)
    (d : decode.Dynamic) (hd : img.parsed.dynamic = some d) (x : Tag)
    (found : entry d (IScalar.hcast .U64 k) = some x) (safe : TagRoom img)
    (room : w.bytes.val.length < Std.Usize.max) :
    ∃ w', set_tag img w k v = ok (.Ok (), w') ∧
      queue w' = queue w ++ [(x.1.val+8, octets 8 v.val)] := by
  obtain ⟨p, old⟩ := x
  obtain ⟨add, eq⟩ := add64 p 8#u64 (safe d hd _ _ found)
  obtain ⟨data, cv, bytesEq⟩ := returned (copyWord (core.num.U64.to_le_bytes v))
  obtain ⟨out, run, q⟩ := returned (enqueue w (p.wrapping_add 8#u64) data room)
  refine ⟨out, ?_, ?_⟩
  · simp [set_tag, Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref,
      hd, core.result.Result.Insts.CoreOpsTry.branch, lift, dynamicGet, found, add, cv, run]
  · simp [q, Edit.bytes, bytesEq, Edit.unsigned, put, eq, octets]

#print axioms setTag
#print axioms setMissing
#print axioms tagRoom

theorem sparseTags (img : Image) (w : Writes) (a : Area) (n : Std.U64)
    (src : Source) (found : expected img = some src) (c : Tag) (cnt : src.number = some c)
    (safe : TagRoom img) (room : w.bytes.val.length + 2 ≤ Std.Usize.max) :
    ∃ out, publish_sparse img w a n = ok (.Ok (), out) ∧
      queue out = queue w ++ [(src.fields.size, octets 8 a.used.val), (c.1.val+8, octets 8 n.val)] := by
  obtain ⟨d, hd, _, hz, hn⟩ := sourceEntries img src found
  obtain ⟨u, sz, hu⟩ := setTag img w DT_RELASZ a.used d hd src.size (by rw [sizeTag, hz]) safe (by omega)
  have len := congrArg List.length hu
  simp at len
  obtain ⟨v, num, hv⟩ := setTag img u DT_RELACOUNT n d hd c (by rw [countTag, hn, cnt]) safe (by omega)
  exact ⟨v, by simp [publish_sparse, Area.impl.used, sz, num, core.result.Result.Insts.CoreOpsTry.branch],
    by simp [Source.fields, hv, hu]⟩

theorem fullTable (img : Image) (w : Writes) (a : Area) (o : Ordered) (v : Vec Std.U8)
    (src : Source) (found : expected img = some src) (ser : serialize_rows o.records = ok v)
    (full : a.with_used (UScalar.cast .U64 v.len) = ok none) :
    publish_whole img w a o = ok (.Err (toStr "the moved .rela.dyn is full"), w) := by
  obtain ⟨d, hd, _⟩ := sourceEntries img src found
  simp [publish_whole, Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref,
    hd, core.result.Result.Insts.CoreOpsTry.branch, ser, lift, full,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem wholeTags (img : Image) (w : Writes) (area : Area) (o : Ordered)
    (src : Source) (found : expected img = some src) (safe : TagRoom img)
    (v : Vec Std.U8) (ser : serialize_rows o.records = ok v)
    (a : Area) (next : area.with_used (UScalar.cast .U64 v.len) = ok (some a))
    (group : Slice Rela) (prefixEq : o.prefix = ok group)
    (used : a.used.val = v.val.length) (fit : group.len.val < 2^64)
    (room : w.bytes.val.length + 4 ≤ Std.Usize.max) :
    ∃ out, publish_whole img w area o = ok (.Ok a, out) ∧
      queue out = queue w ++ Residual.publish src.fields a group.len.val (Edit.bytes v) := by
  obtain ⟨d, hd, ha, hz, hn⟩ := sourceEntries img src found
  obtain ⟨u, data, hu⟩ := returned (enqueue w a.offset v (by omega))
  have len := congrArg List.length hu
  have one : (put a.offset.val (Edit.bytes v)).length ≤ 1 := by unfold put; split <;> simp
  simp only [queueLength, List.length_append] at len
  obtain ⟨x, addr, hx⟩ := setTag img u DT_RELA a.vaddr d hd src.address (by rw [addrTag, ha]) safe (by omega)
  have len1 := congrArg List.length hx
  simp at len1
  obtain ⟨y, sz, hy⟩ := setTag img x DT_RELASZ a.used d hd src.size (by rw [sizeTag, hz]) safe (by omega)
  have cast : UScalar.cast .U64 v.len = a.used := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq]
    simp [← used]
  simp only [publish_whole, Image.Insts.CoreOpsDerefDerefParsedImage.deref, core.option.Option.as_ref,
    hd, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, lift, Area.impl.offset,
    Area.impl.vaddr, ser, bind_ok, next, data, addr, countTag, dynamicGet, hn]
  cases cnt : src.number with
  | none =>
    exact ⟨y, by simp [core.option.Option.is_some, cast, sz],
      by simp [hy, hx, hu, Residual.publish, Source.fields, cnt]⟩
  | some c =>
    have len2 := congrArg List.length hy
    simp at len2
    obtain ⟨z, num, hz'⟩ := setTag img y DT_RELACOUNT (UScalar.cast .U64 group.len) d hd c
      (by rw [countTag, hn, cnt]) safe (by omega)
    have nval : (UScalar.cast .U64 group.len).val = group.len.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt fit
    refine ⟨z, ?_, ?_⟩
    · simp [core.option.Option.is_some, cast, sz, prefixEq, num]
    · simp [hz', hy, hx, hu, Residual.publish, Source.fields, cnt, nval]

#print axioms sparseTags
#print axioms fullTable
#print axioms wholeTags
end Mixed
end Relr.Extracted
