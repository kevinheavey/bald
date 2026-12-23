import LoaderTable

/-! The writer sorts the sites, places their rows, and refuses what the parser would. -/
open Aeneas Aeneas.Std Result ControlFlow bald_elf_incr_loader
set_option linter.unusedSimpArgs false

namespace Loader

theorem wide (x : Std.Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  apply Nat.mod_eq_of_lt
  have := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at this ⊢ <;> omega

section
variable {R T : Type} (inst : core.ops.function.Fn T R (Option Std.U64)) (off : T) (place : R → Option Std.U64)

/-- A site whose row has its offset. -/
def resolve (s : LoaderSite R) : Option Site :=
  match s.row with
  | none => some ⟨s.section, s.ordinal, s.address, none⟩
  | some r => (place r).map fun o => ⟨s.section, s.ordinal, s.address, some o⟩

/-- Every offset the closure gives leaves the one for packed sites alone. -/
def Places : Prop := ∀ r, inst.call off r = ok (place r) ∧ place r ≠ some core.num.U64.MAX

variable {inst off place}

theorem resolve_plain (ok_ : Places inst off place) {s : LoaderSite R} {t : Site} (h : resolve place s = some t) : Plain t := by
  obtain ⟨a, b, c, r⟩ := s
  cases r with
  | none => simp only [resolve, Option.some.injEq] at h; subst h; simp [Plain]
  | some r =>
    simp only [resolve, Option.map_eq_some_iff] at h
    obtain ⟨o, is, rfl⟩ := h
    intro e
    exact (ok_ r).2 (is.trans e)

theorem resolve_pair {s : LoaderSite R} {t : Site} (h : resolve place s = some t) : pair t = (s.section, s.ordinal) := by
  obtain ⟨a, b, c, r⟩ := s
  cases r with
  | none => simp only [resolve, Option.some.injEq] at h; subst h; rfl
  | some r =>
    simp only [resolve, Option.map_eq_some_iff] at h
    obtain ⟨o, _, rfl⟩ := h
    rfl

theorem extend (v : alloc.vec.Vec Std.U8) (s : Slice Std.U8) (room : v.val.length + s.val.length ≤ Std.Usize.max) :
    ∃ r, alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s = ok r ∧ r.val = v.val ++ s.val :=
  Straight.result (alloc.vec.Vec.extend_from_slice_spec core.clone.CloneU8 v s (by intros; rfl) (by scalar_tac))

theorem item (ok_ : Places inst off place) (s : LoaderSite R) (ss : List (LoaderSite R))
    (iter : alloc.vec.into_iter.IntoIter (LoaderSite R)) (isi : iter.val = s :: ss) (bytes : alloc.vec.Vec Std.U8)
    (room : bytes.val.length + 24 ≤ Std.Usize.max) :
    ∃ iter' : alloc.vec.into_iter.IntoIter (LoaderSite R), iter'.val = ss ∧
      (resolve place s = none → encode_sites_loop.body inst off iter bytes = ok (.done none)) ∧
      ∀ t, resolve place s = some t → ∃ bytes', encode_sites_loop.body inst off iter bytes = ok (.cont (iter', bytes')) ∧
        bytes'.val = bytes.val ++ layout t := by
  let iter' : alloc.vec.into_iter.IntoIter (LoaderSite R) := .from ss (by have := iter.property; rw [isi] at this; simp at this; omega)
  have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (some s, iter') := by
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i h; rw [isi] at h; cases h
    · rename_i h; rw [isi] at h; cases h; rfl
  have write (o : Std.U64) : ∃ bytes', (do
      let a ← record s.section s.ordinal s.address o
      let s ← lift (Array.to_slice a)
      let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes s
      ok (.cont (iter', bytes1) : ControlFlow _ (Option (alloc.vec.Vec Std.U8)))) = ok (.cont (iter', bytes')) ∧
      bytes'.val = bytes.val ++ (b32 s.section ++ (b32 s.ordinal ++ (b64 s.address ++ b64 o))) := by
    obtain ⟨r, run, is⟩ := record_exact s.section s.ordinal s.address o
    have same : (Array.to_slice r).val = r.val := by simp [Array.to_slice]
    obtain ⟨bytes', more, is'⟩ := extend bytes (Array.to_slice r) (by
      rw [same, r.property]; exact room)
    exact ⟨bytes', by simp only [run, lift, bind_ok, bind_tc_ok, more], by rw [is', same, is]⟩
  refine ⟨iter', by simp [iter'], ?_, ?_⟩
  · intro no
    rw [encode_sites_loop.body]
    refine (Straight.pass next _).trans ?_
    obtain ⟨a, b, c, r⟩ := s
    cases r with
    | none => simp [resolve] at no
    | some r =>
      have none_ : place r = none := by simpa [resolve] using no
      simp only [uncurry, (ok_ r).1, none_, bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual]
  · intro t yes
    rw [encode_sites_loop.body]
    obtain ⟨a, b, c, r⟩ := s
    cases r with
    | none =>
      simp only [resolve, Option.some.injEq] at yes; subst yes
      obtain ⟨bytes', run, is⟩ := write core.num.U64.MAX
      exact ⟨bytes', (Straight.pass next _).trans run, is⟩
    | some r =>
      simp only [resolve, Option.map_eq_some_iff] at yes
      obtain ⟨o, is, rfl⟩ := yes
      obtain ⟨bytes', run, is'⟩ := write o
      refine ⟨bytes', (Straight.pass next _).trans ?_, is'⟩
      simp only [uncurry, (ok_ r).1, is, bind_ok, bind_tc_ok, core.option.Try.branch]
      simpa only [bind_ok, bind_tc_ok] using run

/-- The rows of the remaining sites are appended, unless one of them has no offset; then the parser decides. -/
theorem walk (ok_ : Places inst off place) (ss : List (LoaderSite R))
    (iter : alloc.vec.into_iter.IntoIter (LoaderSite R)) (isi : iter.val = ss) (bytes : alloc.vec.Vec Std.U8)
    (room : bytes.val.length + 24 * ss.length ≤ Std.Usize.max) :
    (none ∈ ss.map (resolve place) ∧ encode_sites_loop inst iter off bytes = ok none) ∨
    ∃ (out : List Site) (all : alloc.vec.Vec Std.U8), ss.map (resolve place) = out.map some ∧ all.val = bytes.val ++ out.flatMap layout ∧
      ∃ p, View.parse all.deref = ok p ∧ encode_sites_loop inst iter off bytes = ok (p.map fun _ => all) := by
  induction ss generalizing iter bytes with
  | nil =>
    have next : alloc.vec.into_iter.IteratorIntoIter.next iter = ok (none, iter) := by
      unfold alloc.vec.into_iter.IteratorIntoIter.next
      split
      · rfl
      · rename_i h; rw [isi] at h; cases h
    obtain ⟨p, run, -⟩ := parse_exact bytes.deref
    refine .inr ⟨[], bytes, rfl, by simp, p, run, ?_⟩
    have body : encode_sites_loop.body inst off iter bytes = ok (.done (p.map fun _ => bytes)) := by
      rw [encode_sites_loop.body]
      refine (Straight.pass next _).trans ?_
      simp only [run, bind_ok, bind_tc_ok]
      cases p <;> simp [core.option.Try.branch, core.option.FromResidual.from_residual]
    rw [encode_sites_loop, loop.eq_def]
    simp only [body, bind_ok, bind_tc_ok]
  | cons s ss ih =>
    simp only [List.length_cons] at room
    obtain ⟨iter', isi', no, yes⟩ := item ok_ s ss iter isi bytes (by omega)
    cases r : resolve place s with
    | none =>
      refine .inl ⟨by simp [r], ?_⟩
      rw [encode_sites_loop, loop.eq_def]
      simp only [no r, bind_ok, bind_tc_ok]
    | some t =>
      obtain ⟨bytes', body, isb⟩ := yes t r
      have len : bytes'.val.length = bytes.val.length + 24 := by rw [isb, List.length_append, layout_length]
      have open_ : encode_sites_loop inst iter off bytes = encode_sites_loop inst iter' off bytes' := by
        rw [encode_sites_loop, loop.eq_def]; simp only [body, bind_ok, bind_tc_ok]; rfl
      rw [open_, List.map_cons, r]
      rcases ih iter' isi' bytes' (by omega) with ⟨bad, run⟩ | ⟨out, all, maps, isa, p, run, is⟩
      · exact .inl ⟨by simp [bad], run⟩
      · exact .inr ⟨t :: out, all, by rw [maps]; rfl, by rw [isa, isb]; simp, p, run, is⟩

theorem pair_lt (p q : Std.U32 × Std.U32) : core.cmp.PartialOrd.lt_body
    (core.tuple.PartialOrdPair.partial_cmp core.cmp.OrdU32.partialOrdInst core.cmp.OrdU32.partialOrdInst) p q =
      ok (decide (rank p < rank q)) := by
  have part (x y : Std.U32) : core.cmp.impls.PartialOrdU32.partial_cmp x y = some (compare x.val y.val) := rfl
  simp only [core.cmp.PartialOrd.lt_body, rank_lt, core.tuple.PartialOrdPair.partial_cmp, liftFun2, lift, part, bind_ok, bind_tc_ok]
  rcases Nat.lt_trichotomy p.1.val q.1.val with h | h | h
  · simp [Nat.compare_eq_lt.mpr h, h]
  · rcases Nat.lt_trichotomy p.2.val q.2.val with k | k | k
    · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_lt.mpr k, h, k]
    · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_eq.mpr k, h, k]
    · simp [Nat.compare_eq_eq.mpr h, Nat.compare_eq_gt.mpr k, h, show ¬ p.2.val < q.2.val by omega]
  · simp [Nat.compare_eq_gt.mpr h, show ¬ p.1.val < q.1.val by omega, show ¬ p.1.val = q.1.val by omega]

/-- Placing the rows keeps the keys. -/
theorem keeps {ss : List (LoaderSite R)} {out : List Site} (h : ss.map (resolve place) = out.map some) :
    out.map (fun t => rank (pair t)) = ss.map fun s => rank (s.section, s.ordinal) := by
  induction ss generalizing out with
  | nil => cases out <;> simp at h ⊢
  | cons s ss ih =>
    cases out with
    | nil => simp at h
    | cons t ts =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      rw [List.map_cons, List.map_cons, ih h.2, resolve_pair h.1]

theorem strict {l : List Nat} (up : l.Pairwise (· ≤ ·)) (once : l.Nodup) : l.Pairwise (· < ·) :=
  (up.and once).imp fun h => Nat.lt_of_le_of_ne h.1 h.2

theorem unwrap {xs ys : List Site} (h : (xs.map some).Perm (ys.map some)) : xs.Perm ys := by
  have := h.filterMap id
  simpa [List.filterMap_map] using this

private theorem sorts : core.slice.Slice.KeyOrder
    (encode_sites.closure.Insts.CoreOpsFunctionFnMutTupleShared0LoaderSitePairU32U32 inst)
    (Pair.Insts.CoreCmpOrd core.cmp.OrdU32 core.cmp.OrdU32) ()
    (fun a b => decide (rank (a.section, a.ordinal) < rank (b.section, b.ordinal))) := by
  refine ⟨⟨fun s => (s.section, s.ordinal), fun _ => rfl, fun a b => ?_⟩, ?_, ?_⟩
  · exact pair_lt _ _
  · intro a b h; simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [decide_eq_false_iff_not] at *; omega

/-- What the writer returns: the directory of the placed sites, sorted by their keys. It refuses when a row has no
offset, when a site is unsound, when two sites share a key, and when the directory is too large to address. -/
theorem written (ok_ : Places inst off place) (sites : alloc.vec.Vec (LoaderSite R)) :
    ∃ o, encode_sites inst sites off = ok o ∧
      (o = none → ∀ out, Good out → (out.map some).Perm (sites.val.map (resolve place)) →
        Std.Usize.max < 16 + 24 * sites.val.length) ∧
      ∀ bytes ∈ o, ∃ out, Good out ∧ Image bytes.val out ∧ (out.map some).Perm (sites.val.map (resolve place)) := by
  obtain ⟨s, sorted, perm, order⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ sites.slice () _ (sorts (inst := inst)))
  unfold encode_sites
  simp only [uncurry, alloc.vec.Vec.deref_mut, lift, bind_ok, bind_tc_ok, sorted]
  let u : alloc.vec.Vec (LoaderSite R) := ⟨s⟩
  have isu : u.val = s.val := rfl
  have perm : s.val.Perm sites.val := perm
  have count : s.val.length = sites.val.length := perm.length_eq
  have lu : (alloc.vec.Vec.len u).val = s.val.length := by simp [isu]
  change ∃ o, (do
    let cf ← core.option.Try.branch ((alloc.vec.Vec.len u).checked_mul 24#usize)
    _) = ok o ∧ _
  have mul := Std.Usize.checked_mul_bv_spec (alloc.vec.Vec.len u) 24#usize
  cases rm : Std.Usize.checked_mul (alloc.vec.Vec.len u) 24#usize with
  | none =>
    rw [rm] at mul
    have mul : Std.Usize.max < (alloc.vec.Vec.len u).val * 24 := mul
    refine ⟨none, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, core.option.FromResidual.from_residual],
      fun _ _ _ _ => by omega, by simp⟩
  | some z =>
  rw [rm] at mul
  have isz : z.val = (alloc.vec.Vec.len u).val * 24 := mul.2.1
  have add := Std.Usize.checked_add_bv_spec 16#usize z
  cases ra : Std.Usize.checked_add 16#usize z with
  | none =>
    rw [ra] at add
    have add : Std.Usize.max < 16 + z.val := add
    refine ⟨none, by simp only [bind_ok, bind_tc_ok, core.option.Try.branch, ra, core.option.FromResidual.from_residual],
      fun _ _ _ _ => by omega, by simp⟩
  | some total =>
  rw [ra] at add
  have room : 16 + z.val ≤ Std.Usize.max := add.1
  have eight : MAGIC.val.length = 8 := MAGIC.property
  have m1 : (Array.to_slice MAGIC).val = MAGIC.val := by simp [Array.to_slice]
  let n : Std.U64 := UScalar.cast .U64 (alloc.vec.Vec.len u)
  have isn : n.val = s.val.length := by
    change (UScalar.cast .U64 (alloc.vec.Vec.len u)).val = _
    rw [← lu, wide]
  have m2 : (Array.to_slice (core.num.U64.to_le_bytes n)).val = b64 n := by rw [Array.val_to_slice]; rfl
  obtain ⟨h1, r1, i1⟩ := extend (alloc.vec.Vec.with_capacity Std.U8 total) (Array.to_slice MAGIC) (by
    rw [m1, eight, show (alloc.vec.Vec.with_capacity Std.U8 total).val = [] from rfl, List.length_nil]; omega)
  rw [m1] at i1
  have i1 : h1.val = MAGIC.val := by rw [i1]; rfl
  obtain ⟨h2, r2, i2⟩ := extend h1 (Array.to_slice (core.num.U64.to_le_bytes n)) (by rw [m2, i1, eight, l64]; omega)
  rw [m2, i1] at i2
  have open_ : ∀ o, encode_sites_loop inst u off h2 = ok o → (do
      let cf ← core.option.Try.branch (some z)
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => do
        let cf1 ← core.option.Try.branch (Usize.checked_add 16#usize val)
        match cf1 with
        | core.ops.control_flow.ControlFlow.Continue val1 => do
          let bytes1 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 (alloc.vec.Vec.with_capacity Std.U8 val1) MAGIC.to_slice
          let bytes2 ← alloc.vec.Vec.extend_from_slice core.clone.CloneU8 bytes1
            (core.num.U64.to_le_bytes (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len u))).to_slice
          let iter ← alloc.vec.IntoIteratorVec.into_iter u
          encode_sites_loop inst iter off bytes2
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.option.FromResidual.from_residual (alloc.vec.Vec Std.U8) residual
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.option.FromResidual.from_residual (alloc.vec.Vec Std.U8) residual) = ok o := by
    intro o h
    simp only [core.option.Try.branch, ra, bind_ok, bind_tc_ok, r1]
    refine (Straight.pass r2 _).trans ?_
    exact (Straight.pass (x := u) rfl _).trans h
  have len2 : h2.val.length = 16 := by rw [i2, List.length_append, eight, l64]
  rcases walk ok_ s.val u isu h2 (by rw [len2]; omega) with ⟨bad, run⟩ | ⟨out, all, maps, isa, p, parsed, run⟩
  · refine ⟨none, open_ _ run, ?_, by simp⟩
    intro _ out _ same
    have := same.symm.mem_iff.mp ((perm.map (resolve place)).mem_iff.mp bad)
    simp at this
  have maps' : (out.map some).Perm (sites.val.map (resolve place)) := maps ▸ perm.map (resolve place)
  have few : out.length = s.val.length := by simpa using (congrArg List.length maps).symm
  have image : Image all.val out := ⟨n, by rw [isn, few], by rw [isa, i2, List.append_assoc]⟩
  obtain ⟨p', parsed', no, yes⟩ := parse_exact all.deref
  have all' : all.deref.val = all.val := by simp [alloc.vec.Vec.deref]
  have eqp : p' = p := by simpa using parsed'.symm.trans parsed
  subst eqp
  refine ⟨_, open_ _ run, ?_, ?_⟩
  · intro none_ out' good' same
    have none_ : p' = none := by simpa using none_
    have same : out'.Perm out := unwrap (same.trans maps'.symm)
    have up : (out.map fun t => rank (pair t)).Pairwise (· ≤ ·) := by
      rw [keeps maps, List.pairwise_map]
      exact order.imp fun h => by simpa using h
    have once : (out.map fun t => rank (pair t)).Nodup :=
      (same.map _).nodup_iff.mp ((List.pairwise_map.mpr good'.2).imp Nat.ne_of_lt)
    have good : Good out := ⟨fun t m => good'.1 t (same.mem_iff.mpr m), List.pairwise_map.mp (strict up once)⟩
    exact absurd (all'.symm ▸ image) (no none_ out good)
  · intro bytes m
    cases p' with
    | none => simp at m
    | some v =>
      simp only [Option.map_some, Option.mem_some_iff] at m
      subst m
      obtain ⟨out', good', image', -⟩ := yes v rfl
      rw [all'] at image'
      obtain ⟨_, _, _, _, _, x⟩ := image.parts
      obtain ⟨_, _, _, _, _, y⟩ := image'.parts
      have plain : ∀ t ∈ out, Plain t := by
        intro t m
        have : some t ∈ s.val.map (resolve place) := by rw [maps]; exact List.mem_map_of_mem m
        obtain ⟨s', _, is⟩ := List.mem_map.mp this
        exact resolve_plain ok_ is
      have : out = out' := rows_inj plain (fun t m => (good'.1 t m).plain) (x.symm.trans y)
      exact ⟨out, this ▸ good', image, maps'⟩

end

#print axioms written
end Loader
