import MergePlaces

/-! What a relocation against a merged section's symbol gets. The lookup
remembers the last symbol, the last section and 32 offsets, and never answers with anything
that the tables do not say. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop bald_output_apply_merge
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace MergeLookup
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The fragment map of an input section of the job's file, and the address of its output section. -/
def Home (job : bald_output_apply_types.Job) (layout : MergeLayout) (sec : Std.U32) (map : bald_layout_merge_types.FragMap) (base : Std.U64) : Prop :=
  ∃ row place id i o out,
    layout.placements.val[job.section.file.val]? = some row ∧ row.val[sec.val]? = some place ∧
    bald_layout_placement.Placement.merge_map place = ok id ∧ bald_layout_merge_types.MergeMapId.index id = ok i ∧
    layout.merge.val[i.val]? = some map ∧ bald_layout_merge_types.OutputSectionId.index map.outsec = ok o ∧
    layout.outsecs.val[o.val]? = some out ∧ out.addr = base

/-- The symbol's section and its offset there. -/
def Names (obj : bald_input_types.ObjectFile) (sym : Std.Usize) (sec : Std.U32) (value : Std.U64) : Prop :=
  bald_input_types.ObjectFile.sym_shndx obj sym = ok sec ∧ ∃ s, obj.symbols.val[sym.val]? = some s ∧ s.st_value = value

/-- The offset that the map gives. -/
def Maps (map : bald_layout_merge_types.FragMap) (off v : Std.U64) : Prop :=
  ∃ p, bald_layout_merge_types.FragMap.prepare_lookup map = ok p ∧ bald_layout_merge_types.PreparedFragments.map_offset p off = ok (.Ok v)

/-- A symbol without a definition elsewhere: a local one, or any if the link has no table of definitions. -/
def Own (obj : bald_input_types.ObjectFile) (layout : MergeLayout) (sym : Std.Usize) : Prop :=
  sym.val < obj.first_global.val ∨ layout.resolution = none

/-- Every remembered offset is one that the map gives. -/
def Memo (map : bald_layout_merge_types.FragMap) (c : PreparedCache) : Prop :=
  bald_layout_merge_types.FragMap.prepare_lookup map = ok c.lookup ∧
  ∀ (i : Nat) (k v : Std.U64), c.keys.val[i]? = some k → c.values.val[i]? = some v → k ≠ 0#u64 →
    ∀ off : Std.U64, core.num.U64.wrapping_add off 1#u64 = k → Maps map off v

/-- What the lookup remembers is true. -/
structure Honest {P : Bool} (c : Cache P) (job : bald_output_apply_types.Job) (obj : bald_input_types.ObjectFile) (layout : MergeLayout) : Prop where
  section_ : c.last_shndx ≠ CachedSection.EMPTY → ∃ map, Home job layout c.last_shndx map c.last_base ∧
    if P then ∃ m, c.prepared = some m ∧ Memo map m else c.last_map = some map
  symbol : c.last_sym ≠ CachedSymbol.EMPTY → c.last_shndx ≠ CachedSection.EMPTY ∧ Names obj c.last_sym c.last_shndx c.last_sym_value ∧
    Own obj layout c.last_sym

variable {P : Bool} {job : bald_output_apply_types.Job} {obj : bald_input_types.ObjectFile} {layout : MergeLayout}

theorem new_true {c : Cache P} (is : Cache.new P = ok c) : Honest c job obj layout := by
  simp only [Cache.new, ok.injEq] at is
  subst is
  exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩

theorem got {T : Type} {n : Std.Usize} {a : Array T n} {i : Std.Usize} {x : T} (h : Array.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Array.index_usize at h
  split at h <;> simp_all

theorem fetched {T : Type} {a : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize a i = ok x) : a.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  split at h <;> simp_all

theorem put {T : Type} {n : Std.Usize} {a b : Array T n} {i : Std.Usize} {x : T} (h : Array.update a i x = ok b) :
    b.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · simp only [ok.injEq] at h; subst h; simp

theorem after_inj {a b : Std.U64} (h : core.num.U64.wrapping_add a 1#u64 = core.num.U64.wrapping_add b 1#u64) : a = b := by
  have h := congrArg UScalar.val h
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_add_val_eq, MergePlaces.word] at h
  have ha := a.hBounds
  have hb := b.hBounds
  simp only [UScalarTy.U64_numBits_eq] at ha hb
  apply (UScalar.eq_equiv _ _).mpr
  simp at h
  omega

/-- The remembered offsets, and one more. -/
theorem memo_exact {map : bald_layout_merge_types.FragMap} {c c' : PreparedCache} {off : Std.U64} {r : core.result.Result Std.U64 anyhow.Error}
    (good : Memo map c) (ran : PreparedCache.offset c off = ok (r, c')) : Memo map c' ∧ ∀ v, r = .Ok v → Maps map off v := by
  unfold PreparedCache.offset at ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨_, _, ran⟩ := bound ran
  obtain ⟨slot, _, ran⟩ := bound ran
  obtain ⟨key, isKey, ran⟩ := bound ran
  simp only [lift, ok.injEq] at isKey
  have search : ∀ {x : core.result.Result Std.U64 anyhow.Error × PreparedCache}, (do
      let q ← bald_layout_merge_types.PreparedFragments.map_offset c.lookup off
      let cf ← core.result.Result.Insts.CoreOpsTry.branch q
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        let a ← Array.update c.values slot val
        let a1 ← Array.update c.keys slot key
        ok (core.result.Result.Ok val, ({ lookup := c.lookup, keys := a1, values := a } : PreparedCache))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Std.U64 (core.convert.FromSame anyhow.Error) residual
        ok (r1, c)) = ok x → Memo map x.2 ∧ ∀ v, x.1 = .Ok v → Maps map off v := by
    intro x run
    obtain ⟨q, at_, run⟩ := bound run
    cases q with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame] at run
      simp only [ok.injEq] at run
      subst run
      exact ⟨good, by simp⟩
    | Ok w =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok, bind_tc_ok] at run
      obtain ⟨vs, isVs, run⟩ := bound run
      obtain ⟨ks, isKs, run⟩ := bound run
      simp only [ok.injEq] at run
      subst run
      have found : Maps map off w := ⟨_, good.1, at_⟩
      refine ⟨⟨good.1, ?_⟩, ?_⟩
      · intro i k v hk hv nz off' next
        simp only [put isKs, put isVs] at hk hv
        by_cases here : slot.val = i
        · subst here
          rw [List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp hk).1; simpa using this), Option.some.injEq] at hk
          rw [List.getElem?_set_self (by have := (List.getElem?_eq_some_iff.mp hv).1; simpa using this), Option.some.injEq] at hv
          have : off' = off := after_inj (by rw [next, ← hk, isKey])
          rw [this, ← hv]; exact found
        · rw [List.getElem?_set_ne here] at hk hv
          exact good.2 i k v hk hv nz off' next
      · rintro v ⟨⟩; exact found
  split at ran
  · rename_i nz
    obtain ⟨k, isK, ran⟩ := bound ran
    split at ran
    · rename_i same
      obtain ⟨v, isV, ran⟩ := bound ran
      simp only [ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      refine ⟨good, ?_⟩
      rintro w ⟨⟩
      exact good.2 _ k v (got isK) (got isV) (by subst same; simpa using nz) off (by rw [isKey, same])
    · exact search ran
  · exact search ran

/-- The address of an offset in the last symbol's section. -/
theorem offset_exact {c c' : Cache P} {addend : Std.I64} {r : core.result.Result Std.U64 anyhow.Error} (good : Honest c job obj layout)
    (some_ : c.last_shndx ≠ CachedSection.EMPTY) (ran : Cache.offset c obj addend = ok (r, c')) :
    Honest c' job obj layout ∧ c'.last_sym = c.last_sym ∧ ∀ v, r = .Ok v → ∃ map m, Home job layout c.last_shndx map c.last_base ∧
      Maps map (core.num.U64.wrapping_add c.last_sym_value (IScalar.hcast .U64 addend)) m ∧ v.val = (c.last_base.val + m.val) % 2 ^ 64 := by
  obtain ⟨map, home, held⟩ := good.section_ some_
  unfold Cache.offset at ran
  simp only [lift, bind_ok, bind_tc_ok] at ran
  cases P with
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ran held
    simp only [held] at ran
    obtain ⟨q, at_, ran⟩ := bound ran
    cases q with
    | Err e =>
      obtain ⟨_, _, ran⟩ := bound ran
      simp only [ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨good, rfl, by simp⟩
    | Ok m =>
      have out : ∃ y : Std.U64, y.val = (c.last_base.val + m.val) % 2 ^ 64 ∧ r = .Ok y ∧ c' = c := by
        first
        | (obtain ⟨y, sum, ran⟩ := bound ran; exact ⟨y, MergePlaces.sum_checked sum, by simp_all⟩)
        | exact ⟨_, MergePlaces.sum_wrapped rfl, by simp only [ok.injEq, Prod.mk.injEq] at ran; exact ⟨ran.1.symm, ran.2.symm⟩⟩
      obtain ⟨y, sum, rfl, rfl⟩ := out
      refine ⟨good, rfl, ?_⟩
      rintro _ ⟨⟩
      unfold bald_layout_merge_types.FragMap.map_offset at at_
      obtain ⟨p, isP, at_⟩ := bound at_
      exact ⟨map, m, home, ⟨p, isP, at_⟩, sum⟩
  | true =>
    simp only [ite_true] at ran held
    obtain ⟨memo, isMemo, right⟩ := held
    simp only [isMemo] at ran
    obtain ⟨⟨q, memo'⟩, at_, ran⟩ := bound ran
    obtain ⟨right', found⟩ := memo_exact right at_
    simp only [uncurry] at ran
    have still : Honest (P := true) { c with prepared := some memo' } job obj layout := by
      refine ⟨fun _ => ⟨map, home, ?_⟩, good.symbol⟩
      rw [ite_eq_left rfl]; exact ⟨memo', rfl, right'⟩
    cases q with
    | Err e =>
      obtain ⟨_, _, ran⟩ := bound ran
      simp only [ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨still, rfl, by simp⟩
    | Ok m =>
      have out : ∃ y : Std.U64, y.val = (c.last_base.val + m.val) % 2 ^ 64 ∧ r = .Ok y ∧ c' = { c with prepared := some memo' } := by
        first
        | (obtain ⟨y, sum, ran⟩ := bound ran; exact ⟨y, MergePlaces.sum_checked sum, by simp_all⟩)
        | exact ⟨_, MergePlaces.sum_wrapped rfl, by simp only [ok.injEq, Prod.mk.injEq] at ran; exact ⟨ran.1.symm, ran.2.symm⟩⟩
      obtain ⟨y, sum, rfl, rfl⟩ := out
      refine ⟨still, rfl, ?_⟩
      rintro _ ⟨⟩
      exact ⟨map, m, home, found m rfl, sum⟩

theorem chosen {s : CachedSymbol} {sym : Std.Usize} {t : CachedSymbol} (h : CachedSymbol.set s sym = ok t) : t = sym := by
  unfold CachedSymbol.set at h
  first
  | (obtain ⟨_, _, h⟩ := bound h; exact (by simpa using h.symm))
  | exact (by simpa using h.symm)

theorem entered {s t : CachedSection} {sec : Std.U32} (h : CachedSection.set s sec = ok t) : t = sec := by
  unfold CachedSection.set at h
  obtain ⟨a, isA, h⟩ := bound h
  simp only [bald_input_types.SectionId.get, ok.injEq] at isA
  subst isA
  first
  | (obtain ⟨_, _, h⟩ := bound h; exact (by simpa using h.symm))
  | exact (by simpa using h.symm)

/-- A lookup goes to the symbol's own section, through that section's fragment map. The caches do not
change the answer, and stay true. A global symbol with a definition elsewhere goes the slow way, and the caches do not change. -/
theorem resolve_exact {c c' : Cache P} {sym : Std.Usize} {addend : Std.I64} {v : Std.U64} (good : Honest c job obj layout)
    (sym_ : sym ≠ CachedSymbol.EMPTY) (secs : ∀ sec, bald_input_types.ObjectFile.sym_shndx obj sym = ok sec → sec ≠ CachedSection.EMPTY)
    (ran : Cache.resolve c job obj layout sym addend = ok (.Ok v, c')) :
    Honest c' job obj layout ∧
      ((Own obj layout sym ∧ c'.last_sym = sym ∧ ∃ sec value map base m, Names obj sym sec value ∧ Home job layout sec map base ∧
        Maps map (core.num.U64.wrapping_add value (IScalar.hcast .U64 addend)) m ∧ v.val = (base.val + m.val) % 2 ^ 64) ∨
      ∃ defs, layout.resolution = some defs ∧ obj.first_global.val ≤ sym.val ∧ c' = c ∧
        global_section_value layout defs job obj sym addend = ok (.Ok v)) := by
  unfold Cache.resolve at ran
  simp only [CachedSymbol.is, bind_ok, bind_tc_ok] at ran
  split at ran
  · rename_i same
    have same : c.last_sym = sym := by simpa using same
    obtain ⟨sec, names, own⟩ := good.symbol (by rw [same]; exact sym_)
    obtain ⟨good', kept, found⟩ := offset_exact good sec ran
    obtain ⟨map, m, home, maps, sum⟩ := found v rfl
    rw [same] at names own
    exact ⟨good', .inl ⟨own, by rw [kept, same], _, _, map, _, m, names, home, maps, sum⟩⟩
  unfold Cache.enter at ran
  -- The rest of the function, for a symbol of this file.
  have local_ : Own obj layout sym → (do
      let i ← bald_input_types.ObjectFile.sym_shndx obj sym
      let shndx ← bald_input_types.SectionId.from_u32 i
      let b1 ← CachedSection.is c.last_shndx shndx
      if b1 then do
        let s ← Slice.index_usize obj.symbols sym
        let cs ← CachedSymbol.set c.last_sym sym
        Cache.offset (PREPARED := P) { c with last_sym := cs, last_sym_value := s.st_value } obj addend
      else do
        let fi ← bald_input_types.InputSectionId.impl.file job.section
        let i1 ← bald_input_types.FileId.index fi
        let i2 ← bald_input_types.SectionId.index shndx
        let s ← Slice.index_usize layout.placements i1
        let placement ← Slice.index_usize s i2
        let mmi ← bald_layout_placement.Placement.merge_map placement
        let i3 ← bald_layout_merge_types.MergeMapId.index mmi
        let fm ← Slice.index_usize layout.merge i3
        let i4 ← bald_layout_merge_types.OutputSectionId.index fm.outsec
        let os ← Slice.index_usize layout.outsecs i4
        let cs ← CachedSection.set c.last_shndx shndx
        let s1 ← Slice.index_usize obj.symbols sym
        let cs1 ← CachedSymbol.set c.last_sym sym
        if P then do
          let pf ← bald_layout_merge_types.FragMap.prepare_lookup fm
          let self1 ← Cache.install (PREPARED := P) { c with last_shndx := cs, last_base := os.addr, last_sym := cs1, last_sym_value := s1.st_value } pf
          Cache.offset self1 obj addend
        else do
          Cache.offset (PREPARED := P) { c with last_shndx := cs, last_map := some fm, last_base := os.addr, last_sym := cs1, last_sym_value := s1.st_value } obj addend) = ok (.Ok v, c') →
      Honest c' job obj layout ∧ c'.last_sym = sym ∧ ∃ sec value map base m, Names obj sym sec value ∧ Home job layout sec map base ∧
        Maps map (core.num.U64.wrapping_add value (IScalar.hcast .U64 addend)) m ∧ v.val = (base.val + m.val) % 2 ^ 64 := by
    intro own run
    obtain ⟨sec, isSec, run⟩ := bound run
    simp only [bald_input_types.SectionId.from_u32, CachedSection.is, bald_input_types.SectionId.get, bind_ok, bind_tc_ok] at run
    have sec_ := secs sec isSec
    split at run
    · rename_i same
      have same : c.last_shndx = sec := by simpa using same
      obtain ⟨s, isS, run⟩ := bound run
      obtain ⟨t, isT, run⟩ := bound run
      cases chosen isT
      have names : Names obj sym sec s.st_value := ⟨isSec, s, fetched isS, rfl⟩
      have now : Honest (P := P) { c with last_sym := sym, last_sym_value := s.st_value } job obj layout :=
        ⟨good.section_, fun _ => ⟨by rw [same]; exact sec_, by rw [same]; exact names, own⟩⟩
      obtain ⟨good', kept, found⟩ := offset_exact now (by rw [same]; exact sec_) run
      obtain ⟨map, m, home, maps, sum⟩ := found v rfl
      exact ⟨good', kept, sec, _, map, _, m, names, same ▸ home, maps, sum⟩
    · simp only [bald_input_types.InputSectionId.impl.file, bald_input_types.FileId.index, bald_input_types.SectionId.index, bind_ok, bind_tc_ok] at run
      obtain ⟨row, h1, run⟩ := bound run
      obtain ⟨place, h2, run⟩ := bound run
      obtain ⟨id, h3, run⟩ := bound run
      obtain ⟨i, h4, run⟩ := bound run
      obtain ⟨map, h5, run⟩ := bound run
      obtain ⟨o, h6, run⟩ := bound run
      obtain ⟨out, h7, run⟩ := bound run
      obtain ⟨n, isN, run⟩ := bound run
      cases entered isN
      obtain ⟨s, isS, run⟩ := bound run
      obtain ⟨t, isT, run⟩ := bound run
      cases chosen isT
      have names : Names obj sym sec s.st_value := ⟨isSec, s, fetched isS, rfl⟩
      have home : Home job layout sec map out.addr :=
        ⟨row, place, id, i, o, out, by simpa using fetched h1, by simpa using fetched h2, h3, h4, fetched h5, h6, fetched h7, rfl⟩
      have last : ∀ d : Cache P, Honest d job obj layout → d.last_shndx = sec → d.last_sym = sym → d.last_sym_value = s.st_value →
          Cache.offset d obj addend = ok (.Ok v, c') → Honest c' job obj layout ∧ c'.last_sym = sym ∧ ∃ sec value map base m,
            Names obj sym sec value ∧ Home job layout sec map base ∧
            Maps map (core.num.U64.wrapping_add value (IScalar.hcast .U64 addend)) m ∧ v.val = (base.val + m.val) % 2 ^ 64 := by
        intro d now a b e run
        obtain ⟨good', kept, found⟩ := offset_exact now (by rw [a]; exact sec_) run
        obtain ⟨map, m, home, maps, sum⟩ := found v rfl
        exact ⟨good', by rw [kept, b], sec, _, map, _, m, names, a ▸ home, e ▸ maps, sum⟩
      cases P with
      | false =>
        simp only [Bool.false_eq_true, ite_false] at run
        refine last _ ⟨fun _ => ⟨map, home, by simp⟩, fun _ => ⟨sec_, names, own⟩⟩ rfl rfl rfl run
      | true =>
        simp only [ite_true] at run
        obtain ⟨p, isP, run⟩ := bound run
        obtain ⟨d, isD, run⟩ := bound run
        have blank : ∀ (a : Array Std.U64 32#usize) (vs : Array Std.U64 32#usize), a = Array.repeat 32#usize 0#u64 → Memo map ⟨p, a, vs⟩ := by
          rintro a vs rfl
          refine ⟨isP, ?_⟩
          intro i k v hk _ nz
          have := List.mem_of_getElem? hk
          simp [Array.repeat] at this
          exact absurd this nz
        unfold Cache.install at isD
        dsimp only at isD
        split at isD <;> simp only [ok.injEq] at isD <;> subst isD <;>
          refine last _ ⟨fun _ => ⟨map, home, ?_⟩, fun _ => ⟨sec_, names, own⟩⟩ rfl rfl rfl run <;>
          (rw [ite_eq_left rfl]; exact ⟨_, rfl, blank _ _ rfl⟩)
  split at ran
  · rename_i glob
    cases defs : layout.resolution with
    | none =>
      simp only [defs] at ran
      exact have ⟨a, b, d⟩ := local_ (.inr defs) ran; ⟨a, .inl ⟨.inr defs, b, d⟩⟩
    | some defs' =>
      simp only [defs] at ran
      obtain ⟨r, at_, ran⟩ := bound ran
      simp only [ok.injEq, Prod.mk.injEq] at ran
      obtain ⟨rfl, rfl⟩ := ran
      exact ⟨good, .inr ⟨defs', rfl, by simpa [UScalar.le_equiv] using glob, rfl, at_⟩⟩
  · rename_i loc
    have own : Own obj layout sym := .inl (by simp [UScalar.le_equiv] at loc; omega)
    exact have ⟨a, b, d⟩ := local_ own ran; ⟨a, .inl ⟨own, b, d⟩⟩

omit [Calls σ] in
/-- The loop treats a symbol as merged without a look at its flags only if it has just looked it up. -/
theorem cached_exact {c : Cache P} {sym : Std.Usize} (h : Cache.cached_symbol c sym = ok true) : c.last_sym = sym := by
  unfold Cache.cached_symbol at h
  split at h
  · simpa [CachedSymbol.is] using h
  · simp at h

/-- The address that a lookup returns: the output section's, and the place of the copy of the fragment that has the offset. -/
theorem merged_address {map : bald_layout_merge_types.FragMap} {off m : Std.U64} (h : Maps map off m) :
    ∃ p, bald_layout_merge_types.FragMap.prepare_lookup map = ok p ∧ MergePlaces.Goes p off.val m.val := by
  obtain ⟨p, is, at_⟩ := h
  exact ⟨p, is, MergePlaces.offset_placed at_⟩

#print axioms new_true
#print axioms resolve_exact
#print axioms cached_exact
#print axioms merged_address

end MergeLookup
