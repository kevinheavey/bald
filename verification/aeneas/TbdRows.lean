import TbdFields

/-! A key of the library itself in a text stub. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
open bald_macho_tbd_syntax.schema (SymbolKey Section)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]

variable (σ) in
/-- `parse_deployment_version` reads versions as the Lean linker does. `deployment` in MachoWordsRead proves this about it. -/
def Versions : Prop := ∀ (s : Str) r, bald_args_macho_numbers.parse_deployment_version (σ := σ) s = ok r →
  ∀ n, MachoLink.Read.readVersion (S s) = .ok n → ∃ v, r = .Ok v ∧ v.val = n

theorem section_ok {k : Str} {sec : Section} (h : bald_macho_tbd_syntax.schema.Section.of k = ok (some sec)) : sectionName sec = S k ∧ S k ∈ Stub.sections := by
  unfold bald_macho_tbd_syntax.schema.Section.of at h
  repeat rw [is_lit _ _ _ (by decide +kernel)] at h
  simp only [bind_ok,bind_tc_ok,beq_iff_eq] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (cases ParseRun.same h; simp_all [sectionName,Stub.sections])


theorem not_lit (s : Str) (w : String) (h) (ascii : spelled (raw (bytes w)) = w) : core.cmp.impls.PartialEqShared.ne core.cmp.PartialEqStr s (toStr w h) = ok (!(S s == w)) := by
  have := is_lit s w h ascii
  simp [core.cmp.impls.PartialEqShared.ne,core.cmp.PartialEqStr,core.cmp.PartialEq.ne.default,this]
  exact ParseRun.same this

set_option maxHeartbeats 2000000 in
/-- A key without spaces before it. -/
theorem row_ok (versions : Versions σ) {want : targets.Want} {b : Before} {d d' : Document} {stub stub' : Stub} {s : Stub.State}
    (h : Stands want b d stub s) {t : Str} (clean : Clean t.val) {i n : Std.Usize} (le : i.val ≤ t.val.length)
    (run : Document.row (σ := σ) d stub want t i = ok (some n,d',stub')) :
    ∃ c k, scan.key t i = ok (some c) ∧ S k = spelled (raw (part t.val i.val c.val)) ∧
      ((∀ j : Std.Usize, j.val = c.val+1 → scan.line_end t j = ok (some n)) ∧ S k ∈ Stub.sections ∧ Stands want b d' stub' { s with section_ := some (S k), opened := false, fixed := true } ∨
        ∃ v s', (∀ j : Std.Usize, j.val = c.val+1 → Whole t j v n) ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s') := by
  unfold Document.row at run
  peel run with tt et
  obtain rfl : t = tt := ParseRun.same et
  peel run with o got
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨c,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  simp only at run
  peel run with k hk
  peel run with j hj
  obtain ⟨c1,c2,_,_⟩ := key_ok le got
  have j1 : j.val = c.val+1 := one (t := t) hj (by omega)
  have fits : j.val ≤ t.val.length := by omega
  refine ⟨c,k,got,by unfold S; rw [(cut_ok hk).2.1],?_⟩
  suffices (scan.line_end t j = ok (some n) ∧ S k ∈ Stub.sections ∧ Stands want b d' stub' { s with section_ := some (S k), opened := false, fixed := true }) ∨
      ∃ v s', Whole t j v n ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s' by
    rcases this with ⟨l,st⟩ | ⟨v,s',w,f,st⟩
    · exact .inl ⟨fun j' e => by rw [UScalar.eq_of_val_eq (e.trans j1.symm)]; exact l,st⟩
    · exact .inr ⟨v,s',fun j' e => by rw [UScalar.eq_of_val_eq (e.trans j1.symm)]; exact w,f,st⟩
  peel run with kn hkn
  rcases ParseRun.tested run with ⟨_,run⟩ | ⟨_,run⟩
  swap; · simp at run
  have h0 : Stands want b { d with «section» := none, «open» := false } stub { s with section_ := none, opened := false } :=
    { h with section_ := rfl, opened := rfl, dash := (fun e => by cases e), column := (fun e => by cases e) }
  peel run with le_ hle
  cases le_ with
  | some m =>
    left
    simp only at run
    peel run with o2 hs
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨sec,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1,rfl,rfl⟩ := e
    rw [e1] at hle
    exact ⟨hle,(section_ok hs).2,{ h0 with fixed := rfl, section_ := congrArg some (section_ok hs).1 }⟩
  | none =>
  right
  simp only at run
  rw [is_lit _ _ _ (by decide +kernel)] at run
  simp only [bind_ok,bind_tc_ok] at run
  have target_ (k1 : S k = "targets" ∨ S k = "archs") (r : (if d.fixed then ok (none,{ d with «section» := none, «open» := false },stub)
      else if core.option.Option.is_some d.targets then ok (none,{ d with «section» := none, «open» := false },stub) else do
        let o2 ← targets.matches t j want d.implicit
        let cf1 ← core.option.Try.branch o2
        match cf1 with
        | .Continue val1 =>
          let (found, next) := val1
          ok (some next,{ d with targets := some found, «section» := none, «open» := false },stub)
        | .Break residual => do
          let o3 ← core.option.FromResidual.from_residual Std.Usize residual
          ok (o3,{ d with «section» := none, «open» := false },stub)) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s' := by
    rcases ParseRun.tested r with ⟨_,r⟩ | ⟨f,r⟩
    · simp at r
    rcases ParseRun.tested r with ⟨_,r⟩ | ⟨g,r⟩
    · simp at r
    peel r with o got
    peel r with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨⟨m,n'⟩,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at r
    have e := ParseRun.same r
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rw [h.implicit] at got
    obtain ⟨ws,w,found⟩ := matches_ok clean fits got
    have none_ : s.targets = none := by
      have t_ := h.targets
      cases e : d.targets with
      | some => rw [e] at g; exact absurd rfl g
      | none =>
        cases e2 : s.targets with
        | none => rfl
        | some => rw [e,e2] at t_; exact t_.elim
    refine ⟨_,{ s with section_ := none, opened := false, targets := some ws },w,?_,{ h0 with targets := found }⟩
    unfold Stub.State.row
    have f : s.fixed = false := by rw [← h.fixed]; simpa using f
    simp only [k1,ite_true,f,none_,Stub.texts_list]
    rfl
  cases k1 : (S k == "targets") with
  | true =>
    rw [k1] at run
    simp only [ite_true] at run
    exact target_ (.inl (by simpa using k1)) run
  | false =>
  rw [k1,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k2 : (S k == "archs") with
  | true =>
    rw [k2] at run
    simp only [ite_true] at run
    exact target_ (.inr (by simpa using k2)) run
  | false =>
  rw [k2,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have nt : ¬ (S k = "targets" ∨ S k = "archs") := by simp only [beq_eq_false_iff_ne] at k1 k2; simp [k1,k2]
  -- Keys that make no difference.
  have nothing_ (known : S k ∈ Stub.ignored) {v} (w : Whole t j v n) (st : Stands want b d' stub' { s with section_ := none, opened := false }) :
      ∃ v s', Whole t j v n ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s' :=
    ⟨v,_,w,by unfold Stub.State.row; simp only [nt,known,ite_false,ite_true],st⟩
  cases k3 : (S k == "flags") with
  | true =>
    rw [k3] at run
    simp only [ite_true] at run
    peel run with o2 hs
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨⟨f,n'⟩,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ws,w⟩ := has_ok clean fits hs
    exact nothing_ (by rw [show S k = "flags" by simpa using k3]; decide) w { h0 with }
  | false =>
  rw [k3,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have skip_ (known : S k ∈ Stub.ignored) (r : (do
        let o2 ← Document.skip { d with «section» := none, «open» := false } t j
        ok (o2,{ d with «section» := none, «open» := false },stub)) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s' := by
    peel r with o2 hs
    have e := ParseRun.same r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨v,w⟩ := skip_ok clean fits hs
    exact nothing_ known w h0
  cases k4 : (S k == "uuids") with
  | true =>
    rw [k4] at run
    simp only [ite_true] at run
    exact skip_ (by rw [show S k = "uuids" by simpa using k4]; decide) run
  | false =>
  rw [k4,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k5 : (S k == "undefineds") with
  | true =>
    rw [k5] at run
    simp only [ite_true] at run
    exact skip_ (by rw [show S k = "undefineds" by simpa using k5]; decide) run
  | false =>
  rw [k5,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k6 : (S k == "objc-constraint") with
  | true =>
    rw [k6] at run
    simp only [ite_true] at run
    exact skip_ (by rw [show S k = "objc-constraint" by simpa using k6]; decide) run
  | false =>
  rw [k6,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k7 : (S k == "swift-version") with
  | true =>
    rw [k7] at run
    simp only [ite_true] at run
    exact skip_ (by rw [show S k = "swift-version" by simpa using k7]; decide) run
  | false =>
  rw [k7,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k8 : (S k == "swift-abi-version") with
  | true =>
    rw [k8] at run
    simp only [ite_true] at run
    exact skip_ (by rw [show S k = "swift-abi-version" by simpa using k8]; decide) run
  | false =>
  rw [k8] at run
  simp only [Bool.false_eq_true,ite_false] at run
  have ni : S k ∉ Stub.ignored := by
    simp only [beq_eq_false_iff_ne] at k3 k4 k5 k6 k7 k8
    simp [Stub.ignored,k3,k4,k5,k6,k7,k8]
  peel run with o2 hs
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  obtain ⟨full,w⟩ := scalar_ok clean fits hs
  simp only at run
  peel run with value hv
  have value_ : S value = word t p := by unfold S; rw [(cut_ok hv).2.1]; rfl
  -- How the model goes on.
  have model (s' : Stub.State) (e : (if S k = "tbd-version" then if word t p = "4" then some { s with section_ := none, opened := false } else none
        else if S k = "platform" then if s.fixed then none else some { s with section_ := none, opened := false, platform := some (word t p) }
        else if S k = "install-name" then if s.fixed || s.name.isSome then none else some { s with section_ := none, opened := false, «name» := some (word t p) }
        else if S k = "current-version" then some { s with section_ := none, opened := false, current := some (word t p) }
        else if S k = "compatibility-version" then some { s with section_ := none, opened := false, compatibility := some (word t p) }
        else if S k = "parent-umbrella" then if word t p = "" then none else some (({ s with section_ := none, opened := false } : Stub.State).cover (word t p))
        else none) = some s') : s.row (S k) (.text (word t p)) = some s' := by
    unfold Stub.State.row
    simp only [nt,ni,ite_false]
    exact e
  rw [is_lit _ _ _ (by decide +kernel)] at run
  simp only [bind_ok,bind_tc_ok] at run
  cases k9 : (S k == "tbd-version") with
  | true =>
    rw [k9,not_lit _ _ _ (by decide +kernel),value_] at run
    simp only [ite_true,bind_ok,bind_tc_ok] at run
    have k9 : S k = "tbd-version" := by simpa using k9
    cases four : (word t p == "4") with
    | false => rw [four] at run; simp at run
    | true =>
      rw [four] at run
      have e := ParseRun.same run
      simp only [Prod.mk.injEq,Option.some.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨_,_,w,model _ (by rw [ite_eq_left k9,ite_eq_left (by simpa using four)]),h0⟩
  | false =>
  rw [k9,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have k9 : S k ≠ "tbd-version" := by simpa using k9
  cases k10 : (S k == "platform") with
  | true =>
    rw [k10] at run
    have k10 : S k = "platform" := by simpa using k10
    simp only [ite_true] at run
    rcases ParseRun.tested run with ⟨_,run⟩ | ⟨f,run⟩
    · simp at run
    peel run with fits_ hp
    rw [platform_ok,value_,h.implicit] at hp
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    rw [h.fixed] at f
    exact ⟨_,{ s with section_ := none, opened := false, platform := some (word t p) },w,model _ (by rw [ite_eq_right k9,ite_eq_left k10,ite_eq_right f]),{ h0 with platform := (ParseRun.same hp).symm }⟩
  | false =>
  rw [k10,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have k10 : S k ≠ "platform" := by simpa using k10
  cases k11 : (S k == "install-name") with
  | true =>
    rw [k11] at run
    have k11 : S k = "install-name" := by simpa using k11
    simp only [ite_true] at run
    rcases ParseRun.tested run with ⟨_,run⟩ | ⟨f,run⟩
    · simp at run
    rcases ParseRun.tested run with ⟨_,run⟩ | ⟨g,run⟩
    · simp at run
    peel run with o ho
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have fg : ¬ (s.fixed || s.name.isSome) = true := by rw [← h.fixed,← h.named.1]; simp [f,g]
    refine ⟨_,{ s with section_ := none, opened := false, «name» := some (word t p) },w,model _ (by rw [ite_eq_right k9,ite_eq_right k10,ite_eq_left k11,ite_eq_right fg]),{ h0 with named := ⟨rfl,?_⟩ }⟩
    intro w' e
    simp only [Option.some.injEq] at e
    rw [← e,← value_]
    exact owned_ok ho
  | false =>
  rw [k11,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have k11 : S k ≠ "install-name" := by simpa using k11
  have version_ {v : Std.U32} {r} (hr : bald_args_macho_numbers.parse_deployment_version (σ := σ) value = ok r) (e : core.result.Result.ok r = ok (some v)) :
      Version v (some (word t p)) := by
    intro n hn
    obtain ⟨v',e',vn⟩ := versions value r hr n (by rw [value_]; exact hn)
    rw [e'] at e
    simp only [core.result.Result.ok,ok.injEq,Option.some.injEq] at e
    rw [← e]; exact vn
  cases k12 : (S k == "current-version") with
  | true =>
    rw [k12] at run
    have k12 : S k = "current-version" := by simpa using k12
    simp only [ite_true] at run
    peel run with r hr
    peel run with o3 ho
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨v,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨_,{ s with section_ := none, opened := false, current := some (word t p) },w,model _ (by rw [ite_eq_right k9,ite_eq_right k10,ite_eq_right k11,ite_eq_left k12]),{ h0 with current := version_ hr ho }⟩
  | false =>
  rw [k12,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have k12 : S k ≠ "current-version" := by simpa using k12
  cases k13 : (S k == "compatibility-version") with
  | true =>
    rw [k13] at run
    have k13 : S k = "compatibility-version" := by simpa using k13
    simp only [ite_true] at run
    peel run with r hr
    peel run with o3 ho
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨v,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨_,{ s with section_ := none, opened := false, compatibility := some (word t p) },w,model _ (by rw [ite_eq_right k9,ite_eq_right k10,ite_eq_right k11,ite_eq_right k12,ite_eq_left k13]),{ h0 with compatibility := version_ hr ho }⟩
  | false =>
  rw [k13,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have k13 : S k ≠ "compatibility-version" := by simpa using k13
  cases k14 : (S k == "parent-umbrella") with
  | false => rw [k14] at run; simp at run
  | true =>
    rw [k14] at run
    have k14 : S k = "parent-umbrella" := by simpa using k14
    simp only [ite_true] at run
    have word_ : word t p ≠ "" := by
      intro e
      have e := congrArg String.toList e
      have pe := (cut_ok hv).2.2
      have e := congrArg List.length ((word_toList t p).symm.trans e)
      simp [part] at e
      omega
    have m := model _ (by rw [ite_eq_right k9,ite_eq_right k10,ite_eq_right k11,ite_eq_right k12,ite_eq_right k13,ite_eq_left k14,ite_eq_right word_])
    have pass (e : ok (some p.next,{ d with «section» := none, «open» := false },stub) = ok (some n,d',stub')) (no : (s.root && s.umbrella.isNone) = false) :
        ∃ v s', Whole t j v n ∧ s.row (S k) v = some s' ∧ Stands want b d' stub' s' := by
      have e := ParseRun.same e
      simp only [Prod.mk.injEq,Option.some.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      refine ⟨_,_,w,m,?_⟩
      unfold Stub.State.cover
      simp only [no,Bool.false_eq_true,ite_false]
      exact h0
    rcases ParseRun.tested run with ⟨r1,run⟩ | ⟨r1,run⟩
    swap
    · exact pass run (by rw [← h.root,Bool.eq_false_iff.mpr r1]; rfl)
    have same_ := h.umbrella
    rw [← h.root,ite_eq_left r1] at same_
    rcases ParseRun.tested run with ⟨r3,run⟩ | ⟨r3,run⟩
    swap
    · refine pass run ?_
      have : s.umbrella.isNone = false := by
        rw [← same_]
        cases e : stub.umbrella with
        | none => rw [e] at r3; exact absurd rfl r3
        | some => rfl
      rw [this]; simp
    peel run with s2 e2
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have none_ : s.umbrella.isNone = true := by
      rw [← same_]
      cases e : stub.umbrella with
      | none => rfl
      | some => rw [e] at r3; exact absurd r3 (by simp [core.option.Option.is_none])
    refine ⟨_,{ s with section_ := none, opened := false, umbrella := some (word t p) },w,?_,{ h0 with umbrella := ?_ }⟩
    · rw [m]
      unfold Stub.State.cover
      simp only [← h.root,r1,none_,Bool.and_self,ite_true]
    simp only [← h.root,r1,ite_true,Option.map_some]
    rw [owned_ok e2,(cut_ok hv).2.1]
    rfl
end bald_macho_tbd_lines
