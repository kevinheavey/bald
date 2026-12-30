import MachoWordsPlatform
import MachoWordsValues

/-! Options whose argument Bald reads: numbers, versions, platforms and patterns. -/
open Aeneas Aeneas.Std Result
namespace bald_args_macho_words
open RustText
open bald_args_state bald_args_common bald_args_macho
open bald_args_parse_macho.dylib_versions
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 8000
variable {σ : Type} [Foreign σ]
variable {I : Type} [Ends I] (it : core.iter.traits.iterator.Iterator I Str) (i : I) (d : bald_args_diagnostics.Diagnostics (σ := σ)) (s : State σ)

theorem deployment {b : Str} {x : String} (u : Text b x) {n : Nat} (h : MachoLink.Read.readVersion x = .ok n) :
    ∃ v, bald_args_macho_numbers.parse_deployment_version b = ok (.Ok v) ∧ v.val = n := by
  obtain ⟨b',e1,e2⟩ := asBytes b
  obtain ⟨v,run,vn⟩ := version_ok h (e2.trans (text_iff.mp u)) false
  exact ⟨v,by simp [bald_args_macho_numbers.parse_deployment_version,e1,run,core.result.Result.map_err],vn⟩

theorem size_read {w : String} {n : Nat} (h : MachoLink.Options.hexadecimal w = .ok n) {b : Str} (t : Text b w) {o : String} (oo : o ∈ ["-headerpad","-stack_size"]) (z) :
    ∃ r, bald_args_macho_settings.setting.hex_size (toStr o z) b = ok r ∧ ∀ m, r = .Ok m → m.val = n := by
  obtain ⟨r,run,rv⟩ := size_ok h t oo z
  simp only [bald_args_macho_settings.setting.hex_size,run,bind_ok,bind_tc_ok]
  cases r with
  | some m => exact ⟨.Ok m,by simp [core.option.Option.ok_or_else],fun _ e => by cases e; exact rv m rfl⟩
  | none =>
    refine ⟨.Err (),?_,fun _ e => by cases e⟩
    simp [core.option.Option.ok_or_else,bald_args_macho_settings.setting.hex_size.closure.Insts.CoreOpsFunctionFnOnceTupleError,
      bald_args_macho_settings.setting.hex_size.closure.Insts.CoreOpsFunctionFnOnceTupleError.call_once,core.fmt.rt.Argument.new_display,core.fmt.Arguments.new,
      anyhow.__private.format_err,anyhow.__private.must_use]
    exact (bind_tc_ok _ _).trans ((bind_tc_ok _ _).trans (bind_tc_ok _ _))

/-- The version options, which Bald reads after the last word. -/
theorem ran_versions {a : Str} {w : String} (t : Text a w) (e : Option_ w) (h : w ∉ sharedNames) {r : Out σ I} (run : s.on it a i d = ok r)
    {v : DylibVersions} {j : I} (q : DylibVersions.take_option it s.versions a i = ok (true,v,j)) :
    r = (.Ok true,s.input,s.common,v,j,s.link,s.dynamic,s.macho) := by
  obtain ⟨x,n,e⟩ := e
  obtain ⟨p,p',u⟩ := dashed (e ▸ t) n
  simp only [State.on,word] at run
  simp only [p,p',u,bind_ok,bind_tc_ok,shared_skips it i a d s (t.not h)] at run
  simp [core.result.Result.Insts.CoreOpsTry.branch,q] at run
  exact run.symm

theorem version_option {m0 : MachoArgs (σ := σ)} {o : MachoLink.Options} (M : Means m0 s o) {x : String} {n : Nat} (v : MachoLink.Read.readVersion x = .ok n)
    {w : String} {a b : Str} {j : I} {ws : List String} (t : Text a w) (n' : it.next i = ok (some b,j)) (u : Text b x) (c : Sees it j ws) {r : Out σ I} (run : s.on it a i d = ok r) :
    (w ∈ ["-dylib_current_version","-current_version"] → Reads it m0 { o with current := n } ws r) ∧
      (w ∈ ["-dylib_compatibility_version","-compatibility_version"] → Reads it m0 { o with compatibility := n } ws r) := by
  obtain ⟨f,e,f1,f2⟩ := M.versions
  constructor
  all_goals
    intro m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl | rfl
  all_goals
    word_is t
    have r' := ran_versions it i d s t (option (by decide +kernel)) (by decide) run (by
      rw [e]; unfold DylibVersions.take_option Spelling.parse; walk [n']; exact ⟨rfl,rfl⟩)
    rw [r']
  · exact .inl ⟨rfl,{ M with versions := ⟨_,rfl,⟨x,u,v⟩,f2⟩ },c⟩
  · exact .inl ⟨rfl,{ M with versions := ⟨_,rfl,⟨x,u,v⟩,f2⟩ },c⟩
  · exact .inl ⟨rfl,{ M with versions := ⟨_,rfl,f1,⟨x,u,v⟩⟩ },c⟩
  · exact .inl ⟨rfl,{ M with versions := ⟨_,rfl,f1,⟨x,u,v⟩⟩ },c⟩

theorem given_ok (s : PlatformOptions) : PlatformOptions.given s = ok (!(s.source matches .Default)) := by
  rcases s with ⟨_,_,_,source⟩
  cases source <;>
    simp [PlatformOptions.given,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,
      Discriminant.read_discriminant,PlatformSource.read_discriminant]

/-- `set` with one platform, which replaces an earlier version of it. -/
theorem platform_set {q : PlatformOptions} {o : MachoLink.Options} (M : Aimed q o) {id low sdk : Std.U32} (same : o.platform.all (·.id == id.val) = true) :
    PlatformOptions.set q (id,low,sdk) = ok (.Ok (),⟨(id,low,sdk),none,none,.Explicit⟩) := by
  obtain ⟨f1,f2,f3⟩ := M
  obtain ⟨⟨v1,v2,v3⟩,variant,sdk',source⟩ := q
  simp only at f1 f2
  subst f1 f2
  unfold PlatformOptions.set
  cases z : o.platform with
  | none =>
    rw [z] at f3
    obtain ⟨rfl,_⟩ := f3
    simp [given_ok,core.option.Option.is_some]
  | some p0 =>
    rw [z] at f3 same
    obtain ⟨src,ver,_⟩ := f3
    simp only at src ver
    have same : v1 = id := UScalar.eq_of_val_eq (by
      have := congrArg Prod.fst ver
      simp only [Option.all_some,beq_iff_eq] at same
      simp only at this; omega)
    subst same
    rw [src]
    cases o.exact <;> simp [given_ok,core.option.Option.is_some]

/-- `-platform_version` -/
theorem platform_exact {m : MachoArgs (σ := σ)} {o o' : MachoLink.Options} {p : MachoLink.Platform} (M : Aimed m.platform o) (h : o.target p true = .ok o')
    {id low sdk : Std.U32} (e1 : id.val = p.id) (e2 : low.val = p.minimum) (e3 : sdk.val = p.sdk) :
    ∃ q, MachoArgs.set_platform_version m (id,low,sdk) = ok (.Ok (),{ m with platform := q }) ∧ Aimed q o' ∧ o' = { o with platform := some p, exact := true } := by
  unfold MachoLink.Options.target at h
  simp only [Bool.not_true,Bool.and_false,Bool.false_eq_true,ite_false] at h
  obtain ⟨same,h⟩ := needed h
  cases h
  refine ⟨⟨(id,low,sdk),none,none,.Explicit⟩,?_,⟨rfl,rfl,rfl,by simp only [e1,e2,e3],by simp⟩,rfl⟩
  simp [MachoArgs.set_platform_version,platform_set M (id := id) (low := low) (sdk := sdk) (by rw [e1]; exact same),core.result.Result.map_err]

/-- The older options, which don't count beside `-platform_version`. -/
theorem platform_legacy {m : MachoArgs (σ := σ)} {o o' : MachoLink.Options} {p : MachoLink.Platform} (M : Aimed m.platform o) (h : o.target p false = .ok o')
    {id low : Std.U32} (e1 : id.val = p.id) (e2 : low.val = p.minimum) (e3 : low.val = p.sdk) (mac : p.id = 1) :
    ∃ q, MachoArgs.set_legacy_version m id low = ok (.Ok (),{ m with platform := q }) ∧ Aimed q o' ∧ (o' = o ∨ o' = { o with platform := some p, exact := false }) := by
  have ne (a : PlatformSource) : core.cmp.PartialEq.ne.trait_default PlatformSource.Insts.CoreCmpPartialEqPlatformSource a .Explicit = ok (!(a matches .Explicit)) := by
    cases a <;> simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,PlatformSource.Insts.CoreCmpPartialEqPlatformSource.eq,
      Discriminant.read_discriminant,PlatformSource.read_discriminant]
  unfold MachoLink.Options.target at h
  cases ex : o.exact with
  | true =>
    simp only [ex,Bool.not_false,Bool.and_self,ite_true] at h
    cases h
    have src : m.platform.source = .Explicit := by
      obtain ⟨_,_,f3⟩ := M
      cases z : o.platform with
      | none => rw [z] at f3; rw [f3.2] at ex; cases ex
      | some p0 => rw [z] at f3; rw [f3.1,ex]; rfl
    refine ⟨m.platform,?_,M,.inl rfl⟩
    simp [MachoArgs.set_legacy_version,PlatformOptions.set_legacy,ne,src,core.result.Result.map_err]
  | false =>
    simp only [ex,Bool.not_false,Bool.false_and,Bool.false_eq_true,ite_false] at h
    obtain ⟨same,h⟩ := needed h
    cases h
    have src : ∀ z, m.platform.source = z → (z matches .Explicit) = false := by
      rintro z rfl
      obtain ⟨_,_,f3⟩ := M
      cases y : o.platform with
      | none => rw [y] at f3; rw [f3.1]
      | some p0 => rw [y] at f3; rw [f3.1,ex]; rfl
    refine ⟨⟨(id,low,low),none,none,.Legacy⟩,?_,⟨rfl,rfl,rfl,by simp only [e1,e2,e3]; exact ⟨by rw [← e2,e3],fun _ => mac⟩⟩,.inr rfl⟩
    simp [MachoArgs.set_legacy_version,PlatformOptions.set_legacy,ne,src _ rfl,M.2.1,core.option.Option.unwrap_or,lift,
      platform_set M (id := id) (low := low) (sdk := low) (by rw [e1]; exact same),core.result.Result.map_err,core.result.Result.Insts.CoreOpsTry.branch]

theorem gives {α β : Type} {m : CoreLink.Result α} {f : α → β} {y : β} (h : (do let x ← m; pure (f x)) = (.ok y : CoreLink.Result β)) : ∃ x, m = .ok x ∧ f x = y := by
  cases m with
  | error e => cases h
  | ok x => cases h; exact ⟨x,rfl,rfl⟩

theorem reads {α β : Type} {m : CoreLink.Result α} {f : α → CoreLink.Result β} {y : β} (h : (do let x ← m; f x) = (.ok y : CoreLink.Result β)) : ∃ x, m = .ok x ∧ f x = .ok y := by
  cases m with
  | error e => cases h
  | ok x => exact ⟨x,rfl,h⟩

theorem copied {s : Slice Std.U8} {v} (h : alloc.slice.Slice.to_vec core.clone.CloneU8 s = ok v) : v.val = s.val := by
  have := alloc.slice.Slice.to_vec_spec core.clone.CloneU8 s (fun _ _ => rfl)
  rw [h] at this
  simp only [WP.spec_ok] at this
  rw [this]; rfl

/-- One more pattern. -/
theorem add_ok {ps : Option (alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ)))} {b : Slice Std.U8} {q}
    (run : bald_args_macho_settings.setting.add_pattern ps b = ok q) :
    (q.1 = .Ok () ∧ ∃ p qs, (∃ v : alloc.vec.Vec Std.U8, v.val = b.val ∧ bald_symbol_pattern.bytes.BytePattern.parse v = ok (.Ok p)) ∧ q.2 = some qs ∧ qs.val = (ps.elim [] (·.val)) ++ [p]) ∨
      ∃ e, q.1 = .Err e := by
  unfold bald_args_macho_settings.setting.add_pattern at run
  peel run with v ve
  peel run with p pe
  peel run with cf ce
  rcases ParseRun.branched.mp ce with ⟨y,rfl,rfl⟩ | ⟨z,rfl,rfl⟩
  · left
    peel run with w we
    obtain ⟨w,back⟩ := w
    peel run with w' wp
    rw [← given run]
    have parse : bald_symbol_pattern.bytes.BytePattern.parse v = ok (.Ok y) := by
      unfold bald_args_macho_settings.setting.parse_pattern at pe
      peel pe with q' qe
      rw [qe,ParseRun.mapped pe]
    have added := pushed wp
    cases ps with
    | none =>
      simp [core.option.Option.get_or_insert_default,alloc.vec.Vec.Insts.CoreDefaultDefault] at we
      peel we with n0 ne
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (given we)
      have : n0.val = [] := by rw [← given ne]; rfl
      exact ⟨rfl,y,w',⟨v,copied ve,parse⟩,rfl,by rw [added,this]; rfl⟩
    | some ps =>
      simp [core.option.Option.get_or_insert_default] at we
      obtain ⟨rfl,rfl⟩ := we
      exact ⟨rfl,y,w',⟨v,copied ve,parse⟩,rfl,added⟩
  · right
    dsimp only at run
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at run
    exact ⟨_,by rw [← run]⟩

theorem pattern_ok {ps : Option (alloc.vec.Vec (bald_symbol_pattern.bytes.BytePattern (σ := σ)))} {ws files : List String} (h : Patterns ps ws files) {b : Slice Std.U8} {x : String}
    (u : b.val = bytes x) {q} (run : bald_args_macho_settings.setting.add_pattern ps b = ok q) : q.1 = .Ok () ∧ Patterns q.2 (ws ++ [CoreLink.named x]) files ∨ ∃ e, q.1 = .Err e := by
  rcases add_ok run with ⟨e,p,qs,⟨v,v1,v2⟩,e1,e2⟩ | h
  · refine .inl ⟨e,?_⟩
    rw [e1]
    refine ⟨by simp,fun texts f => ?_⟩
    have one : Pattern_ p (CoreLink.named x) := ⟨x,v,v1.trans u,v2,rfl⟩
    cases ps with
    | none =>
      obtain ⟨rfl,rfl⟩ := h
      cases f
      exact ⟨[CoreLink.named x],by simp,by rw [e2]; exact .cons one .nil⟩
    | some ps =>
      obtain ⟨all,perm,each⟩ := h.2 texts f
      refine ⟨all ++ [CoreLink.named x],?_,by rw [e2]; exact List.rel_append each (.cons one .nil)⟩
      rw [List.append_assoc]
      exact (perm.append_right _).trans (by rw [List.append_assoc]; exact List.perm_append_comm.append_left ws)
  · exact .inr h

/-- Options that this proves. -/
def parsed : List String := ["-arch","-undefined","-objc_abi_version","-headerpad","-stack_size","-exported_symbol","-unexported_symbol",
  "-macosx_version_min","-macos_version_min"]

theorem parsed_ok {m0 : MachoArgs (σ := σ)} {o o' : MachoLink.Options} (M : Means m0 s o) {w x : String} {f : MachoLink.Options → String → CoreLink.Result MachoLink.Options}
    (k : (w,f) ∈ MachoLink.Options.values) (into : w ∈ parsed) (v : f o x = .ok o') {a : Str} (t : Text a w) {ws : List String} (c : Sees it i (x::ws)) {r : Out σ I}
    (run : s.on it a i d = ok r) : Reads it m0 o' ws r := by
  obtain ⟨b,j,n,u,c⟩ := c
  simp only [parsed,List.mem_cons,List.not_mem_nil,or_false] at into
  rcases into with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [MachoLink.Options.values,List.mem_cons,Prod.mk.injEq,String.reduceEq,false_and,false_or,or_false,true_and,List.not_mem_nil] at k <;> subst k
  · -- -arch
    dsimp only at v
    split at v
    · rename_i g found
      cases v
      have m := MachoLink.Options.lookup_mem found
      simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
      rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        (have is := u.lit (small (by decide +kernel)); subst is
         setting_run [TargetArch.parse]
         settled
         exact .inl ⟨rfl,{ M with arch := rfl, syntax_ := rfl },c⟩)
    · cases v
  · -- -undefined
    dsimp only at v
    split at v
    · cases v
      have is := u.lit (small (by decide +kernel)); subst is
      setting_run []
      settled
      exact .inl ⟨rfl,{ M with lookup := rfl },c⟩
    · cases v
      have is := u.lit (small (by decide +kernel)); subst is
      setting_run []
      settled
      exact .inl ⟨rfl,{ M with lookup := rfl },c⟩
    · cases v
  · -- -objc_abi_version
    obtain ⟨two,v⟩ := needed v
    cases v
    obtain rfl := eq_of_beq two
    have is := u.lit (small (by decide +kernel)); subst is
    setting_run []
    settled
    exact .inl ⟨rfl,{ M with },c⟩
  · -- -headerpad
    obtain ⟨m,z,rfl⟩ := gives v
    obtain ⟨q',e1,e2⟩ := size_read z u (o := "-headerpad") (by simp) (small (by decide +kernel))
    setting_run [e1]
    cases q' with
    | Err e' =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
    | Ok n' =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with padding := e2 _ rfl },c⟩
  · -- -stack_size
    obtain ⟨m,z,rfl⟩ := gives v
    obtain ⟨q',e1,e2⟩ := size_read z u (o := "-stack_size") (by simp) (small (by decide +kernel))
    setting_run [e1]
    cases q' with
    | Err e' =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
    | Ok n' =>
      simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with stack := e2 _ rfl },c⟩
  · -- -exported_symbol
    cases v
    obtain ⟨b',e1,e2⟩ := asBytes b
    setting_run [M.exported.2,e1]
    peel e with y ye
    obtain ⟨y1,y2⟩ := y
    rcases pattern_ok M.exported.1 (e2.trans (text_iff.mp u)) ye with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with exported := ⟨ps,rfl⟩ },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · -- -unexported_symbol
    cases v
    obtain ⟨b',e1,e2⟩ := asBytes b
    setting_run [e1]
    peel e with y ye
    obtain ⟨y1,y2⟩ := y
    rcases pattern_ok M.unexported (e2.trans (text_iff.mp u)) ye with ⟨rfl,ps⟩ | ⟨e',rfl⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch] at e
      settled
      exact .inl ⟨rfl,{ M with unexported := ps },c⟩
    · simp [core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,core.convert.FromSame] at e
      exact .inr ⟨_,no _ (by rw [← e])⟩
  · -- -macosx_version_min
    obtain ⟨m,z,v⟩ := reads v
    obtain ⟨m',z',v⟩ := reads v
    obtain rfl : m = m' := by rw [z] at z'; cases z'; rfl
    obtain ⟨low,e1,e2⟩ := deployment u z
    setting_run [bald_args_macho_settings.setting.version_min_platform,e1,core.result.Result.map_err]
    obtain ⟨q',f1,f2,f3⟩ := platform_legacy (m := { s.macho with ld64_syntax := true }) (id := 1#u32) (low := low) M.platform v rfl e2 e2 rfl
    rw [f1] at e
    simp [core.result.Result.Insts.CoreOpsTry.branch] at e
    settled
    rcases f3 with rfl | rfl
    · exact .inl ⟨rfl,{ M with platform := f2, syntax_ := rfl },c⟩
    · exact .inl ⟨rfl,{ M with platform := f2, syntax_ := rfl },c⟩
  · -- -macos_version_min
    obtain ⟨m,z,v⟩ := reads v
    obtain ⟨m',z',v⟩ := reads v
    obtain rfl : m = m' := by rw [z] at z'; cases z'; rfl
    obtain ⟨low,e1,e2⟩ := deployment u z
    setting_run [bald_args_macho_settings.setting.version_min_platform,e1,core.result.Result.map_err]
    obtain ⟨q',f1,f2,f3⟩ := platform_legacy (m := { s.macho with ld64_syntax := true }) (id := 1#u32) (low := low) M.platform v rfl e2 e2 rfl
    rw [f1] at e
    simp [core.result.Result.Insts.CoreOpsTry.branch] at e
    settled
    rcases f3 with rfl | rfl
    · exact .inl ⟨rfl,{ M with platform := f2, syntax_ := rfl },c⟩
    · exact .inl ⟨rfl,{ M with platform := f2, syntax_ := rfl },c⟩
#print axioms parsed_ok
end bald_args_macho_words
