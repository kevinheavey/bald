import LinkedNames

/-! Bald defines `__start_X` and `__stop_X` if it finds the section X. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_bind_undefined
universe v w
open bald_resolve_types (Global Definition)
open NameBytes (bytes)
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
variable {σ : Type} [Foreign σ] [Calls σ] {S : Type} {inst : bind.Surroundings (σ := σ) S} {rules : bind.Rules}

/-- The name is `__start_X` or `__stop_X`, and Bald finds X in every state that its questions lead to. -/
def Marked (inst : bind.Surroundings (σ := σ) S) (start : S) (n : Slice Std.U8) : Prop :=
  ∃ r, bald_resolve_types.start_stop_target n = ok (some r) ∧ ∀ t, Reached inst start t → ∃ t', inst.has_section t r = ok (true,t')

omit [Calls σ] in
private theorem made {g g' : Global (σ := σ)} (ran : bind.define_bound rules g = ok g') : g'.def = .LinkerDefined := by
  unfold bind.define_bound at ran
  split at ran
  · cases equal ran; rfl
  · obtain ⟨_,_,ran⟩ := passed ran
    cases equal ran; rfl

private theorem image_drawn (gnu : rules.symbols.ld_lld = false) {g g' : Global (σ := σ)} (ran : bind.define_image_symbol rules g = ok g') : g'.def = .LinkerDefined := by
  unfold bind.define_image_symbol at ran
  simp only [gnu,Bool.false_eq_true,ite_false] at ran
  repeat' first
    | (split at ran)
    | (with_reducible have more := passed ran
       clear ran
       obtain ⟨x,step,ran⟩ := more)
  all_goals cases equal ran; rfl

/-- **Bald defines such a name**, whatever refers to it. -/
theorem bind_marked (gnu : rules.symbols.ld_lld = false) {start s s' : S} (from_ : Reached inst start s)
    {at_ : Std.Usize} {index} {g g' : Global (σ := σ)} {out out'} {n : Slice Std.U8} (named : bald_resolve_types.Global.impl.name g = ok n)
    (marked : Marked inst start n) (ran : bind.bind inst rules s at_ index g out = ok (g',out',s')) : g'.def = .LinkerDefined := by
  obtain ⟨r,target,found⟩ := marked
  obtain ⟨t,start_,ran⟩ := passed ran
  simp only [gnu,Bool.false_eq_true,ite_false] at start_
  cases equal start_
  simp only [uncurry] at ran
  change Std.bind (bald_resolve_types.Global.impl.name g) _ = _ at ran
  obtain ⟨m,again,ran⟩ := passed ran
  obtain rfl : n = m := equal (named.symm.trans again)
  obtain ⟨⟨b,s1⟩,first_,ran⟩ := passed ran
  simp only [uncurry] at ran
  cases b with
  | true =>
    obtain ⟨g1,step,ran⟩ := passed ran
    cases equal ran
    exact image_drawn gnu step
  | false =>
    simp only [Bool.false_eq_true,ite_false] at ran
    obtain ⟨x,second,ran⟩ := passed ran
    have yes : x.1 = true := by
      obtain ⟨m,again,second⟩ := passed second
      obtain rfl : n = m := equal (named.symm.trans again)
      obtain ⟨o,is,second⟩ := passed second
      obtain rfl : some r = o := equal (target.symm.trans is)
      obtain ⟨⟨b,s2⟩,has,second⟩ := passed second
      obtain ⟨t',found⟩ := found s1 (from_.trans (image_reached first_))
      cases equal (found.symm.trans has)
      simp only [uncurry,ite_true,gnu,Bool.false_eq_true,ite_false] at second
      rw [← equal second]
    obtain ⟨b,g1,s2⟩ := x
    obtain rfl : b = true := yes
    simp only [uncurry,ite_true] at ran
    obtain ⟨g2,step,ran⟩ := passed ran
    obtain ⟨_,_,ran⟩ := passed ran
    cases equal ran
    exact made step

/-- The same for the whole list of names. -/
theorem all_marked (gnu : rules.symbols.ld_lld = false) {s s' : S} {undefined : Slice Std.Usize} (once : (undefined.val.map (·.val)).Nodup)
    {gs gs' : Slice (Global (σ := σ))} {out out'} (ran : bind.bind_all inst rules s gs undefined out = ok (gs',out',s'))
    {i : Nat} (mem : i ∈ undefined.val.map (·.val)) {g g' : Global (σ := σ)} (was : gs.val[i]? = some g) (now : gs'.val[i]? = some g')
    {n : Slice Std.U8} (named : bald_resolve_types.Global.impl.name g = ok n) (marked : Marked inst s n) : g'.def = .LinkerDefined := by
  have step := (all_steps once ran).2 i g g' was now
  rw [ite_eq_left mem] at step
  obtain ⟨_,_,_,_,_,_,_,reached,step⟩ := step
  exact bind_marked gnu reached named marked step

#print axioms bind_marked
#print axioms all_marked
end bald_resolve_bind_undefined
