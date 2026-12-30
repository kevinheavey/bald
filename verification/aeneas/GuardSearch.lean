import ResolveMeant

/-! `guard.search`, which finds what the tables of handlers and guards list, finds what a relocation to the name does. It runs earlier, when the
names of weak fallbacks have no definitions of their own: `loc` finds those. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations bald_pe_image_relocations.bald_pe_resolve_target PeLink.Meaning ResolveName
namespace GuardSearch
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Local (F : Type) := core.ops.function.Fn F (Slice Std.U8) (Option bald_pe_write_plan.Def)

/-- The tables of the search. A local fallback defines a name that is not defined and not a number. -/
noncomputable def listing (c : RelocTargetContext) {F : Type} (inst : Local F) (loc : F) : Tables :=
  { tables c with
    definition := fun n => (tables c).definition n <|>
      if (tables c).absolute n = none then (ask (inst.call loc) n).map fun d => (d.rva.val,d.out.val) else none }

/-- What the search returns, in plain types. -/
def seen : guard.Listed → Found
  | .Definition d => .address d.rva.val (some d.out.val)
  | .Import a => .address a.val none

abbrev Goes (T : Tables) (first n : Slice Std.U8) : Prop := ∀ r, T.Finds none (text first) (text n) r → T.Finds none (text first) (text first) r

/-- What a step of the loop has to leave. -/
abbrev Leaves (T : Tables) (first : Slice Std.U8) (r : ControlFlow (core.ops.range.RangeInclusive Std.Usize × Slice Std.U8) (Option guard.Listed)) : Prop :=
  match r with
  | cont y => Goes T first y.2
  | done r => ∀ t, r = some t → T.Finds none (text first) (text first) (seen t)

/-- The search from the weak names on. -/
def rest (c : RelocTargetContext) (it : core.ops.range.RangeInclusive Std.Usize) (n : Slice Std.U8) :
    Result (ControlFlow (core.ops.range.RangeInclusive Std.Usize × Slice Std.U8) (Option guard.Listed)) := do
  let w ← inNames c.coff_weak n
  match w with
  | none =>
    let a ← inImports c.thunk_rvas n
    match a with
    | none =>
      let w ← inNames c.alternate_names n
      let cf ← core.option.Try.branch w
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val => ok (cont (it,val))
      | core.ops.control_flow.ControlFlow.Break residual =>
        let o ← core.option.FromResidual.from_residual guard.Listed residual
        ok (done o)
    | some a => ok (done (some (guard.Listed.Import a)))
  | some w => ok (cont (it,w))

theorem later {F : Type} {inst : Local F} {loc : F} {c : RelocTargetContext} {first n : Slice Std.U8} {it} {r}
    (inv : Goes (listing c inst loc) first n) (open_ : (listing c inst loc).Open (text n)) (run : rest c it n = ok r) :
    Leaves (listing c inst loc) first r := by
  unfold rest at run
  obtain ⟨w,hw,run⟩ := step run
  have hw : (listing c inst loc).weak (text n) = w.map text := by simp only [listing,tables,ask_ok hw]
  cases w with
  | some w =>
    cases ok_inj run
    exact fun r h => inv r (.weak open_ hw (fun v h => by cases h.2.2) h)
  | none =>
  obtain ⟨a,ha,run⟩ := step run
  have ha : (listing c inst loc).thunk (text n) = a.map (·.val) := by simp only [listing,tables,ask_ok ha]
  cases a with
  | some a =>
    cases ok_inj run
    intro t e
    cases e
    exact inv _ (.thunk open_ hw ha)
  | none =>
  obtain ⟨w,hw',run⟩ := step run
  have hw' : (listing c inst loc).alternate (text n) = w.map text := by simp only [listing,tables,ask_ok hw']
  cases w with
  | none =>
    simp only [core.option.Try.branch,core.option.FromResidual.from_residual,bind_ok] at run
    cases ok_inj run
    nofun
  | some w =>
    simp only [core.option.Try.branch,bind_ok] at run
    cases ok_inj run
    exact fun r h => inv r (.alternate open_ hw ha hw' h)

/-- **What the search returns for a table without slots, `Tables.Finds` finds.** -/
theorem search_finds {F : Type} {inst : Local F} {original : Slice Std.U8} {c : RelocTargetContext} {loc : F} {t : guard.Listed}
    (run : guard.search inst original c false loc = ok (some t)) :
    (listing c inst loc).Finds none (text original) (text original) (seen t) := by
  unfold guard.search at run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  unfold guard.search_loop at run
  refine PartialLoop.returns (inv := fun (_,n) => Goes (listing c inst loc) original n)
    (post := fun r => ∀ t, r = some t → (listing c inst loc).Finds none (text original) (text original) (seen t)) ?_ (fun _ h => h) run t rfl
  rintro ⟨it,n⟩ r inv body
  dsimp only at body inv
  unfold guard.search_loop.body at body
  obtain ⟨⟨o,it'⟩,_,body⟩ := step body
  cases o with
  | none => cases ok_inj body; nofun
  | some _ =>
  obtain ⟨d,hd,body⟩ := step body
  have hd : (tables c).definition (text n) = d.map fun d => (d.rva.val,d.out.val) := by simp only [tables,ask_ok hd]
  cases d with
  | some d =>
    cases ok_inj body
    intro t e
    cases e
    exact inv _ (.definition (by simp [listing,hd]))
  | none =>
  obtain ⟨v,hv,body⟩ := step body
  have hv : (tables c).absolute (text n) = v.map (·.val) := by simp only [tables,ask_ok (f := inNames _) hv]
  cases v with
  | some v =>
    simp only [core.option.Option.is_some,Option.isSome_some,ite_true] at body
    cases ok_inj body
    nofun
  | none =>
  simp only [core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,ite_false] at body
  obtain ⟨d,hl,body⟩ := step body
  have hd : (listing c inst loc).definition (text n) = d.map fun d => (d.rva.val,d.out.val) := by
    simp only [listing,hd,hv,Option.map_none,ite_true,ask_ok hl]; rfl
  cases d with
  | some d =>
    cases ok_inj body
    intro t e
    cases e
    exact inv _ (.definition hd)
  | none =>
  obtain ⟨b,hb,body⟩ := step body
  have hb := base hb
  subst hb
  by_cases isBase : text n = "__ImageBase"
  · simp only [isBase,decide_true,ite_true] at body
    cases ok_inj body
    nofun
  simp only [isBase,decide_false,Bool.false_eq_true,ite_false] at body
  obtain ⟨x,hx,body⟩ := step body
  have hx := strip hx
  cases x with
  | none =>
    have := later inv ⟨hd,hv,isBase,fun x e => absurd e (hx x)⟩ body
    cases r <;> exact this
  | some x =>
    obtain ⟨a,ha,body⟩ := step body
    have ha : (listing c inst loc).slot (text x) = a.map (·.val) := by simp only [listing,tables,ask_ok (f := inImports _) ha]
    dsimp only at hx
    cases a with
    | some a =>
      simp only [Bool.false_eq_true,ite_false] at body
      cases ok_inj body
      nofun
    | none =>
      have none_ : ∀ y, text n = "__imp_" ++ y → (listing c inst loc).slot y = none := by
        intro y e
        rw [hx] at e
        rw [← cut e,ha]; rfl
      have := later inv ⟨hd,hv,isBase,none_⟩ body
      cases r <;> exact this

/-- The address of what a table lists. -/
def address : guard.Listed → Std.U64
  | .Definition d => d.rva
  | .Import a => a

/-- **A name in the table of handlers has the address that it means.** -/
theorem search_right {F : Type} {inst : Local F} {original : Slice Std.U8} {c : RelocTargetContext} {loc : F} {t : guard.Listed} {a : Assigned} {x : Selected}
    (fits : (listing c inst loc).Fits a x) (run : guard.search inst original c false loc = ok (some t)) {p : Nat ⊕ Nat}
    (means : Tables.means a x (text original) = some p) : p = .inl (address t).val := by
  have := fits.finds (own := none) (first := text original) (by rintro _ _ _ _ _ ⟨_,_,h⟩; cases h) (search_finds run) means
  cases t <;> exact this

#print axioms search_finds
#print axioms search_right
end GuardSearch
