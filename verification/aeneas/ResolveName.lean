import PeImageRelocations
import PartialLoop
import PeLinkNames

/-! `resolve_name` does the search of `Tables.Finds` in the tables of the layout. Each table is what its lookup returns, so nothing here depends
on how it is stored. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_image_relocations bald_pe_image_relocations.bald_pe_resolve_target PeLink.Meaning
namespace ResolveName
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The bytes of a name, as the Lean linker reads them. -/
def text (s : Slice Std.U8) : String := CoreLink.ofLetters (s.val.map (·.val))

theorem text_inj {s t : Slice Std.U8} (h : text s = text t) : s = t := by
  unfold text CoreLink.ofLetters at h
  have h := congrArg String.toList h
  simp only [String.toList_ofList,List.map_map] at h
  apply (Slice.eq_iff _ _).mpr
  refine List.map_injective_iff.mpr (fun a b e => ?_) h
  have small : ∀ x : Std.U8, (Char.ofNat x.val).toNat = x.val := by
    intro x
    have : x.val < 256 := x.bv.isLt
    rw [Char.toNat_ofNat]
    have : x.val.isValidChar := .inl (by omega)
    simp [this]
  apply UScalar.eq_of_val_eq
  rw [← small a,← small b]
  exact congrArg Char.toNat e

/-- What a lookup finds for a name. -/
noncomputable def ask {α : Type} (f : Slice Std.U8 → Result (Option α)) (n : String) : Option α :=
  open Classical in if h : ∃ s, text s = n then (match (f h.choose).match with | .ok x => x | _ => none) else none

theorem ask_ok {α : Type} {f : Slice Std.U8 → Result (Option α)} {s : Slice Std.U8} {o : Option α} (h : f s = ok o) : ask f (text s) = o := by
  have there : ∃ t, text t = text s := ⟨s,rfl⟩
  unfold ask
  rw [dite_eq_left there,text_inj there.choose_spec,h]
  rfl

/-- What a set says of a name. -/
noncomputable def has (f : Slice Std.U8 → Result Bool) (n : String) : Bool :=
  (ask (fun s => do let b ← f s; ok (if b then some () else none)) n).isSome

theorem has_ok {f : Slice Std.U8 → Result Bool} {s : Slice Std.U8} {b : Bool} (h : f s = ok b) : has f (text s) = b := by
  unfold has
  rw [ask_ok (o := if b then some () else none) (by simp [h])]
  cases b <;> rfl

abbrev Names := std.collections.hash.map.HashMap (Slice Std.U8)
abbrev Imports := std.collections.hash.map.HashMap bstr.bstring.BString

def inNames {V : Type} (m : Names V) (s : Slice Std.U8) : Result (Option V) :=
  std.collections.hash.map.HashMap.get (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) m s

def inImports {V : Type} (m : Imports V) (s : Slice Std.U8) : Result (Option V) :=
  std.collections.hash.map.HashMap.get bstr.bstring.BString.Insts.CoreBorrowBorrowSliceU8 (Slice.Insts.CoreCmpEq core.cmp.EqU8) m s

/-- The tables that the search reads. -/
noncomputable def tables (c : RelocTargetContext) : Tables where
  definition n := (ask (bald_pe_names.names.NameMap.get bald_pe_write_plan.Def.Insts.CoreMarkerCopy c.definitions) n).map fun d => (d.rva.val,d.out.val)
  absolute n := (ask (inNames c.absolutes) n).map (·.val)
  missing n := has (std.collections.hash.set.HashSet.contains (Shared0T.Insts.CoreBorrowBorrow (Slice Std.U8)) (Slice.Insts.CoreCmpEq core.cmp.EqU8) c.unresolved) n
  slot n := (ask (inImports c.import_slot_rvas) n).map (·.val)
  thunk n := (ask (inImports c.thunk_rvas) n).map (·.val)
  weak n := (ask (inNames c.coff_weak) n).map text
  alternate n := (ask (inNames c.alternate_names) n).map text

/-- What the search returns, in plain types. -/
def found (t : bald_pe_write_types.RelocTarget) : Found :=
  match t.kind with
  | .Image out => .address t.rva.val (out.map (·.val))
  | .Absolute => .number t.rva.val
  | .Unresolved => .missing t.rva.val

theorem step {α β : Type} {m : Result α} {f : α → Result β} {y : β} (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := PartialLoop.bound h

/-- The end of a branch that returned. -/
macro "over" h:ident : tactic => `(tactic| (
  simp only [bald_pe_write_types.RelocTarget.image,bald_pe_write_types.RelocTarget.absolute_value,bald_pe_write_types.RelocTarget.placeholder,
    bind_ok,bind_tc_ok,ok.injEq,Bool.false_eq_true,ite_true,ite_false] at $h:ident
  subst $h:ident))

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

abbrev imp : List Std.U8 := [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8]

theorem cut {a b : String} (h : "__imp_" ++ a = "__imp_" ++ b) : a = b := by
  have h := congrArg String.toList h
  rw [String.toList_append,String.toList_append] at h
  exact String.toList_injective (List.append_cancel_left h)

theorem text_imp {s t : Slice Std.U8} (h : s.val = imp ++ t.val) : text s = "__imp_" ++ text t := by
  unfold text CoreLink.ofLetters
  rw [h,List.map_append,List.map_append,String.ofList_append]
  rfl

theorem imp_text {s : Slice Std.U8} {x : String} (h : text s = "__imp_" ++ x) : ∃ t : Slice Std.U8, s.val = imp ++ t.val ∧ text t = x := by
  have h' := congrArg String.toList h
  unfold text CoreLink.ofLetters at h'
  simp only [String.toList_ofList,String.toList_append,List.map_map] at h'
  have cut : s.val.map (Char.ofNat ∘ (·.val)) = imp.map (Char.ofNat ∘ (·.val)) ++ x.toList := h'
  obtain ⟨a,b,e,ha,hb⟩ := List.map_eq_append_iff.mp cut
  have small : b.length ≤ Std.Usize.max := by have := s.length_ineq; rw [e] at this; simp at this; omega
  have one : a = imp := by
    have sa : text (.from a (by have := s.length_ineq; rw [e] at this; simp at this; omega)) = text (.from imp (by simp; scalar_tac)) := by
      unfold text CoreLink.ofLetters
      simp only [Slice.from_val,List.map_map]
      exact congrArg String.ofList ha
    have := congrArg (fun x : Slice Std.U8 => x.val) (text_inj sa)
    simpa using this
  refine ⟨.from b small,by rw [Slice.from_val,e,one],?_⟩
  unfold text CoreLink.ofLetters
  rw [Slice.from_val,List.map_map,hb,String.ofList_toList]

/-- What `strip_prefix` says about `__imp_`. -/
theorem strip {s : Slice Std.U8} {o : Option (Slice Std.U8)} (h : core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize)
    core.cmp.PartialEqU8 s (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8]) = ok o) : match o with
    | some t => text s = "__imp_" ++ text t
    | none => ∀ x, text s ≠ "__imp_" ++ x := by
  rw [core.slice.Slice.strip_prefix_u8 _ _ _ (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8]).to_slice rfl] at h
  have six : (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8]).to_slice.val = imp := by simp [Array.make]
  have len : (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8]).to_slice.length = 6 := by simp
  rw [six,len] at h
  have h := ok_inj h
  by_cases take : s.val.take 6 = imp
  · rw [ite_eq_left take] at h
    subst h
    refine text_imp ?_
    rw [← take]
    simp [Slice.cutAt]
  · rw [ite_eq_right take] at h
    subst h
    intro x hx
    obtain ⟨t,ht,_⟩ := imp_text hx
    exact take (by rw [ht]; simp)

theorem same {a b : Slice Std.U8} {r : Bool} (h : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 a b = ok r) : r = decide (text a = text b) := by
  rw [core.slice.cmp.PartialEqSlice.eq_u8] at h
  have h := ok_inj h
  subst h
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq,decide_eq_true_eq]
  exact ⟨fun h => by unfold text; rw [h],fun h => by rw [text_inj h]⟩

/-- `fallback != Some(name)` -/
theorem other {o : Option (Slice Std.U8)} {n : Slice Std.U8} {r : Bool} (h : core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
    (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))) o (some n) = ok r) : r = decide (o ≠ some n) := by
  cases o with
  | none =>
    simp [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq] at h
    simp [h]
  | some t =>
    simp only [core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,core.cmp.PartialEqOption,core.option.PartialEqOption.eq] at h
    obtain ⟨b,hb,h⟩ := step h
    have hb := same hb
    have h := ok_inj h
    subst h
    subst hb
    by_cases e : t = n
    · simp [e]
    · have : text t ≠ text n := fun h => e (text_inj h)
      simp [e,this]

/-- The number that the caller has for a weak symbol. -/
def number {F : Type} (inst : core.ops.function.Fn F Unit (Option Std.U64)) (f : F) : Option Nat :=
  match (inst.call f ()).match with
  | .ok o => o.map (·.val)
  | _ => none

/-- `name == b"__ImageBase"` -/
theorem base {n : Slice Std.U8} {r : Bool} (h : core.array.equality.SliceArray.eq core.cmp.PartialEqU8 n
    (Array.make 11#usize [95#u8,95#u8,73#u8,109#u8,97#u8,103#u8,101#u8,66#u8,97#u8,115#u8,101#u8]) = ok r) : r = decide (text n = "__ImageBase") := by
  have all : ∀ (a b : List Std.U8), a.length = b.length → List.allM (fun (x,y) => core.cmp.PartialEqU8.eq x y) (a.zip b) = ok (decide (a = b)) := by
    intro a
    induction a with
    | nil =>
      intro b len
      cases b with
      | nil => rfl
      | cons => simp at len
    | cons x a ih =>
      intro b len
      cases b with
      | nil => simp at len
      | cons y b =>
        have ih := ih b (by simpa using len)
        rw [List.zip_cons_cons,List.allM_cons]
        by_cases e : x = y
        · simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,e,ih]
        · simp [core.cmp.PartialEqU8,core.cmp.impls.PartialEqU8.eq,e]
          rfl
  let b : Slice Std.U8 := .from [95#u8,95#u8,73#u8,109#u8,97#u8,103#u8,101#u8,66#u8,97#u8,115#u8,101#u8] (by simp; scalar_tac)
  have is : "__ImageBase" = text b := by simp only [b,text,Slice.from_val]; rfl
  have eq : text n = "__ImageBase" ↔ n.val = b.val := by
    rw [is]
    exact ⟨fun h => by rw [text_inj h],fun h => by unfold text; rw [h]⟩
  have made : (Array.make 11#usize [95#u8,95#u8,73#u8,109#u8,97#u8,103#u8,101#u8,66#u8,97#u8,115#u8,101#u8]).val = b.val := by simp [Array.make,b]
  unfold core.array.equality.SliceArray.eq at h
  rw [made] at h
  split at h
  · rename_i len
    rw [all _ _ len] at h
    rw [← ok_inj h]
    exact decide_eq_decide.mpr eq.symm
  · rename_i len
    rw [← ok_inj h]
    exact (decide_eq_false fun h => len (by rw [eq.mp h])).symm

abbrev Go (F : Type) (inst : core.ops.function.Fn F Unit (Option Std.U64)) (f : F) (c : RelocTargetContext) (first : Slice Std.U8) (n : Slice Std.U8) : Prop :=
  ∀ r, (tables c).Finds (number inst f) (text first) (text n) r → (tables c).Finds (number inst f) (text first) (text first) r

/-- What a step of the loop has to leave. -/
abbrev Ends (F : Type) (inst : core.ops.function.Fn F Unit (Option Std.U64)) (f : F) (c : RelocTargetContext) (first : Slice Std.U8)
    (r : ControlFlow (core.ops.range.RangeInclusive Std.Usize × Slice Std.U8) (core.result.Result bald_pe_write_types.RelocTarget anyhow.Error)) : Prop :=
  match r with
  | cont y => Go F inst f c first y.2
  | done r => ∀ t, r = .Ok t → (tables c).Finds (number inst f) (text first) (text first) (found t)

/-- The first and the last number may stand for a name without a definition. -/
theorem edge {v : Std.U64} {b : Bool} (h : (match v with | 0#uscalar => ok true | 18446744073709551615#uscalar => ok true | _ => ok false) = ok b) :
    b = decide (v.val = 0 ∨ v.val = 2^64-1) := by
  split at h <;> have h := ok_inj h <;> subst h
  · rfl
  · rfl
  · rename_i zero last
    refine (decide_eq_false fun h => ?_).symm
    rcases h with h | h
    · exact zero (UScalar.eq_of_val_eq h)
    · exact last (UScalar.eq_of_val_eq h)

/-- The search from the weak names on. -/
def rest {F : Type} (inst : core.ops.function.Fn F Unit (Option Std.U64)) (c : RelocTargetContext) (original : Slice Std.U8) (f : F)
    (it : core.ops.range.RangeInclusive Std.Usize) (n : Slice Std.U8) :
    Result (ControlFlow (core.ops.range.RangeInclusive Std.Usize × Slice Std.U8) (core.result.Result bald_pe_write_types.RelocTarget anyhow.Error)) := do
  let w ← inNames c.coff_weak n
  match w with
  | none =>
    let a ← inImports c.thunk_rvas n
    match a with
    | none =>
      let w ← inNames c.alternate_names n
      match w with
      | none =>
        let s ← bald_pe_names.undefined_symbol original (toStr "") PLAIN
        let e ← bald_error.resolution (core.convert.IntoFrom (core.convert.FromSame String)) s
        ok (done (core.result.Result.Err e))
      | some next => ok (cont (it,next))
    | some a => let t ← bald_pe_write_types.RelocTarget.image a none; ok (done (core.result.Result.Ok t))
  | some w =>
    let b ← core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 n original
    if b then
      let x ← core.slice.Slice.strip_prefix (Array.Insts.CoreSliceSlicePattern Std.U8 6#usize) core.cmp.PartialEqU8 w
        (Array.make 6#usize [95#u8,95#u8,105#u8,109#u8,112#u8,95#u8])
      let ne ← core.cmp.PartialEq.ne.trait_default (core.cmp.PartialEqOption
        (core.cmp.PartialEqShared (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8))) x (some n)
      if ne then
        let v ← inst.call f ()
        match v with
        | none => ok (cont (it,w))
        | some v => let t ← bald_pe_write_types.RelocTarget.absolute_value v; ok (done (core.result.Result.Ok t))
      else ok (cont (it,w))
    else ok (cont (it,w))

theorem later {F : Type} {inst : core.ops.function.Fn F Unit (Option Std.U64)} {f : F} {c : RelocTargetContext} {first n : Slice Std.U8} {it}
    {r} (inv : Go F inst f c first n) (open_ : (tables c).Open (text n)) (run : rest inst c first f it n = ok r) : Ends F inst f c first r := by
  unfold rest at run
  obtain ⟨w,hw,run⟩ := step run
  have hw : (tables c).weak (text n) = w.map text := by simp only [tables,ask_ok hw]
  cases w with
  | none =>
    obtain ⟨a,ha,run⟩ := step run
    have ha : (tables c).thunk (text n) = a.map (·.val) := by simp only [tables,ask_ok ha]
    cases a with
    | some a =>
      over run
      intro t e
      cases e
      exact inv _ (.thunk open_ hw ha)
    | none =>
      obtain ⟨w,hw',run⟩ := step run
      have hw' : (tables c).alternate (text n) = w.map text := by simp only [tables,ask_ok hw']
      cases w with
      | none =>
        obtain ⟨_,_,run⟩ := step run
        obtain ⟨_,_,run⟩ := step run
        over run
        nofun
      | some w =>
        over run
        exact fun r h => inv r (.alternate open_ hw ha hw' h)
  | some w =>
    have go : (∀ v, ¬PeLink.Meaning.Tables.Null (number inst f) (text first) (text n) (text w) v) → Go F inst f c first w := fun no r h => inv r (.weak open_ hw no h)
    obtain ⟨b,hb,run⟩ := step run
    have hb := same hb
    cases b with
    | false =>
      over run
      exact go fun v h => of_decide_eq_false hb.symm h.1
    | true =>
    have hb := of_decide_eq_true hb.symm
    obtain ⟨x,hx,run⟩ := step run
    have hx := strip hx
    obtain ⟨b,hn,run⟩ := step run
    have hn := other hn
    cases b with
    | false =>
      over run
      have hn : x = some n := by simpa using of_decide_eq_false hn.symm
      subst hn
      exact go fun v h => h.2.1 hx
    | true =>
    have hn := of_decide_eq_true hn.symm
    have apart : text w ≠ "__imp_" ++ text n := by
      cases x with
      | none => exact hx (text n)
      | some t =>
        intro e
        dsimp only at hx
        rw [hx] at e
        exact hn (congrArg some (text_inj (cut e)))
    obtain ⟨v,hv,run⟩ := step run
    have hv : number inst f = v.map (·.val) := by simp [number,hv]
    cases v with
    | none =>
      over run
      exact go fun v h => by rw [hv] at h; cases h.2.2
    | some v =>
      over run
      intro t e
      cases e
      exact inv _ (.null open_ hw ⟨hb,apart,hv⟩)

/-- **What `resolve_name` returns, the search finds.** -/
theorem name_finds {F : Type} {inst : core.ops.function.Fn F Unit (Option Std.U64)} {original : Slice Std.U8} {c : RelocTargetContext} {f : F}
    {t : bald_pe_write_types.RelocTarget} (run : resolve_name inst original c f = ok (.Ok t)) :
    (tables c).Finds (number inst f) (text original) (text original) (found t) := by
  unfold resolve_name at run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  obtain ⟨_,_,run⟩ := step run
  unfold resolve_name_loop at run
  refine PartialLoop.returns (inv := fun (_,n) => ∀ r, (tables c).Finds (number inst f) (text original) (text n) r →
      (tables c).Finds (number inst f) (text original) (text original) r)
    (post := fun r => ∀ t, r = .Ok t → (tables c).Finds (number inst f) (text original) (text original) (found t)) ?_ (fun _ h => h) run t rfl
  rintro ⟨it,n⟩ r inv body
  dsimp only at body inv
  unfold resolve_name_loop.body at body
  obtain ⟨⟨o,it'⟩,_,body⟩ := step body
  cases o with
  | none =>
    obtain ⟨_,_,body⟩ := step body
    obtain ⟨_,_,body⟩ := step body
    over body
    nofun
  | some _ =>
  obtain ⟨d,hd,body⟩ := step body
  have hd : (tables c).definition (text n) = d.map fun d => (d.rva.val,d.out.val) := by simp only [tables,ask_ok hd]
  cases d with
  | some d =>
    over body
    intro t e
    cases e
    exact inv _ (.definition hd)
  | none =>
  obtain ⟨v,hv,body⟩ := step body
  have hv : (tables c).absolute (text n) = v.map (·.val) := by simp only [tables,ask_ok (f := inNames _) hv]
  cases v with
  | some v =>
    obtain ⟨b,hb,body⟩ := step body
    have hb : b = decide (v.val = 0 ∨ v.val = 2^64-1) := edge hb
    have own := inv _ (.absolute hd hv)
    cases b with
    | true =>
      have hb := of_decide_eq_true hb.symm
      simp only [ite_true] at body
      obtain ⟨m,hm,body⟩ := step body
      have hm : (tables c).missing (text n) = m := has_ok hm
      cases m <;> over body <;> intro t e <;> cases e
      · rw [ite_eq_right (by simp [hm])] at own; exact own
      · rw [ite_eq_left ⟨hb,hm⟩] at own; exact own
    | false =>
      have hb := of_decide_eq_false hb.symm
      over body
      intro t e
      cases e
      rw [ite_eq_right (fun h => hb h.1)] at own
      exact own
  | none =>
  obtain ⟨b,hb,body⟩ := step body
  have hb := base hb
  subst hb
  by_cases isBase : text n = "__ImageBase"
  · simp only [isBase,decide_true,ite_true] at body
    over body
    intro t e
    cases e
    rw [isBase] at inv hd hv
    exact inv _ (.base hd hv)
  simp only [isBase,decide_false,Bool.false_eq_true,ite_false] at body
  obtain ⟨x,hx,body⟩ := step body
  have hx := strip hx
  cases x with
  | none =>
    have := later inv ⟨hd,hv,isBase,fun x e => absurd e (hx x)⟩ body
    cases r <;> exact this
  | some x =>
    obtain ⟨a,ha,body⟩ := step body
    have ha : (tables c).slot (text x) = a.map (·.val) := by simp only [tables,ask_ok (f := inImports _) ha]
    dsimp only at hx
    cases a with
    | some a =>
      over body
      intro t e
      cases e
      rw [hx] at inv hd hv
      exact inv _ (.slot hd hv ha)
    | none =>
      have none_ : ∀ y, text n = "__imp_" ++ y → (tables c).slot y = none := by
        intro y e
        rw [hx] at e
        rw [← cut e,ha]; rfl
      have := later inv ⟨hd,hv,isBase,none_⟩ body
      cases r <;> exact this

#print axioms name_finds
end ResolveName
