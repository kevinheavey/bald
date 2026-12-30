import WasmScanReader
import WasmLinkParseMain

/-! The names that an archive member offers, symbol by symbol. -/
open Aeneas Aeneas.Std Result
open PartialLoop (bound)
open LinkBytes (bytes raw)
open CoreLink (Get Codec)
open WasmParse (Meets Fails named Same Same64)
open WasmLink (symbolEntry)
namespace WasmScan
set_option linter.unusedSimpArgs false

variable {σ : Type} [bald_wasm_archive.Foreign σ] [bald_wasm_archive.Calls σ]

/-- Whether other files can use this definition. -/
def offers (s : WasmLink.Symbol) : Bool := s.definition != .undefined && s.flags &&& 3 != 2 && s.kind != .section_

abbrev Names := alloc.vec.Vec Str
abbrev Out := core.result.Result Unit bald_wasm_archive.anyhow.Error × Reader × Names

/-- `out` has the names of `found` after those of `names`. -/
def Added (names : Names) (found : List String) (out : Names) : Prop := out.val.map named = names.val.map named ++ found

/-- The step has read `x`, and kept its name if others can use it. -/
def Kept (names : Names) (out : Out) (r : WasmParse.Reader) (x : WasmLink.Symbol) : Prop :=
  ∃ v, out = (.Ok (),back r,v) ∧ Added names (if offers x then [x.name] else []) v
def Stopped (out : Out) : Prop := ∃ e s v, out = (.Err e,s,v)

theorem pushed (names : Names) (z : Str) (room : names.val.length < Std.Usize.max) :
    ∃ v, alloc.vec.Vec.push names z = ok v ∧ v.val = names.val ++ [z] := by
  obtain ⟨v,run,is⟩ := Straight.result (alloc.vec.Vec.push_spec names z room)
  exact ⟨v,run,is⟩

macro "stops" : tactic => `(tactic| (
  intro e s
  exact ⟨_,(Straight.pass rfl _).trans ((Straight.pass (WasmParse.passed e) _).trans rfl),_,_,_,rfl⟩))

/-- The end of a step that has read the name. -/
theorem kept (names : Names) (room : names.val.length < Std.Usize.max) {z : Str} {x : WasmLink.Symbol} {seen : Bool} (s : Reader) (name_ : named z = x.name) (h : seen = offers x) :
    Meets (there s) (Pure.pure x) (Kept names) Stopped (if seen = true then (do let v ← alloc.vec.Vec.push names z; ok (.Ok (),s,v)) else ok (.Ok (),s,names)) := by
  cases seen with
  | true =>
    obtain ⟨v,run,is⟩ := pushed names z room
    refine (Meets.pure (x := (.Ok (),s,v)) ⟨v,rfl,?_⟩).as (Straight.pass run _)
    rw [← h]; simp [Added,is,name_]
  | false => exact Meets.pure ⟨names,rfl,by rw [← h]; simp [Added]⟩

theorem passed_over (names : Names) {x : WasmLink.Symbol} (s : Reader) (h : offers x = false) :
    Meets (there s) (Pure.pure x) (Kept names) Stopped (ok (.Ok (),s,names)) :=
  Meets.pure ⟨names,rfl,by rw [h]; simp [Added]⟩

theorem map_step {α β γ : Type} (f : α → β) (g : Get α) (k : β → Get γ) : ((f <$> g) >>= k) = (g >>= fun x => k (f x)) := by
  funext b p
  simp only [Bind.bind,Functor.map]
  cases g b p <;> rfl

theorem offers_not {x : WasmLink.Symbol} (h : x.definition = .undefined) : offers x = false := by simp [offers,h]

/-- `?` on the next number or name. -/
macro "take " h:term " with " v:ident s:ident w:ident same:ident is:ident : tactic => `(tactic| (
  refine step $h (fun $v $s $w $same $is => ?_) (by stops)
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only))

theorem symbol_meets (n : WasmLink.Numbered) (r : Reader) (names : Names) (room : names.val.length < Std.Usize.max) :
    Meets (there r) (symbolEntry n) (Kept names) Stopped (bald_wasm_archive.archive.symbol r names) := by
  unfold symbolEntry bald_wasm_archive.archive.symbol
  refine step (byte_meets r) (fun kind s k same is => ?_) (by stops)
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  refine step (u32_meets s) (fun flags s f same is' => ?_) (by stops)
  refine Meets.as ?_ (Straight.pass rfl _)
  dsimp only
  refine Meets.check fun good => ?_
  subst is
  have is' : flags.val = f := is'
  have low : f &&& 3 ≠ 3 := by simpa using (Bool.and_eq_true_iff.mp good).2
  have four := WasmParse.bit_clear flags (m := 16#u32) 4 rfl
  rw [is'] at four
  have sixth := WasmParse.bit_clear flags (m := 64#u32) 6 rfl
  rw [is'] at sixth
  have three : (flags &&& 3#u32 = 3#u32) = False := eq_false fun e => low (by have := (WasmParse.low_is flags 3#u32).mp e; rwa [is'] at this)
  have two : (flags &&& 3#u32 != 2#u32) = (f &&& 3 != 2) := by
    have := WasmParse.low_is flags 2#u32
    rw [is'] at this
    by_cases e : flags &&& 3#u32 = 2#u32
    · rw [e,this.mp e]; rfl
    · have no : f &&& 3 ≠ 2 := fun h => e (this.mpr h)
      rw [bne_iff_ne.mpr e,bne_iff_ne.mpr no]
  simp only [lift,bind_ok,two,three,bne_iff_ne,ne_eq,not_false_eq_true,ite_true,ite_false]
  have five (h : kind.val ≤ 5) : bald_wasm_archive.anyhow.__private.not bald_wasm_archive.Bool.Insts.Anyhow__privateNotBool (decide (kind ≤ 5#u8)) = ok false := by
    rw [show decide (kind ≤ 5#u8) = true from decide_eq_true h]; rfl
  by_cases u : f.testBit 4 = true
  · -- An undefined symbol offers nothing.
    have six : ¬ (flags &&& 16#u32 = 0#u32) := fun e => by rw [four.mp e] at u; cases u
    simp only [six,ite_false]
    refine Meets.as ?_ (Straight.pass rfl _)
    by_cases one : kind = 1#u8
    · subst one
      rw [show raw 1#u8 = 1 by decide,ite_eq_left rfl]
      take (name_meets s) with z s z' same is
      rw [ite_eq_left u]
      exact passed_over names s (offers_not rfl)
    rw [ite_eq_right one]
    by_cases big : 5 < kind.val
    · have v := WasmParse.byte_val kind
      split <;> rename_i h <;> first
        | exact Meets.fail
        | (rw [← v,h] at big; exact absurd big (by decide))
    rw [five (by omega)]
    refine Meets.as ?_ (Straight.pass rfl _)
    rw [ite_eq_right (by simp)]
    by_cases three : kind = 3#u8
    · subst three
      rw [show raw 3#u8 = 3 by decide]
      refine Meets.check (f := fun _ => _) fun _ => ?_
      take (u32_meets s) with i s i' same is
      rw [ite_eq_right (by simp)]
      unfold WasmLink.Numbered.custom
      split
      · exact passed_over names s (by simp [offers])
      · exact Meets.fail
    have kinds : kind = 0#u8 ∨ kind = 2#u8 ∨ kind = 4#u8 ∨ kind = 5#u8 := by scalar_tac
    rcases kinds with rfl | rfl | rfl | rfl <;> (
      first | rw [show raw 0#u8 = 0 by decide] | rw [show raw 2#u8 = 2 by decide] | rw [show raw 4#u8 = 4 by decide] | rw [show raw 5#u8 = 5 by decide]
      refine (?_ : Meets (there s) (WasmLink.indexed n _ _ f) _ _ _)
      unfold WasmLink.indexed
      take (u32_meets s) with i s i' same is
      simp only [u,ite_true,Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false]
      by_cases s6 : f.testBit 6 = true
      · simp only [s6,ite_true,map_step]
        rw [ite_eq_left (show ¬ (_ = 3#u8) by decide),ite_eq_left (show ¬ (flags &&& 64#u32 = 0#u32) from fun e => by rw [sixth.mp e] at s6; cases s6)]
        take (name_meets s) with z s z' same is
        split
        · exact Meets.fail
        split
        · exact Meets.fail
        · exact passed_over names s (offers_not rfl)
      · simp only [s6,Bool.false_eq_true,ite_false]
        rw [ite_eq_left (show ¬ (_ = 3#u8) by decide),ite_eq_right (show ¬ ¬ (flags &&& 64#u32 = 0#u32) from not_not.mpr (sixth.mpr (by simpa using s6)))]
        refine (?_ : Meets (there s) (_ >>= _) _ _ _)
        split
        · exact Meets.fail
        split
        · exact Meets.fail
        · exact passed_over names s (offers_not rfl))
  · have u : f.testBit 4 = false := by simpa using u
    simp only [four.mpr u,ite_true]
    refine Meets.as ?_ (Straight.pass rfl _)
    by_cases one : kind = 1#u8
    · subst one
      rw [show raw 1#u8 = 1 by decide,ite_eq_left rfl]
      take (name_meets s) with z s z' same is
      rw [ite_eq_right (by rw [u]; decide)]
      take (u32_meets s) with a s a' same _i
      take (u64_meets s) with b s b' same _i
      take (u64_meets s) with c s c' same _i
      refine kept names room s is ?_
      unfold offers
      split <;> (cases f &&& 3 != 2 <;> rfl)
    rw [ite_eq_right one]
    by_cases big : 5 < kind.val
    · have v := WasmParse.byte_val kind
      split <;> rename_i h <;> first
        | exact Meets.fail
        | (rw [← v,h] at big; exact absurd big (by decide))
    rw [five (by omega)]
    refine Meets.as ?_ (Straight.pass rfl _)
    rw [ite_eq_right (by simp)]
    by_cases three : kind = 3#u8
    · subst three
      rw [show raw 3#u8 = 3 by decide]
      refine Meets.check (f := fun _ => _) fun _ => ?_
      take (u32_meets s) with i s i' same is
      rw [ite_eq_right (by simp)]
      unfold WasmLink.Numbered.custom
      split
      · exact passed_over names s (by simp [offers])
      · exact Meets.fail
    have kinds : kind = 0#u8 ∨ kind = 2#u8 ∨ kind = 4#u8 ∨ kind = 5#u8 := by scalar_tac
    rcases kinds with rfl | rfl | rfl | rfl <;> (
      first | rw [show raw 0#u8 = 0 by decide] | rw [show raw 2#u8 = 2 by decide] | rw [show raw 4#u8 = 4 by decide] | rw [show raw 5#u8 = 5 by decide]
      refine (?_ : Meets (there s) (WasmLink.indexed n _ _ f) _ _ _)
      unfold WasmLink.indexed
      take (u32_meets s) with i s i' same is
      simp only [u,ite_true,Bool.not_false,Bool.true_or,map_step]
      rw [ite_eq_left (show ¬ (_ = 3#u8) by decide)]
      take (name_meets s) with z s z' same is
      exact kept names room s is (by unfold offers; cases f &&& 3 != 2 <;> rfl))

#print axioms symbol_meets
end WasmScan
