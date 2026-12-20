import RelrAuthSites
import RelrAuth

/-! The planner pushes both occurrences of the same data site.
The encoder sees both but emits just one literal for them. -/
open Aeneas Aeneas.Std Result bald_elf_relr
namespace Relr.Extracted.AuthSites
open auth alloc.vec History

abbrev visit := auth.evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleMut2AddressesResultTupleError.call_once

private theorem one (v : Addresses) (s : Site) (a : Option Std.U64)
    (ha : s.address = ok a) (space : v.val.length < Std.Usize.max) :
    Addresses.push v s ⦃ r next => r = .Ok () ∧ next.val = v.val ++ a.toList ⦄ := by
  simp only [Addresses.push, ha, bind_ok]
  cases a with
  | none => simp
  | some a =>
    apply WP.spec_bind (Vec.push_spec _ _ space)
    intro r eq
    simp [eq]

theorem gather (x y : Site) (d g : Option Std.U64) (dataSite : x.address = ok d)
    (gotSite : y.address = ok g) :
    visit (x,y) (Vec.new Std.U64) ⦃ r sites =>
      r = .Ok () ∧ sites.val = d.toList ++ d.toList ++ g.toList ⦄ := by
  have small : d.toList.length ≤ 1 := by cases d <;> simp
  simp only [visit, auth.evaluate.closure.Insts.CoreOpsFunctionFnOnceTupleMut2AddressesResultTupleError.call_once]
  apply WP.spec_bind (one _ _ d dataSite (by simp; scalar_tac))
  rintro ⟨_, a⟩ ⟨rfl, ha⟩
  simp [uncurry, core.result.Result.Insts.CoreOpsTry.branch]
  apply WP.spec_bind (one a _ d dataSite (by simp [ha]; scalar_tac))
  rintro ⟨_, b⟩ ⟨rfl, hb⟩
  simp [uncurry]
  simp at ha
  rw [ha] at hb
  apply WP.spec_mono (one b _ g gotSite (by rw [hb, List.length_append]; scalar_tac))
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  simp [hv, hb]

def planned (fallback : Bool) (v : Std.I64) (w addr : Std.U64) (u : Std.I64) :=
  evaluate fallback (.Data (data v w)) (.Got (got addr u) true)

def selected (d g : Bool) (addr : Std.U64) : List Nat :=
  (if d then [4096,4096] else []) ++ if g then [addr.val] else []

def matchesPlan (d g : Bool) (addr : Std.U64) (p : auth.Plan) : Prop :=
  p.packed.val = (selected d g addr).length ∧
    p.words.val.map UScalar.val = Relr.encode 8 (canonical (selected d g addr))

theorem evaluated (fallback : Bool) (v : Std.I64) (w addr : Std.U64)
    (u : Std.I64) (even : addr.val % 2 = 0) :
    planned fallback v w addr u ⦃ result =>
      ∃ p, result = .Ok p ∧ matchesPlan (!fallback && fits v) (!fallback && fits u) addr p ⦄ := by
  cases fallback
  case true =>
    simp [planned, evaluate, collect, matchesPlan, selected, canonical, Relr.encode, Relr.pack]
  let ds := Site.Data (data v w)
  let gs := Site.Got (got addr u) true
  let d := if fits v then some 4096#u64 else none
  let g := if fits u then some addr else none
  have hd : ds.address = ok d := by
    simp only [ds, Site.address, dataPacks, bind_ok, core.bool.Bool.then_some, d]
    rfl
  have hg : gs.address = ok g := by
    simp [gs, Site.address, gotPacks _ _ true even, core.bool.Bool.then_some, g]
    rfl
  simp only [planned, evaluate, collect, Bool.false_eq_true, ↓reduceIte]
  apply WP.spec_bind (gather ds gs d g hd hg)
  rintro ⟨_, a⟩ ⟨rfl, ha⟩
  have list : a.val.map UScalar.val = selected (fits v) (fits u) addr := by
    rw [ha]
    cases dv : fits v <;> cases gu : fits u <;> simp [d, g, dv, gu, selected]
  have short : a.val.length ≤ 3 := by
    have := congrArg List.length list
    rw [List.length_map] at this
    rw [this]
    cases fits v <;> cases fits u <;> simp [selected]
  have all : ∀ x ∈ a.val, x.val % 2 = 0 := by
    intro x mem
    have mem' := List.mem_map_of_mem (f := UScalar.val) mem
    rw [list] at mem'
    cases dv : fits v <;> cases gu : fits u <;>
      simp [selected, dv, gu] at mem' <;> omega
  simp only [uncurry, core.result.Result.Insts.CoreOpsTry.branch, lift, Vec.deref_mut, bind_ok]
  apply WP.spec_bind (Auth.encodeSites a.slice all)
  rintro ⟨out, sorted⟩ ⟨_, _, words⟩
  have count := congrArg List.length list
  rw [List.length_map] at count
  change out.val.map UScalar.val = Relr.encode 8 (canonical (a.val.map UScalar.val)) at words
  simp [uncurry, matchesPlan, words, list, count]

#print axioms gather
#print axioms evaluated
end Relr.Extracted.AuthSites
