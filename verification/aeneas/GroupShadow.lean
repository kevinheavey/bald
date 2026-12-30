import ScanVisits
import AppendRows
import LinkResolveShadows

/-! What `Chosen::group_shadow` says of a reference of a member: whether the scan has read a file of the same group that defines the name
behind all archives that offer it, or behind the first of them. GNU ld then has the definition when it loads the member in a later pass. -/
open Aeneas Aeneas.Std Result bald_resolve_extract_pipeline
open bald_resolve_extract_pipeline.bald_resolve_extract_chosen (Chosen)
open LinkResolve (Place Due)
namespace GroupShadow
open AppendRows (bound ok_inj)
open ScanVisits (ScanOrder Visit Placed To rankOf startOf due)
variable {σ : Type} [Foreign σ] [Calls σ]

/-- What `note_group_shadow` writes down. -/
abbrev Shaded := std.collections.hash.map.HashMap Std.Usize (Array Std.Usize 2#usize)

/-- The number that `note_group_shadow` wrote down for a name: the first file, or the first object. -/
def definer (G : Shaded) (k : Nat) (object : Bool) : Option Std.Usize :=
  ((G.entries.find? fun e => decide (k = e.1.val)).map Prod.snd).bind fun p => p.val[if object then 1 else 0]?

/-- The order of the visits in the code. -/
theorem code_lt (a b : Visit) : core.cmp.PartialOrd.lt.trait_default bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit a b =
    ok (decide (a.rank.val < b.rank.val ∨ (a.rank.val = b.rank.val ∧ (a.pass.val < b.pass.val ∨ (a.pass.val = b.pass.val ∧ a.archive.val < b.archive.val))))) := by
  have e (x y : Std.U32) : core.cmp.impls.OrdU32.cmp x y = compare x.val y.val := rfl
  have h : ∃ o, bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp a b = ok o ∧
      (o = .lt ↔ a.rank.val < b.rank.val ∨ (a.rank.val = b.rank.val ∧ (a.pass.val < b.pass.val ∨ (a.pass.val = b.pass.val ∧ a.archive.val < b.archive.val)))) := by
    unfold bald_resolve_scan_order.Visit.Insts.CoreCmpOrd.cmp
    simp only [lift,bind_ok,e]
    cases r : compare a.rank.val b.rank.val with
    | lt => rw [Nat.compare_eq_lt] at r; exact ⟨_,rfl,by simp [r]⟩
    | gt => rw [Nat.compare_eq_gt] at r; exact ⟨_,rfl,by simp; omega⟩
    | eq =>
      rw [Nat.compare_eq_eq] at r
      simp only [r]
      cases p : compare a.pass.val b.pass.val with
      | lt => rw [Nat.compare_eq_lt] at p; exact ⟨_,rfl,by simp [p]⟩
      | gt => rw [Nat.compare_eq_gt] at p; exact ⟨_,rfl,by simp; omega⟩
      | eq =>
        rw [Nat.compare_eq_eq] at p
        simp only [p]
        exact ⟨_,rfl,by simp only [Nat.compare_eq_lt,Nat.lt_irrefl,false_or,true_and]⟩
  obtain ⟨o,run,is⟩ := h
  have part : bald_resolve_scan_order.Visit.Insts.CoreCmpPartialOrdVisit.partial_cmp a b = ok (some o) := (Straight.pass run _).trans rfl
  simp only [core.cmp.PartialOrd.lt.trait_default,core.cmp.PartialOrd.lt.default,core.cmp.PartialOrd.lt_body,part,bind_tc_ok,Option.some.injEq]
  exact congrArg ok (decide_eq_decide.mpr is)

/-- **The answer of `group_shadow`** for a reference of member `m` in the visit `c.visit`: yes exactly if the noted file `g` is of its group, comes
behind it, and is read by now. -/
theorem shadow_exact {c : Chosen (σ := σ)} {o : ScanOrder} {size : Nat → Nat} {pl : Nat → Place} (placed : Placed o size pl) (gnu : o.lld = false) (scan : ∃ vs, c.order = .Scan vs)
    {F : Type} {inst : core.ops.function.FnOnce F Unit Bool} {e : bald_resolve_lazy_table.EntryRef} {m : Std.Usize} {h : F} {b : Bool}
    (hm : m.val < o.rank.val.length) (to_ : To o c.visit m.val)
    (files : ∀ l g, definer c.group_shadows (ProviderPick.label e) l = some g → g.val ≠ Usize.max → g.val < o.rank.val.length ∧ g ≠ m ∧ (m.val < g.val ↔ (pl m.val).Lt (pl g.val)))
    (run : Chosen.group_shadow inst c o e m h = ok b) :
    (c.group_shadows.entries = [] ∧ b = false) ∨ ∃ l, inst.call_once h () = ok l ∧ (b = true ↔ ∃ g, definer c.group_shadows (ProviderPick.label e) l = some g ∧ g.val ≠ Usize.max ∧
      LinkResolve.Shadows.groupShadow (pl g.val) (pl m.val) ⟨(pl m.val).unit,c.visit.pass.val * size (pl m.val).unit + (pl m.val).shelf,0,0⟩) := by
  unfold Chosen.group_shadow std.collections.hash.map.HashMap.is_empty at run
  obtain ⟨e0,h0,run⟩ := bound run
  cases ok_inj h0
  cases none_ : c.group_shadows.entries with
  | nil =>
    simp only [none_,List.isEmpty_nil,ite_true] at run
    cases ok_inj run
    exact .inl ⟨rfl,rfl⟩
  | cons x xs =>
  simp only [none_,List.isEmpty_cons,Bool.false_eq_true,ite_false] at run
  obtain ⟨l,hl,run⟩ := bound run
  refine .inr ⟨l,hl,?_⟩
  unfold Chosen.group_shadowed at run
  obtain ⟨k,hk,run⟩ := bound run
  obtain ⟨k',hk',label_⟩ := ProviderPick.key_exact { e with marker := () }
  cases ok_inj (hk'.symm.trans hk)
  have label_ : k.val = ProviderPick.label e := label_
  obtain ⟨p,hp,run⟩ := bound run
  rw [std.collections.hash.map.HashMap.get.spec _ _ _ k id (fun _ _ => rfl) (fun _ => rfl)] at hp
  obtain ⟨d,hd,run⟩ := bound run
  have found : d = definer c.group_shadows (ProviderPick.label e) l := by
    have same : (c.group_shadows.entries.find? fun e => decide (k = id e.1)) = c.group_shadows.entries.find? fun x => decide (ProviderPick.label e = x.1.val) := by
      congr 1; funext x; rw [← label_]; simp [UScalar.eq_equiv]
    unfold definer
    rw [← same]
    cases ok_inj hp
    cases f : (c.group_shadows.entries.find? fun e => decide (k = id e.1)) with
    | none => rw [f] at hd; exact (ok_inj hd).symm
    | some y =>
      rw [f] at hd
      simp only [Option.map_some,Option.bind_some,core.option.Option.map] at hd ⊢
      obtain ⟨z,hz,hd⟩ := bound hd
      cases ok_inj hd
      unfold Chosen.group_shadowed.closure.Insts.CoreOpsFunctionFnOnceTupleShared3ArrayUsize2Shared4Usize.call_once at hz
      simp only [lift,bind_ok] at hz
      have at_ : (core.convert.num.FromUsizeBool.from l).val = if l then 1 else 0 := by cases l <;> rfl
      obtain ⟨z',hz',ez⟩ := Straight.result (Array.index_usize_spec y.2 (core.convert.num.FromUsizeBool.from l) (by rw [at_]; cases l <;> simp))
      cases ok_inj (hz.symm.trans hz')
      rw [ez,← List.getElem?_eq_getElem,at_]
  rw [← found]
  cases d with
  | none => cases ok_inj run; simp
  | some g =>
  dsimp only at run
  have only_ : (∃ g', some g = some g' ∧ g'.val ≠ Usize.max ∧ LinkResolve.Shadows.groupShadow (pl g'.val) (pl m.val) ⟨(pl m.val).unit,c.visit.pass.val * size (pl m.val).unit + (pl m.val).shelf,0,0⟩) ↔
      (g.val ≠ Usize.max ∧ LinkResolve.Shadows.groupShadow (pl g.val) (pl m.val) ⟨(pl m.val).unit,c.visit.pass.val * size (pl m.val).unit + (pl m.val).shelf,0,0⟩) :=
    ⟨fun ⟨_,h,r⟩ => by cases h; exact r,fun r => ⟨g,rfl,r⟩⟩
  rw [only_]
  clear only_
  have top : g = core.num.Usize.MAX ↔ g.val = Usize.max := by rw [UScalar.eq_equiv]; simp [core.num.Usize.MAX,Usize.max_def]
  split at run
  · rename_i e; cases ok_inj run; simp [top.mp e]
  rename_i real
  have real := mt top.mpr real
  obtain ⟨hg,other,index⟩ := files l g found.symm real
  have other : g.val ≠ m.val := fun e => other (UScalar.eq_of_val_eq e)
  split at run
  · rename_i lt
    cases ok_inj run
    have lt : g.val < m.val := lt
    refine ⟨fun h => (by cases h),fun ⟨_,before,_⟩ => absurd (index.mpr before) (by omega)⟩
  rename_i ge
  have ge : ¬g.val < m.val := ge
  have before := index.mp (by omega)
  obtain ⟨⟨cl,_⟩,hc,run⟩ := bound run
  obtain ⟨cl',hc',class_⟩ := ScanReach.key_value (ProviderPick.scan o) ⟨placed.same⟩ gnu g m hg hm
  rw [ProviderPick.key_same] at hc
  cases ok_inj (hc'.symm.trans hc)
  have unit := placed.unit g.val m.val hg hm
  have unit' := placed.unit m.val g.val hm hg
  have small := placed.small g.val hg
  have near : cl.val = 0 ↔ rankOf o g.val = rankOf o m.val := by
    rw [class_]
    unfold ScanReach.group ScanReach.Ahead
    split
    · rename_i r; rw [ite_eq_left ⟨r,.inl (by omega)⟩]; simp [r]
    · split <;> simp_all
  unfold LinkResolve.Shadows.groupShadow
  simp only [uncurry] at run
  split at run
  · rename_i far
    cases ok_inj run
    have far : cl.val ≠ 0 := fun h => by
      rw [bne_iff_ne] at far
      exact far (UScalar.eq_of_val_eq h)
    refine ⟨fun h => (by cases h),fun ⟨_,_,same,_⟩ => (far (near.mpr ?_)).elim⟩
    unfold Place.group at same
    split at same <;> split at same <;> omega
  rename_i close_
  have close_ : cl.val = 0 := by
    by_contra h
    exact close_ (bne_iff_ne.mpr fun e => h (by rw [e]; rfl))
  have rank := near.mp close_
  have shelf := placed.shelf g.val m.val hg hm rank
  have shelf' := placed.shelf m.val g.val hm hg rank.symm
  obtain ⟨vs,scan⟩ := scan
  have inOrder : Chosen.in_order c = ok true := by unfold Chosen.in_order; rw [scan]
  rw [inOrder,bind_ok] at run
  simp only [ite_true] at run
  obtain ⟨v,hv,run⟩ := bound run
  have read_ : v.rank.val = rankOf o g.val ∧ v.pass.val = 0 ∧ v.archive.val = startOf o g.val := by
    unfold bald_resolve_scan_order.ScanOrder.read at hv
    obtain ⟨r,h1,e1⟩ := ScanReach.read o.rank g hg
    obtain ⟨s,h2,e2⟩ := ScanReach.read o.start g (by rw [placed.same]; exact hg)
    rw [h1,bind_ok,h2,bind_ok] at hv
    cases ok_inj hv
    exact ⟨e1,rfl,e2⟩
  rw [code_lt] at run
  cases ok_inj run
  rw [decide_eq_true_iff,read_.1,read_.2.1,read_.2.2,to_.1,to_.2]
  unfold Place.Lt at before
  unfold Place.Lt Place.group Due.Lt Place.time
  dsimp only
  have same : (pl g.val).unit = (pl m.val).unit := by omega
  rw [same] at small ⊢
  rw [ite_eq_left rfl]
  by_cases first : c.visit.pass.val = 0
  · rw [first,Nat.zero_mul]
    split <;> omega
  · have : size (pl m.val).unit ≤ c.visit.pass.val * size (pl m.val).unit := Nat.le_mul_of_pos_left _ (by omega)
    split <;> omega
#print axioms shadow_exact
end GroupShadow
