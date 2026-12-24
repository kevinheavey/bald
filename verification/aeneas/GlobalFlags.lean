import Reloc
import AllPaths
import Straight
/-! What the flags of a global say: whether the loader finds it, whether it moves with the image, and whether it is an IFUNC of this image. -/
open Aeneas Aeneas.Std Result bald_reloc AllPaths
set_option linter.unusedSimpArgs false
namespace GlobalFlags
open bald_input_types (GlobalId)
variable {σ : Type} [Foreign σ]

/-- The list has the global. The lists of the resolution are sorted. -/
theorem listed (v : Slice GlobalId) (g : GlobalId) (sorted : v.val.Pairwise fun a b => a.val < b.val) :
    ∃ r, core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd v g = ok r ∧ core.result.Result.is_ok r = ok (decide (g ∈ v.val)) ∧
      core.result.Result.is_err r = ok (!decide (g ∈ v.val)) := by
  have at_ (i : Nat) (h : i < v.val.length) : (core.slice.Slice.binary_search.compare bald_input_types.GlobalId.Insts.CoreCmpOrd).call_mut g v.val[i] =
      ok (compare v.val[i].val g.val,g) := by
    simp [core.slice.Slice.binary_search.compare,bald_input_types.GlobalId.Insts.CoreCmpOrd.cmp,core.cmp.impls.OrdU32.cmp]
  let n := v.val.findIdx fun b => decide (¬ b.val < g.val)
  have mono {i j : Nat} (h : i < j) (y : j < v.val.length) : (v.val[i]'(by omega)).val < v.val[j].val := List.pairwise_iff_getElem.1 sorted i j (by omega) y h
  have below (j : Nat) (h : j < v.val.length) : v.val[j].val < g.val ↔ j < n := by
    constructor
    · intro x
      by_contra c
      have small : n < v.val.length := by omega
      have := List.findIdx_getElem (w := small)
      simp only [decide_eq_true_eq] at this
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with more | more
      · exact this (lt_trans (mono more h) x)
      · exact this (by simpa only [n,more] using x)
    · intro x
      have := List.not_of_lt_findIdx x
      simpa using this
  have within : n ≤ v.val.length := List.findIdx_le_length
  unfold core.slice.Slice.binary_search
  by_cases hit : ∃ h : n < v.val.length, v.val[n] = g
  · obtain ⟨h,same⟩ := hit
    have order : core.slice.Slice.binary_search_by.ordered (core.slice.Slice.binary_search.compare bald_input_types.GlobalId.Insts.CoreCmpOrd) v g n (n+1) := by
      intro j x
      rw [at_ j x]
      congr 2
      rcases lt_trichotomy j n with c | rfl | c
      · rw [ite_eq_left c]; exact Nat.compare_eq_lt.2 ((below j x).2 c)
      · rw [ite_eq_right (lt_irrefl _),ite_eq_left (Nat.lt_succ_self _)]; exact Nat.compare_eq_eq.2 (congrArg UScalar.val same)
      · rw [ite_eq_right (by omega),ite_eq_right (by omega)]
        exact Nat.compare_eq_gt.2 (by have := mono c x; rw [same] at this; exact this)
    refine ⟨_,core.slice.Slice.binary_search_by.eq _ v g n (n+1) (by omega) (by omega) order,?_⟩
    have mem : g ∈ v.val := same ▸ List.getElem_mem h
    simp [core.slice.Slice.binary_search_by.answer,core.result.Result.is_ok,core.result.Result.is_err,mem]
  · have order : core.slice.Slice.binary_search_by.ordered (core.slice.Slice.binary_search.compare bald_input_types.GlobalId.Insts.CoreCmpOrd) v g n n := by
      intro j x
      rw [at_ j x]
      congr 2
      by_cases c : j < n
      · rw [ite_eq_left c]; exact Nat.compare_eq_lt.2 ((below j x).2 c)
      · rw [ite_eq_right c,ite_eq_right c]
        have more : ¬ v.val[j].val < g.val := fun y => c ((below j x).1 y)
        have other : v.val[j].val ≠ g.val := by
          intro y
          rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with more | more
          · have := mono more x
            exact absurd ((below n (by omega)).1 (by omega)) (lt_irrefl _)
          · subst more; exact hit ⟨x,UScalar.eq_of_val_eq y⟩
        exact Nat.compare_eq_gt.2 (by omega)
    refine ⟨_,core.slice.Slice.binary_search_by.eq _ v g n n (by omega) within order,?_⟩
    have none_ : g ∉ v.val := by
      intro mem
      obtain ⟨j,x,y⟩ := List.mem_iff_getElem.1 mem
      have := below j x
      rw [y] at this
      have c : ¬ j < n := fun c => lt_irrefl _ (this.2 c)
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt c) with more | more
      · have := (below n (by omega)).1 (by have := mono more x; rw [y] at this; exact this)
        omega
      · subst more; exact hit ⟨x,y⟩
    simp [core.slice.Slice.binary_search_by.answer,core.result.Result.is_ok,core.result.Result.is_err,none_]

theorem interposable : bald_reloc_scan.GF_INTERPOSABLE = ok 1#u8 := by unfold bald_reloc_scan.GF_INTERPOSABLE; rfl
theorem relaxable : bald_reloc_scan.GF_RELAXABLE = ok 2#u8 := by unfold bald_reloc_scan.GF_RELAXABLE; rfl
theorem base : bald_reloc_scan.GF_BASE_REL = ok 4#u8 := by unfold bald_reloc_scan.GF_BASE_REL; rfl
theorem dynamic : bald_reloc_scan.GF_DYNAMIC = ok 8#u8 := by unfold bald_reloc_scan.GF_DYNAMIC; rfl
theorem ifunc : bald_reloc_scan.GF_IFUNC = ok 16#u8 := by unfold bald_reloc_scan.GF_IFUNC; rfl
theorem weak : bald_reloc_scan.GF_UNDEFINED_WEAK = ok 32#u8 := by unfold bald_reloc_scan.GF_UNDEFINED_WEAK; rfl

private theorem ten : bald_elf_types.STT_GNU_IFUNC = 10#u8 := by unfold bald_elf_types.STT_GNU_IFUNC; rfl

/-- A flag is set. -/
def has (f b : Std.U8) : Prop := f &&& b ≠ 0#u8

instance (f b : Std.U8) : Decidable (has f b) := inferInstanceAs (Decidable (f &&& b ≠ 0#u8))

/-- The definition of a symbol in a section, unless its section was dropped. -/
def Symbol (files : Slice bald_input_types.ObjectFile) (o : bald_input_types.InputSymbolId) (s : bald_elf_abi.Sym) : Prop :=
  ∃ file, files.val[o.file.val]? = some file ∧ file.symbols.val[o.sym.val]? = some s

section
variable (files : Slice bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (policy : WeakPolicy) (id : GlobalId) (g : bald_resolve_types.Global) (preempt : Bool)

/-- A constant from a script or an option, which stays the same wherever the image is loaded. -/
def Constant : Prop := id ∈ r.absolute_assigned.val ∧ id ∉ r.moving_absolute_assigned.val

/-- The address of the definition moves with the image. -/
def Moves : Prop := match g.def with
  | .Section o => (do let i ← GlobalId.index id; swept r i) = ok true ∨ ∃ s, Symbol files o s ∧ s.st_shndx ≠ bald_elf_abi.SHN_ABS
  | .Common .. => True
  | .LinkerDefined => ¬Constant r id
  | .Absolute .. => id ∈ r.moving_absolute_assigned.val
  | _ => False

/-- The definition is an IFUNC that this image resolves itself. -/
def Own : Prop := match g.def with
  | .Section o => (preempt = true → g.visibility = 3#u8) ∧ (do let i ← GlobalId.index id; swept r i) = ok false ∧ ∃ s, Symbol files o s ∧ bald_elf_abi.Sym.sym_type s = ok 10#u8
  | .LinkerDefined => ¬Constant r id ∧ preempt = false ∧ ∃ s, bald_resolve_types.Resolution.script_symbol r id = ok (some s) ∧ s.sym_type = 10#u8
  | _ => False

/-- No input defines the weak name, and the loader still looks for it. -/
def Open : Prop := match g.def with
  | .WeakUndef => policy.loader_weak ≠ 0#u8 ∧ ¬(g.lost_copy = .Strong ∧ bald_resolve_types.Global.strong_ref g = ok none) ∧
      ¬(policy.local_weak_tls = true ∧ preempt = false ∧ g.tls &&& 1#u8 ≠ 0#u8) ∧ g.visibility = 0#u8 ∧
      (policy.loader_strong_undefs = true ∨ bald_resolve_types.Global.strong_ref g = ok none)
  | _ => False

def Library : Prop := match g.def with | .Dynamic .. => True | _ => False

/-- What the flags of a global say. -/
structure Says (f : Std.U8) : Prop where
  library : has f 8#u8 ↔ Library g
  moves : has f 4#u8 ↔ Moves files r id g
  own : has f 16#u8 ↔ Own files r id g preempt
  loader : has f 1#u8 ↔ Library g ∨ preempt = true ∨ Open policy g preempt
end

theorem known (f b : Std.U8) (c : Bool) (h : decide (f.bv &&& b.bv ≠ 0) = c) : has f b ↔ c = true := by
  subst h
  rw [decide_eq_true_iff]
  refine not_congr ⟨fun e => ?_,fun e => UScalar.eq_of_val_eq ?_⟩
  · have := congrArg UScalar.bv e; exact this
  · show (f.bv &&& b.bv).toNat = _
    rw [e]; rfl

/-- The flag for the loader changes no other. -/
private theorem more (f : Std.U8) : (has (f ||| 1#u8) 8#u8 ↔ has f 8#u8) ∧ (has (f ||| 1#u8) 4#u8 ↔ has f 4#u8) ∧ (has (f ||| 1#u8) 16#u8 ↔ has f 16#u8) ∧ has (f ||| 1#u8) 1#u8 := by
  have all : ∀ b : BitVec 8, decide ((b ||| 1#8) &&& 8#8 ≠ 0) = decide (b &&& 8#8 ≠ 0) ∧ decide ((b ||| 1#8) &&& 4#8 ≠ 0) = decide (b &&& 4#8 ≠ 0) ∧
      decide ((b ||| 1#8) &&& 16#8 ≠ 0) = decide (b &&& 16#8 ≠ 0) ∧ decide ((b ||| 1#8) &&& 1#8 ≠ 0) = true := by decide
  obtain ⟨a,b,c,d⟩ := all f.bv
  exact ⟨(known _ _ _ a).trans (known _ _ _ rfl).symm,(known _ _ _ b).trans (known _ _ _ rfl).symm,(known _ _ _ c).trans (known _ _ _ rfl).symm,(known _ _ _ d).2 rfl⟩

/-- The same, before the flag for the loader. -/
private structure Part (files : Slice bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (policy : WeakPolicy) (id : GlobalId) (g : bald_resolve_types.Global) (preempt : Bool)
    (f : Std.U8) : Prop where
  library : has f 8#u8 ↔ Library g
  moves : has f 4#u8 ↔ Moves files r id g
  own : has f 16#u8 ↔ Own files r id g preempt
  left : has f 1#u8 ↔ Open policy g preempt

/-- Of a number that is known, each flag is known. -/
macro "flags" : tactic => `(tactic| (refine ⟨known _ _ _ rfl |>.trans ?_,known _ _ _ rfl |>.trans ?_,known _ _ _ rfl |>.trans ?_,known _ _ _ rfl |>.trans ?_⟩))

theorem got {T : Type} {s : Slice T} {i : Std.Usize} {x : T} (h : Slice.index_usize s i = ok x) : s.val[i.val]? = some x := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq] at h
  split at h
  · simp at h
  · rw [ok.injEq] at h; subst h; assumption

theorem Symbol.unique {files o s t} (a : Symbol files o s) (b : Symbol files o t) : s = t := by
  obtain ⟨f,x,y⟩ := a
  obtain ⟨f',x',y'⟩ := b
  obtain rfl : f = f' := Option.some.inj (x.symm.trans x')
  exact Option.some.inj (y.symm.trans y')

section
variable (files : Slice bald_input_types.ObjectFile) (r : bald_resolve_types.Resolution) (policy : WeakPolicy) (id : GlobalId) (g : bald_resolve_types.Global) (preempt : Bool)

private theorem of_section (o : bald_input_types.InputSymbolId) (d : g.def = .Section o) :
    Every (section_flags files r id o (decide (preempt = true → g.visibility = 3#u8))) (Part files r policy id g preempt) := by
  unfold section_flags
  simp only [relaxable,base,ifunc]
  refine Every.step fun a ha => Every.step fun i hi => Every.step fun s hs => Every.either (fun x => ?_) fun x => ?_
  · subst x
    have sw : (do let i ← GlobalId.index id; swept r i) = ok true := by rw [hi,bind_ok]; exact hs
    refine Every.known rfl (Every.value ?_)
    split at ha <;> (rw [ok.injEq] at ha; subst ha) <;> flags <;> simp [Library,Moves,Own,Open,d,sw]
  · have sw : (do let i ← GlobalId.index id; swept r i) = ok false := by rw [hi,bind_ok,hs]; simpa using x
    refine Every.step fun i1 h1 => Every.step fun i2 h2 => Every.step fun file hf => Every.step fun sym hsym => Every.step fun b hb => ?_
    have here : Symbol files o sym := by
      simp only [bald_input_types.FileId.index,bald_input_types.SymbolId.index,ok.injEq] at h1 h2
      subst h1 h2
      exact ⟨file,by simpa using got hf,by simpa using got hsym⟩
    have only_ (P : bald_elf_abi.Sym → Prop) : (∃ s, Symbol files o s ∧ P s) ↔ P sym := ⟨fun ⟨s,x,y⟩ => here.unique x ▸ y,fun x => ⟨sym,here,x⟩⟩
    have abs : b = decide (sym.st_shndx = bald_elf_abi.SHN_ABS) := by simpa [bald_elf_abi.Sym.is_abs] using hb.symm
    refine Every.step fun mv hm => Every.step fun fn hfn => Every.known rfl (Every.value ?_)
    obtain ⟨ty,kind⟩ : ∃ ty, bald_elf_abi.Sym.sym_type sym = ok ty := ⟨_,rfl⟩
    have vals : fn = 0#u8 ∧ ¬((preempt = true → g.visibility = 3#u8) ∧ ty = 10#u8) ∨ fn = 16#u8 ∧ (preempt = true → g.visibility = 3#u8) ∧ ty = 10#u8 := by
      rw [← ten]
      split at hfn
      · rename_i own
        rw [kind,bind_ok] at hfn
        have own := of_decide_eq_true own
        split at hfn <;> (rw [ok.injEq] at hfn; subst hfn)
        · rename_i y; exact .inr ⟨rfl,own,y⟩
        · rename_i y; exact .inl ⟨rfl,fun z => y z.2⟩
      · rename_i own
        rw [ok.injEq] at hfn; subst hfn
        exact .inl ⟨rfl,fun z => own (decide_eq_true z.1)⟩
    rcases vals with ⟨rfl,own⟩ | ⟨rfl,own⟩ <;>
    split at ha <;> split at hm <;> (rw [ok.injEq] at ha hm; subst ha hm) <;> flags <;> simp_all [Library,Moves,Own,Open]

theorem member (v : alloc.vec.Vec GlobalId) (sorted : v.val.Pairwise fun a b => a.val < b.val) {r} (run : core.slice.Slice.binary_search bald_input_types.GlobalId.Insts.CoreCmpOrd (alloc.vec.Vec.deref v) id = ok r) :
    core.result.Result.is_ok r = ok (decide (id ∈ v.val)) ∧ core.result.Result.is_err r = ok (!decide (id ∈ v.val)) := by
  have same : (alloc.vec.Vec.deref v).val = v.val := by rw [alloc.vec.Vec.deref,Slice.from_val]
  obtain ⟨s,x,y⟩ := listed (alloc.vec.Vec.deref v) id (by rw [same]; exact sorted)
  rw [run,ok.injEq] at x
  subst x
  rwa [same] at y

private theorem of_constant (moving : r.moving_absolute_assigned.val.Pairwise fun a b => a.val < b.val) {a b c d} (e : g.def = .Absolute a b c d) (now : Bool) :
    Every (constant_flags r id now) (Part files r policy id g preempt) := by
  unfold constant_flags
  simp only [relaxable,base]
  refine Every.step fun s hs => Every.known (member id _ moving hs).1 (Every.either (fun x => Every.value ?_) fun x => Every.either (fun _ => Every.value ?_) fun _ => Every.value ?_) <;>
    flags <;> simp_all [Library,Moves,Own,Open]

theorem assigned_ (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val) :
    (do let i ← GlobalId.index id; absolute_assigned r i) = ok (decide (id ∈ r.absolute_assigned.val)) := by
  have back : GlobalId.from_usize_unchecked (UScalar.cast .Usize id) = ok id := by
    have small : id.val < 2^32 := by scalar_tac
    have value : (UScalar.cast .Usize id : Std.Usize).val = id.val := by simp
    have : (UScalar.cast .Usize id : Std.Usize) ≤ (UScalar.cast .Usize core.num.U32.MAX : Std.Usize) := by
      rw [UScalar.le_equiv,value]; simp [U32.rMax]; omega
    simp only [GlobalId.from_usize_unchecked,lift,bind_ok,massert,this,ite_true]
    rw [ok.injEq]
    apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq,value]
    exact Nat.mod_eq_of_lt small
  obtain ⟨s,x,y⟩ := listed (alloc.vec.Vec.deref r.absolute_assigned) id (by rw [alloc.vec.Vec.deref,Slice.from_val]; exact assigned)
  simp only [GlobalId.index,bind_ok,absolute_assigned,back,x]
  exact (member id _ assigned x).1

private theorem of_linker (moving : r.moving_absolute_assigned.val.Pairwise fun a b => a.val < b.val) (assigned : r.absolute_assigned.val.Pairwise fun a b => a.val < b.val)
    (e : g.def = .LinkerDefined) (now : Bool) : Every (linker_defined_flags r id now preempt) (Part files r policy id g preempt) := by
  have fixed := assigned_ r id assigned
  have rest : ¬Constant r id → Every (if preempt then ok 4#u8 else do
      let o ← bald_resolve_types.Resolution.script_symbol r id
      match o with
      | none => ok (4#u8 ||| 2#u8)
      | some symbol => if symbol.sym_type = bald_elf_types.STT_GNU_IFUNC then (do let i3 ← lift (4#u8 ||| 2#u8); ok (i3 ||| 16#u8)) else ok (4#u8 ||| 2#u8)) (Part files r policy id g preempt) := by
    intro free
    rw [ten]
    refine Every.either (fun x => Every.value ?_) fun x => Every.step fun o ho => ?_
    · flags <;> simp_all [Library,Moves,Own,Open]
    · cases o with
      | none => refine Every.value ?_; flags <;> simp_all [Library,Moves,Own,Open]
      | some y =>
        refine Every.either (fun z => Every.known rfl (Every.value ?_)) fun z => Every.value ?_ <;> flags <;> simp_all [Library,Moves,Own,Open]
  unfold linker_defined_flags
  simp only [relaxable,base,ifunc,bind_ok]
  refine Every.step fun i hi => Every.step fun q hq => ?_
  have in_ : q = decide (id ∈ r.absolute_assigned.val) := by
    rw [hi,bind_ok,hq,ok.injEq] at fixed; exact fixed
  refine Every.either (fun x => ?_) fun x => rest fun y => x (by rw [in_]; exact decide_eq_true y.1)
  refine Every.step fun s hs => Every.known (member id _ moving hs).2 (Every.either (fun y => ?_) fun y => rest fun z => y (by simp [z.2]))
  have stays : Constant r id := ⟨of_decide_eq_true (in_ ▸ x),by simpa using y⟩
  refine Every.either (fun _ => Every.either (fun _ => Every.value ?_) fun _ => Every.value ?_) fun _ => Every.value ?_ <;> flags <;> simp_all [Library,Moves,Own,Open]

private theorem of_weak (weak_ : policy.loader_weak = 0#u8 ∨ policy.loader_weak = 1#u8 ∨ policy.loader_weak = 129#u8) (e : g.def = .WeakUndef) :
    Every (undefined_weak_flags g policy preempt) (Part files r policy id g preempt) := by
  have open_ : Every (undefined_weak_flags g policy preempt) fun f => Open policy g preempt ∧ f = policy.loader_weak ∨ ¬Open policy g preempt ∧ f = 32#u8 := by
    unfold undefined_weak_flags Open
    simp only [weak,e]
    refine Every.step fun a ha => Every.step fun lost hl => Every.step fun tls ht => ?_
    have strong : a = true ↔ g.lost_copy = .Strong := by
      cases q : g.lost_copy <;> rw [q,bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,ok.injEq] at ha <;> rw [← ha] <;> simp [bald_resolve_types.LostCopy.Insts.CoreCmpPartialEqLostCopy.eq,Discriminant.read_discriminant,bald_resolve_types.LostCopy.read_discriminant]
    have L : lost = true ↔ g.lost_copy = .Strong ∧ bald_resolve_types.Global.strong_ref g = ok none := by
      split at hl
      · rename_i s
        cases q : bald_resolve_types.Global.strong_ref g with
        | ret o => rw [q] at hl; cases o <;> simp_all [core.option.Option.is_none]
        | _ => simp [q] at hl
      · rename_i s
        rw [ok.injEq] at hl
        subst hl
        simpa using fun x => absurd (strong.2 x) s
    have T : tls = true ↔ policy.local_weak_tls = true ∧ preempt = false ∧ g.tls &&& 1#u8 ≠ 0#u8 := by
      rw [show bald_resolve_types.TLS_REFERENCE = 1#u8 by unfold bald_resolve_types.TLS_REFERENCE; rfl] at ht
      split at ht
      · split at ht
        · simp_all
        · have : (g.tls &&& 1#u8 != 0#u8) = tls := by simpa [lift] using ht
          rename_i x y
          rw [← this,bne_iff_ne]
          exact ⟨fun z => ⟨x,by simpa using y,z⟩,fun z => z.2.2⟩
      · simp_all
    rw [← L,← T]
    have vis : bald_resolve_types.Global.impl.visibility g = ok g.visibility := rfl
    clear L T ha hl ht strong
    simp only [vis,bind_ok]
    every_path
    all_goals simp_all
  refine open_.imp fun f h => ?_
  rcases h with ⟨x,rfl⟩ | ⟨x,rfl⟩
  · have some_ : policy.loader_weak ≠ 0#u8 := by unfold Open at x; rw [e] at x; exact x.1
    rcases weak_ with w | w | w <;> rw [w] at some_ ⊢
    · exact absurd rfl some_
    all_goals flags <;> simp_all [Library,Moves,Own]
  · flags <;> simp_all [Library,Moves,Own]
end

/-- The flags of a global say what `Says` claims, for every definition. -/
theorem global_flags (policy : FlagPolicy) (id : GlobalId) (g : bald_resolve_types.Global) (preempt : Bool)
    (moving : policy.resolution.moving_absolute_assigned.val.Pairwise fun a b => a.val < b.val) (assigned : policy.resolution.absolute_assigned.val.Pairwise fun a b => a.val < b.val)
    (weak_ : policy.weak.loader_weak = 0#u8 ∨ policy.weak.loader_weak = 1#u8 ∨ policy.weak.loader_weak = 129#u8) :
    Every (global_flags_of policy (id,g) preempt) (Says policy.files policy.resolution policy.weak id g preempt) := by
  obtain ⟨files,r,policy,immediates⟩ := policy
  dsimp only at moving assigned weak_ ⊢
  have last (f : Std.U8) (h : Part files r policy id g preempt f) : Every (do
      let i ← lift (f &&& 8#u8)
      if i != 0#u8 then ok (f ||| 1#u8) else if preempt then ok (f ||| 1#u8) else ok f) (Says files r policy id g preempt) := by
    obtain ⟨a,b,c,d⟩ := more f
    have dyn : (f &&& 8#u8 != 0#u8) = true ↔ Library g := by rw [bne_iff_ne]; exact h.library
    refine Every.known rfl (Every.either (fun x => Every.value ?_) fun x => Every.either (fun y => Every.value ?_) fun y => Every.value ?_)
    · exact ⟨a.trans h.library,b.trans h.moves,c.trans h.own,by simp [d,dyn.1 x]⟩
    · exact ⟨a.trans h.library,b.trans h.moves,c.trans h.own,by simp [d,y]⟩
    · exact ⟨h.library,h.moves,h.own,h.left.trans (by simp [y,mt dyn.2 x])⟩
  unfold global_flags_of definition_flags
  simp only [interposable,relaxable,base,dynamic,bind_ok,uncurry]
  refine Every.step fun f run => ?_
  have part : Part files r policy id g preempt f := by
    cases d : g.def <;> (rw [d] at run; dsimp only at run)
    case Section o =>
      refine of_section files r policy id g preempt o d f ?_
      have vis : bald_resolve_types.Global.impl.visibility g = ok g.visibility := rfl
      rw [vis] at run
      cases preempt <;> simpa using run
    case LinkerDefined => exact of_linker files r policy id g preempt moving assigned d _ f run
    case Absolute =>
      cases h : immediates <;> (rw [h] at run; simp only [Bool.false_eq_true,ite_true,ite_false,bind_ok] at run) <;>
        exact of_constant files r policy id g preempt moving d _ f run
    case WeakUndef => exact of_weak files r policy id g preempt weak_ d f run
    all_goals first
      | (split at run <;> (rw [ok.injEq] at run; subst run; flags) <;> simp_all [Library,Moves,Own,Open])
      | (rw [ok.injEq] at run; subst run; flags <;> simp_all [Library,Moves,Own,Open])
  exact last f part

#print axioms global_flags
end GlobalFlags
