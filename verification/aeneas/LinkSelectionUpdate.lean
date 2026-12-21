import LinkReferenceRefines
import LinkSelectionCommon

/-! Replay the native selector on raw definitions. A COMMON can
displace a weak winner and later lose to a strong one. Only its first
installation updates the unresolved type and clears the section cache. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkResolve LinkObjects LinkReference.Extracted
open bald_resolve_binding bald_resolve_binding.bald_resolve_types
open bald_resolve_binding.bald_input_types

namespace LinkReference.Interleaved
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The first bit records whether a clear was requested. The remaining
state is the collision bit and the actual Global returned by Rust. -/
abbrev Cursor := Bool × Extracted.State

def update (p : Inputs) (cur : Cursor) (d : Defn) : Result Cursor := do
  if d.common.isSome then
    let (clear,g) ← bald_resolve_binding.select_common (BuiltinFnOnce ..) cur.2.2
      (scalar d.size) (scalar d.value) (scalar d.kind) (fun _ => ok ())
    ok (cur.1 || clear,cur.2.1,g)
  else
    let next ← Extracted.step p cur.2 d
    ok (cur.1,next)

/-- Admitted tentative definitions have ELF type STT_OBJECT. The
upper nibble survives even if a strong definition later wins. -/
def tagged (p : Inputs) (cleared : Bool) : Inputs :=
  { p with initial := if cleared then
      {p.initial with undef_type := (p.initial.undef_type &&& 240#u8) ||| 1#u8}
    else p.initial }

def storage (g : Global) (x y : Nat) :=
  { g with «def» := .Common (scalar x) (scalar y), rank := 2#u8, unique := 0#u8 }

def represent (p : Inputs) (s : Selector.Summary) (cleared : Bool) : Cursor :=
  (cleared,if s.pending then
    (s.ordinary.collision,storage (tagged p cleared).initial s.size s.alignment)
  else image (tagged p cleared) s.ordinary)

theorem merge_at {d : Defn} {x y : Nat} (bx : x < 2^64) (by' : y < 2^64)
    (size : d.size < 2^64) (dvd : d.value ∣ maxAlignment) :
    merge_common (scalar x,scalar y) (scalar d.size) (scalar d.value) =
      ok (scalar (max x d.size),scalar (max y d.value)) := by
  obtain ⟨⟨a,b⟩,eq,sa,sb⟩ := Selection.merge_bounded size dvd (scalar x,scalar y)
  have value := (Nat.le_of_dvd (by decide : 0 < maxAlignment) dvd).trans_lt
    (show maxAlignment < 2^64 by decide)
  simp only [Native.scalar_ok bx,Native.scalar_ok by'] at sa sb
  unfold Selection.merge at eq
  rw [eq]
  exact congrArg ok (Prod.ext (UScalar.eq_of_val_eq (sa.trans
    (Native.scalar_ok (max_lt bx size)).symm)) (UScalar.eq_of_val_eq (sb.trans
    (Native.scalar_ok (max_lt by' value)).symm)))

private theorem step_pending (p : Inputs) (g : Global) (x y : Nat) (c : Bool) (d : Defn) :
    Extracted.step p (c,storage g x y) d =
      ok (c,if d.weak then storage g x y else
        { g with «def» := .Section (p.symbol d), rank := 3#u8, unique := 0#u8 }) := by
  cases h : d.weak <;>
    simp [Extracted.step,h,bald_resolve_binding.select,storage,RANK_UNDEF,RANK_WEAK,
      RANK_COMMON,RANK_STRONG,bald_elf_types.STB_WEAK,bald_elf_types.STB_GNU_UNIQUE,
      UniqueState.NONE,UniqueState.SELECTED,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq,
      UniqueState.is_lost,Displaced.previous,BuiltinFnOnce]
  simp [UScalar.ofNatCore]

private theorem remains (s : Selector.Summary) (d : Defn) (ordinary : d.common = none)
    (h : s.pending = false) : (s.add d).pending = false := by
  obtain ⟨⟨old,c⟩,seen,x,y⟩ := s
  cases old with
  | none =>
    simp [Selector.Summary.pending] at h
    simp [Selector.Summary.add,ordinary,Selector.Summary.pending,h]
  | some z =>
    cases w : z.weak <;> cases v : d.weak <;>
      simp [Selector.Summary.add,Selector.Summary.pending,ordinary,LinkResolve.bind,w,v] at h ⊢
    assumption

theorem ordinary_update (p : Inputs) (s : Selector.Summary) (cleared : Bool)
    (d : Defn) (ordinary : d.common = none) :
    update p (represent p s cleared) d = ok (represent p (s.add d) cleared) := by
  cases h : s.pending with
  | false =>
    have actual := step_refines (tagged p cleared) s.ordinary d
    have same : Extracted.step p = Extracted.step (tagged p cleared) := rfl
    simp only [update,represent,h,remains s d ordinary h,ordinary,Option.isSome_none,
      Bool.false_eq_true,↓reduceIte]
    rw [same,actual,bind_ok]
    simp [Selector.Summary.add,ordinary]
  | true =>
    simp only [update,represent,h,ordinary,Option.isSome_none,Bool.false_eq_true,
      ↓reduceIte,step_pending,bind_ok]
    obtain ⟨⟨old,c⟩,seen,x,y⟩ := s
    cases old with
    | none =>
      simp [Selector.Summary.pending] at h
      cases w : d.weak <;> simp [Selector.Summary.add,Selector.Summary.pending,
        ordinary,LinkResolve.bind,w,h,image,tagged]
    | some z =>
      simp [Selector.Summary.pending] at h
      cases w : d.weak <;> simp [Selector.Summary.add,Selector.Summary.pending,
        ordinary,LinkResolve.bind,w,h.1,h.2,image,tagged]

private theorem merged (g : Global) (x y : Nat) (d : Defn)
    (bx : x < 2^64) (by' : y < 2^64) (sz : d.size < 2^64) (dvd : d.value ∣ maxAlignment) :
    select_common (BuiltinFnOnce ..) (storage g x y) (scalar d.size) (scalar d.value)
      (scalar d.kind) (fun _ => ok ()) =
      ok (false,storage g (max x d.size) (max y d.value)) := by
  simp [select_common,storage,merge_at bx by' sz dvd]
  simp [UScalar.ofNatCore]

private theorem fresh {d : Defn} (sz : d.size < 2^64) (dvd : d.value ∣ maxAlignment) :
    merge_common (0#u64,0#u64) (scalar d.size) (scalar d.value) =
      ok (scalar d.size,scalar d.value) := by
  simpa [show (scalar 0 : Std.U64) = 0#u64 by rfl] using
    merge_at (x := 0) (y := 0) (by decide) (by decide) sz dvd

private theorem initial (p : Inputs) (d : Defn) (sz : d.size < 2^64)
    (dvd : d.value ∣ maxAlignment) (kind : d.kind = 1) :
    select_common (BuiltinFnOnce ..) (start p.initial) (scalar d.size) (scalar d.value)
      (scalar d.kind) (fun _ => ok ()) =
      ok (true,storage (tagged p true).initial d.size d.value) := by
  obtain ⟨ref,init⟩ := strongRef (start p.initial)
  unfold start at init
  cases ref with
  | none =>
    simp [select_common,start,Displaced.previous,init,fresh sz dvd,kind,
      Global.set_unresolved_type,tagged,storage,RANK_COMMON]
    simp [UScalar.ofNatCore,scalar,lift]
    rfl
  | some ref =>
    cases ref <;> simp [select_common,start,Displaced.previous,init,fresh sz dvd,kind,
      Global.set_unresolved_type,tagged,storage,RANK_COMMON,BuiltinFnOnce]
    all_goals
      simp [UScalar.ofNatCore,scalar,lift]
      rfl

private theorem displaced (p : Inputs) (d z : Defn) (sz : d.size < 2^64)
    (dvd : d.value ∣ maxAlignment) (kind : d.kind = 1) :
    select_common (BuiltinFnOnce ..)
      { p.initial with «def» := .Section (p.symbol z), rank := 1#u8, unique := 0#u8 }
      (scalar d.size) (scalar d.value) (scalar d.kind) (fun _ => ok ()) =
      ok (true,storage (tagged p true).initial d.size d.value) := by
  simp [select_common,Displaced.previous,fresh sz dvd,kind,Definition.section,
      Global.set_unresolved_type,tagged,storage,RANK_COMMON,BuiltinFnOnce,
      UniqueState.SELECTED,UniqueState.Insts.CoreCmpPartialEqUniqueState.eq]
  simp [UScalar.ofNatCore,scalar,lift,
    Displaced.previous.closure.Insts.CoreOpsFunctionFnOnceTupleInputSymbolIdDisplaced.call_once]
  rfl

private theorem protectedStrong (p : Inputs) (d z : Defn) :
    let g := { p.initial with «def» := .Section (p.symbol z), rank := 3#u8, unique := 0#u8 }
    select_common (BuiltinFnOnce ..) g (scalar d.size) (scalar d.value)
      (scalar d.kind) (fun _ => ok ()) = ok (false,g) := by
  simp [select_common,UScalar.ofNatCore]

theorem common_update (p : Inputs) (s : Selector.Summary) (cleared : Bool) (d : Defn)
    (yes : d.common ≠ none) (fit : Selector.Fits d)
    (bounds : s.size < 2^64 ∧ s.alignment < 2^64)
    (unused : s.free → cleared = false ∧ s.size = 0 ∧ s.alignment = 0) :
    update p (represent p s cleared) d =
      ok (represent p (s.add d) (if s.free then true else cleared)) := by
  obtain ⟨sz,dvd,kind⟩ := fit yes
  have request := Option.isSome_iff_ne_none.mpr yes
  by_cases h : s.pending
  · obtain ⟨seen,w⟩ := (Bool.and_eq_true _ _).mp h
    simp [update,represent,request,Selector.Summary.add,Selector.Summary.pending,
      Selector.Summary.free,seen,w,merged _ _ _ d bounds.1 bounds.2 sz dvd]
  obtain ⟨⟨old,c⟩,seen,x,y⟩ := s
  cases old with
  | none =>
    simp [Selector.Summary.pending] at h
    obtain ⟨rfl,sx,sy⟩ := unused (by simp [Selector.Summary.free,h])
    change x = 0 at sx
    change y = 0 at sy
    simp [update,represent,request,Selector.Summary.add,Selector.Summary.pending,
      Selector.Summary.free,h,sx,sy,image,show tagged p false = p from rfl,
      initial p d sz dvd kind]
  | some z =>
    cases w : z.weak with
    | false =>
      simp [update,represent,request,Selector.Summary.add,Selector.Summary.pending,
        Selector.Summary.free,w,image,protectedStrong (tagged p cleared) d z]
    | true =>
      simp [Selector.Summary.pending,w] at h
      obtain ⟨rfl,sx,sy⟩ := unused (by simp [Selector.Summary.free,h,w])
      change x = 0 at sx
      change y = 0 at sy
      simp [update,represent,request,Selector.Summary.add,Selector.Summary.pending,
        Selector.Summary.free,h,w,sx,sy,image,show tagged p false = p from rfl,
        displaced p d z sz dvd kind]

end LinkReference.Interleaved
