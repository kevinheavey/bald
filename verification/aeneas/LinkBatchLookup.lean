import LinkBatchRead

/-! Give each surviving declaration an index and recover the target
from the identifier returned by the translated selector. The index
uses both 32-bit halves of InputSymbolId. Equal definitions can
share a slot because every target field is then identical. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkRepair.Extracted LinkReference.Extracted Relr.Elf Relr.Elf.Objects
open LinkLayout LinkObjects LinkPlan LinkResolve LinkReference.Binding

namespace LinkReference.Batch
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open bald_resolve_binding.bald_input_types bald_resolve_binding.bald_resolve_types

abbrev Destination := _root_.bald_elf_replace_reloc.Target

def numberOf (ds : List Defn) (d : Defn) : InputSymbolId :=
  let i := ds.idxOf d
  ⟨scalar (i / 2^32),scalar (i % 2^32)⟩

def slotOf (id : InputSymbolId) := id.file.val * 2^32 + id.sym.val

def translated (l : Layout) (d : Defn) : Destination :=
  ⟨scalar (LinkPlan.target l d),scalar d.size,false,none,none,false,false,false,false,none⟩

def lookupAt (l : Layout) (ds : List Defn) (id : InputSymbolId) : Destination :=
  ((ds[slotOf id]?).map (translated l)).getD nullTarget

theorem lookupAt_numberOf {l : Layout} {ds : List Defn} {d : Defn}
    (small : ds.length ≤ 2^64) (m : d ∈ ds) :
    lookupAt l ds (numberOf ds d) = translated l d := by
  let i := ds.idxOf d
  have within : i < 2^64 := Nat.lt_of_lt_of_le (List.idxOf_lt_length_of_mem m) small
  have file : (numberOf ds d).file.val = i / 2^32 := by
    change (BitVec.ofNat 32 (i / 2^32)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have sym : (numberOf ds d).sym.val = i % 2^32 := by
    change (BitVec.ofNat 32 (i % 2^32)).toNat = _
    rw [BitVec.toNat_ofNat,Nat.mod_mod]
  have decode : slotOf (numberOf ds d) = ds.idxOf d := by
    rw [slotOf,file,sym]
    change _ = i
    omega
  rw [lookupAt,decode,List.getElem?_idxOf m]
  rfl

def seed (g : Global) (ds : List Defn) : Inputs :=
  ⟨numberOf ds,fun _ => false,g⟩

def catalog (j : Job) := surviving j.source.input

def buildUse (j : Job) (l : Layout) (id : Nat) (exec : Bool) (buf : Buffer) (x : Action) : Use :=
  let base := atId l id
  ⟨x.kind,base.file,buf,scalar base.address,x.row.offset,x.row.addend,exec,
    lookupAt l (catalog j),staticMode⟩

variable {j : Job} {l : Layout} {out : ByteArray} {a : Site}

theorem scalar64 {n : Nat} (small : n < 2^64) : (scalar n : Std.U64).val = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt small)

def Addressed (t : Destination) (kind : Kind) (value : Nat) :=
  (t.weak_undefined → t.address.val = 0) ∧ t.import = none ∧ (operandValue kind t).val = value

theorem actual (file : Implements j l out) (small : (catalog j).length ≤ 2^64)
    (live : a ∈ sites j.source (oracle j.source.input)) {k : Nat} (named : a.key = some k)
    {d : Defn} (winner : (spec (candidates j.source.input k)).winner = some d) :
    Addressed (lookupAt l (catalog j) (numberOf (catalog j) d)) a.kind
      (place l (oracle j.source.input) a).target := by
  have m : d ∈ catalog j := (List.mem_filter.mp (selected_member winner)).1
  have ref : oracle j.source.input k = some d := winner
  have room := (of_decide_eq_true ((Bool.and_eq_true _ _).mp
    (file.2.valid.1.1 _ (file.2.field live))).1).2.2.1
  change (place l (oracle j.source.input) a).target < 2^64 at room
  rw [lookupAt_numberOf small m]
  refine ⟨by simp [translated],rfl,?_⟩
  have targetEq : (place l (oracle j.source.input) a).target = targetFor l a.kind d := by
    simp only [place,named,ref,Option.bind_some,Option.map_some,Option.getD_some]
  rw [targetEq] at room ⊢
  cases h : a.kind.isSize <;> simp only [targetFor,h,ite_false,ite_true,translated,operandValue,
    Bool.false_eq_true] at room ⊢ <;> exact scalar64 room

abbrev SelectorFn := Job → Layout → Global → Use → Action → Result (Resolution Destination)

def correct (select : SelectorFn) (j : Job) (l : Layout) :=
  ∀ {a x}, a ∈ sites j.source (oracle j.source.input) → Action.denotes x a →
    ∀ g id exec buf,
      let u := buildUse j l id exec buf x
      ∃ t, select j l g u x = ok (.resolved t) ∧
        Addressed t x.kind (place l (oracle j.source.input) a).target

def resolve : SelectorFn := fun j _ g u x =>
  match x.symbol with
  | none => ok (.resolved nullTarget)
  | some k => resolveTarget (seed g (catalog j)) (candidates j.source.input k) u x.weak

theorem resolves (file : Implements j l out) (small : (catalog j).length ≤ 2^64) :
    correct resolve j l := by
  intro a x live den g id exec buf u
  have kind := den.1
  have sym := den.2.2.2.2.2.1
  have weak := den.2.2.2.2.2.2
  cases h : a.key with
  | none =>
    exact ⟨nullTarget,by simp [resolve,sym,h],
      by simp [Addressed,operandValue,nullTarget,place,h]⟩
  | some k =>
    let ds := candidates j.source.input k
    let p := seed g (catalog j)
    have clean : (spec ds).collision = false := by
      have count := file.2.resolved.1 k
      simp only [ds,spec,decide_eq_false_iff_not]
      omega
    rw [resolve,sym,h]
    change ∃ t, resolveTarget p ds u x.weak = _ ∧ _
    rw [resolveTarget,fold_refines]
    cases winner : (spec ds).winner with
    | some d =>
      refine ⟨u.target (p.symbol d),?_,?_⟩
      · cases alt : d.weak <;> simp [image,clean,winner,alt]
      rw [kind]
      exact actual file small live h winner
    | none =>
      have miss : oracle j.source.input k = none := winner
      have isWeak := (live_binding file.2 live h).2 miss
      exact ⟨weakTarget,by simp [image,clean,winner,start,weak,isWeak],
        by simp [Addressed,operandValue,weakTarget,place,h,miss]⟩

end LinkReference.Batch
