import IndexedList
import DynExport

namespace Relr.Dynamic.Export
open Index Index.Mir

/-- Keep the entire logical row together during sorting. Globals and copy
aliases have separate identities and may share the same spelling. -/
structure Row where
  name : List Byte
  id : Nat
  alias : Bool
  offset : Nat
  version : Nat
  deriving Repr, DecidableEq

def Row.spelling (x : Row) := x.name.map BitVec.toNat
def Row.hash (x : Row) := direct seed x.name
def Row.key (n : Nat) (x : Row) := bucketOf (shape 0 n 32) x.hash
def buckets (n : Nat) := (shape 0 n 32).buckets

theorem fits (n : Nat) (x : Row) : Row.key n x < buckets n :=
  Nat.mod_lt _ (dimensions 0 n 32).1

def order (xs : List Row) := count (Row.key xs.length) (buckets xs.length) xs

theorem permute (xs : List Row) : (order xs).Perm xs :=
  permutation _ (fun x _ => fits _ x)

theorem unchanged (xs : List Row)
    (h : xs.Pairwise (fun a b => Row.key xs.length a ≤ Row.key xs.length b)) :
    order xs = xs := fastPath _ (fun x _ => fits _ x) h

theorem same_bucket (xs : List Row) (x : Row) :
    matching (Row.key xs.length) (order xs) (Row.key xs.length x) =
      matching (Row.key xs.length) xs (Row.key xs.length x) := by
  rw [order,stable,ite_eq_left (fits _ _)]

theorem covers (xs : List Row) :
    let names := (order xs).map Row.name
    let s := shape 0 names.length 64
    (names.map (direct seed)).Pairwise (fun a b => bucketOf s a ≤ bucketOf s b) := by
  dsimp only
  rw [List.length_map,(permute xs).length_eq,List.pairwise_map,List.pairwise_map]
  exact sorted (Row.key xs.length) (buckets xs.length) xs

def numbered (base : Nat) (xs : List Row) := (order xs).indexedFrom base
def select (base : Nat) (xs : List Row) (alias : Bool) :=
  (numbered base xs).filter (fun p => p.2.alias == alias)

theorem indices (base : Nat) (xs : List Row) :
    (numbered base xs).map Prod.fst = List.range' base xs.length ∧
    ((numbered base xs).map Prod.fst).Nodup ∧
    ((numbered base xs).map Prod.snd).Perm xs := by
  simp only [numbered,List.indexedFrom_map_fst,List.indexedFrom_map_snd,(permute xs).length_eq]
  exact ⟨True.intro,List.nodup_range',permute xs⟩

theorem divided (base : Nat) (xs : List Row) :
    (select base xs true ++ select base xs false).Perm (numbered base xs) ∧
    ∀ b, ((select base xs b).map Prod.snd).Perm (xs.filter (fun x => x.alias == b)) := by
  constructor
  · have h := List.filter_append_perm (fun p : Nat × Row => p.2.alias) (numbered base xs)
    simpa [select] using h
  · intro b
    have h := (indices base xs).2.2.filter (fun x => x.alias == b)
    rw [List.filter_map] at h
    exact h

/-- Alias slots interleave with globals. Positions in the alias-only or
global-only vector never replace the absolute ELF dynamic symbol index. -/
theorem assigned (base : Nat) (xs : List Row) (b : Bool) (i : Nat) (x : Row) :
    (i,x) ∈ select base xs b ↔
      x.alias = b ∧ base ≤ i ∧ (order xs)[i-base]? = some x := by
  unfold select numbered
  rw [List.mem_filter,beq_iff_eq]
  constructor
  · rintro ⟨h,eq⟩
    obtain ⟨first,last,row⟩ := List.mem_indexedFrom h
    exact ⟨eq,first,by rw [List.getElem?_eq_getElem (by omega),← row]⟩
  · rintro ⟨eq,first,row⟩
    refine ⟨List.mem_iff_getElem?.mpr ⟨i-base,?_⟩,eq⟩
    rw [List.getElem?_indexedFrom,row,show base+(i-base) = i by omega]
    rfl

theorem occurrence (base : Nat) (pre rest : List Row) (x : Row) :
    let xs := pre ++ x::rest
    let key := Row.key xs.length
    let i := base + cursor key xs pre (key x)
    (i,x) ∈ select base xs x.alias ∧
    ((order xs).map Row.offset)[i-base]? = some x.offset ∧
    ((order xs).map Row.hash)[i-base]? = some x.hash ∧
    ((order xs).map Row.version)[i-base]? = some x.version := by
  intro xs key i
  have hit : (order xs)[i-base]? = some x := by
    rw [show i-base = cursor key xs pre (key x) by dsimp only [i]; omega]
    exact scatter key (buckets xs.length) pre rest x (fits _ x)
  exact ⟨(assigned ..).mpr ⟨rfl,Nat.le_add_right _ _,hit⟩,
    by simp [hit],by simp [hit],by simp [hit]⟩

theorem prefixKept (initial : List NameBytes) (xs : List Row) (i : Nat)
    (h : i < initial.length) :
    (initial ++ (order xs).map Row.spelling)[i]? = initial[i]? :=
  List.getElem?_append_left h

/-- Unconditional about input order and export count. Symbol zero is
included by construction. Every query is answered from the new indices. -/
theorem producer (unhashed : List NameBytes) (globals aliases : List Row) :
    let initial := [] :: unhashed
    let xs := globals ++ aliases
    let ys := order xs
    let s := shape initial.length xs.length 64
    ∃ out, run s 0 blank (ys.map Row.hash) = some out ∧
      ∀ query i, i ∈ (table s out xs.length).candidates (initial ++ ys.map Row.spelling)
        (List.range' initial.length xs.length) query ↔
        ∃ x, (i,x) ∈ select initial.length xs x.alias ∧ x.spelling = query := by
  intro initial xs ys s
  have sortedNames := covers xs
  have h := Index.producer initial (by simp [initial]) (ys.map Row.name) sortedNames
  have len : ys.length = xs.length := (permute xs).length_eq
  simp only [List.length_map,len,List.map_map] at h
  obtain ⟨out,ok,lookup⟩ := h
  refine ⟨out,ok,?_⟩
  intro query i
  have eq : i ∈ (table s out xs.length).candidates (initial ++ ys.map Row.spelling)
        (List.range' initial.length xs.length) query ↔
      i ∈ List.range' initial.length xs.length ∧
        (initial ++ ys.map Row.spelling)[i]? = some query := lookup _ _
  rw [eq,List.mem_range'_1]
  constructor
  · rintro ⟨⟨lo,_⟩,raw⟩
    rw [List.getElem?_append_right lo,List.getElem?_map] at raw
    cases k : ys[i-initial.length]? with
    | none => simp [k] at raw
    | some x => exact ⟨x,(assigned ..).mpr ⟨rfl,lo,k⟩,by simpa [k] using raw⟩
  · rintro ⟨x,mem,rfl⟩
    obtain ⟨_,lo,hit⟩ := (assigned ..).mp mem
    change ys[i-initial.length]? = some x at hit
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp hit
    refine ⟨⟨lo,by omega⟩,?_⟩
    rw [List.getElem?_append_right lo,List.getElem?_map,hit]
    rfl

/-- Inputs of dynsym.rs after symbol policy decisions. A true export tag marks
the undefined TLS exports moved ahead of canonical imports by that policy.
Within a class the caller can supply any rank or version order. -/
structure Inputs where
  undefined : List Row
  participating : List Row
  canonical : List Row
  copies : List Row
  exports : List (Bool × Row)
  aliases : List Row

def Inputs.tls (p : Inputs) := (p.exports.filter Prod.fst).map Prod.snd
def Inputs.initial (p : Inputs) := p.undefined ++ p.participating ++ p.tls
def Inputs.globals (p : Inputs) :=
  p.canonical ++ p.copies ++ (p.exports.filter (fun x => !x.1)).map Prod.snd

-- The counts in bald-layout-dyn-info, calculated independently of the split.
def Inputs.defined (p : Inputs) :=
  p.copies.length + (p.exports.length - p.tls.length) + p.canonical.length

def Inputs.first (p : Inputs) :=
  (p.initial ++ p.globals).length - p.defined + 1

def Inputs.nexports (p : Inputs) := p.defined + p.aliases.length

theorem plan (p : Inputs) :
    p.defined = p.globals.length ∧
    p.first = ([] :: p.initial.map Row.spelling).length ∧
    p.nexports = (p.globals ++ p.aliases).length ∧
    p.first + p.nexports = (p.initial ++ p.globals).length + p.aliases.length + 1 := by
  have eq := (List.filter_append_perm Prod.fst p.exports).length_eq
  simp only [Inputs.first,Inputs.nexports,Inputs.defined,Inputs.globals,Inputs.tls,
    List.length_append,List.length_cons,List.length_map] at eq ⊢
  omega

theorem plannedProducer (p : Inputs) :
    let initial := [] :: p.initial.map Row.spelling
    let xs := p.globals ++ p.aliases
    let s := shape p.first p.nexports 64
    ∃ out, run s 0 blank ((order xs).map Row.hash) = some out ∧
      ∀ query i, i ∈ (table s out p.nexports).candidates (initial ++ (order xs).map Row.spelling)
        (List.range' p.first p.nexports) query ↔
        ∃ x, (i,x) ∈ select p.first xs x.alias ∧ x.spelling = query := by
  dsimp only
  rw [(plan p).2.1,(plan p).2.2.1]
  exact producer (p.initial.map Row.spelling) p.globals p.aliases

end Relr.Dynamic.Export
