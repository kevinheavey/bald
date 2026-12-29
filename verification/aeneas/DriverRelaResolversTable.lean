import DriverRelaResolvers

/-! Layout's resolver collection and the borrow in bald-output-dyn.
The section value calculation and the script symbol dictionary are inputs.
A canonical symbol value (the stub address) is never used. -/
open Aeneas Aeneas.Std Result bald_iplt_table bald_got_key
open DriverIpltRela
namespace DriverRelaResolvers

variable {σ : Type} [SharedTypes.Foreign σ]

structure Sources (σ : Type) [SharedTypes.Foreign σ] where
  globals : Slice (SharedTypes.bald_resolve_types.Global (σ := σ))
  sectionValue : SharedTypes.bald_input_types.InputSymbolId → Option Std.U64
  script : SharedTypes.bald_global_name.ShortBytes (σ := σ) → Option Std.U64

def raw (d : Sources σ) : GotTarget → Option Std.U64
  | .Local f sym => d.sectionValue ⟨f,sym⟩
  | .Global id => do
    let global ← d.globals.val[id.val]?
    match global.«def» with
    | .Section origin => d.sectionValue origin
    | .LinkerDefined => d.script global.name
    | _ => none

/-- The resolver vector of SyntheticLayout, in physical slot order. -/
def finish (d : Sources σ) (t : IpltTable) : Option (alloc.vec.Vec Std.U64) :=
  match h : t.keys.val.mapM (raw d) with
  | none => none
  | some rs => some (.from rs (by rw [(collected h).1]; exact t.keys.property))

/-- Resolving all keys suffices to build the vector. -/
theorem finished (d : Sources σ) (t : IpltTable)
    (all : ∀ k ∈ t.keys.val, ∃ r, raw d k = some r) :
    ∃ v, finish d t = some v := by
  obtain ⟨rs,run⟩ := complete all
  unfold finish
  split
  · rename_i failed
    rw [run] at failed
    contradiction
  · exact ⟨_,rfl⟩

theorem ordered (d : Sources σ) (t : IpltTable) {v}
    (built : finish d t = some v) :
    t.keys.val.mapM (raw d) = some (alloc.vec.Vec.deref v).val := by
  unfold finish at built
  split at built
  · contradiction
  · cases built
    rwa [alloc.vec.Vec.deref,Slice.from_val,alloc.vec.Vec.from_val]

/-- The actual input slice borrowed from the completed vector determines
all the rows, including duplicate addresses and otherwise unused owners. -/
theorem tableRows (d : Sources σ) (t : IpltTable) {v}
    (built : finish d t = some v) (g : Igot) (word : g.word.val = 8)
    (room : g.address.val + 8*t.keys.val.length ≤ 2^64) :
    ∃ rows, writer g (alloc.vec.Vec.deref v) = ok rows ∧
      rows.length = t.keys.val.length ∧
      ∀ i : Nat, (rows.map fields)[i]? = (t.keys.val[i]?.bind (raw d)).map
        (fun r => [g.address.val+i*8,37,r.val]) := by
  have run := ordered d t built
  obtain ⟨len,_⟩ := collected run
  obtain ⟨rows,ran,eq⟩ := enumerated g word (alloc.vec.Vec.deref v) (by rw [len]; exact room)
  refine ⟨rows,ran,?_,?_⟩
  · simpa [requests,len] using congrArg List.length eq
  · intro i
    rw [eq,List.getElem?_map,requestAt g.address.val (fun r => r.val) run]
    cases t.keys.val[i]?.bind (raw d) <;> rfl

/-- At a numbered table the slot lookup alone identifies the raw resolver.
After aliasing, tableRows still applies to every physical owner. -/
theorem numbered (d : Sources σ) (t : IpltTable) {v}
    (built : finish d t = some v) (valid : IpltSlots.Numbered t)
    {k i} (found : IpltSlots.slot t k = some i) :
    ∃ r, raw d k = some r ∧ (alloc.vec.Vec.deref v).val[i]? = some r := by
  have hit := (valid.place k i).mp found
  obtain ⟨len,order⟩ := collected (ordered d t built)
  have bound := (List.getElem?_eq_some_iff.mp hit).1
  have eq := order i
  rw [hit,Option.bind_some,List.getElem?_eq_getElem (by omega)] at eq
  exact ⟨_,eq.symm,List.getElem?_eq_getElem (by omega)⟩

/-- Start with the translated insertion and follow its result through the
borrow and the iterator. Repeating a key reuses its row. A new key takes
the next position even when its address already occurs in the table. -/
theorem inserted (d : Sources σ) (t : IpltTable) (valid : IpltSlots.Numbered t)
    (k : GotTarget) (few : t.keys.val.length < 2^32-1)
    (all : ∀ j ∈ t.keys.val, ∃ r, raw d j = some r) {r} (known : raw d k = some r)
    (g : Igot) (word : g.word.val = 8)
    (room : g.address.val + 8*(t.keys.val.length+1) ≤ 2^64) :
    ∃ u v rows i, t.try_add k = ok (true,u) ∧ finish d u = some v ∧
      writer g (alloc.vec.Vec.deref v) = ok rows ∧ IpltSlots.slot u k = some i ∧
      (k ∉ t.keys.val → i = t.keys.val.length) ∧
      (∀ j, IpltSlots.slot t k = some j → i = j) ∧
      (rows.map fields)[i]? = some [g.address.val+i*8,37,r.val] := by
  obtain ⟨u,added,right,keys,_,_⟩ := IpltSlots.try_add_exact valid k few
  obtain ⟨v,built⟩ := finished d u (by
    intro j mem
    rw [keys] at mem
    split at mem
    · exact all j mem
    · rcases List.mem_append.mp mem with old | last
      · exact all j old
      · cases List.mem_singleton.mp last
        exact ⟨_,known⟩)
  obtain ⟨rows,ran,_,at_⟩ := tableRows d u built g word (by
    rw [keys]
    split
    · omega
    · simpa using room)
  have locate : ∃ i : Nat, u.keys.val[i]? = some k := by
    rw [← List.mem_iff_getElem?,keys]
    split
    · assumption
    · simp
  obtain ⟨i,hit⟩ := locate
  have slot := (right.place k i).mpr hit
  have unique : ∀ j : Nat, u.keys.val[j]? = some k → i = j := by
    intro j h
    exact Option.some.inj (slot.symm.trans ((right.place k j).mpr h))
  refine ⟨u,v,rows,i,added,built,ran,slot,?_,?_,?_⟩
  · intro fresh
    apply unique
    simp [keys,fresh]
  · intro j prev
    have old := (valid.place k j).mp prev
    apply unique
    rwa [keys,ite_eq_left (List.mem_of_getElem? old)]
  · rw [at_,hit,Option.bind_some,known]
    rfl

/-- Section origins for the location projection of IfuncCanonical.Valid.
A linker-defined name without a section has no location here. -/
def origin (d : Sources σ) : GotTarget → Option SharedTypes.bald_input_types.InputSymbolId
  | .Local f sym => some ⟨f,sym⟩
  | .Global id => do
    let global ← d.globals.val[id.val]?
    match global.«def» with
    | .Section source => some source
    | _ => none

private theorem fromSection (d : Sources σ) (k : GotTarget) {o}
    (hit : origin d k = some o) : raw d k = d.sectionValue o := by
  cases k with
  | Local => cases hit; rfl
  | Global id =>
    cases lookup : d.globals.val[id.val]? with
    | none => simp [origin,lookup] at hit
    | some entry =>
      cases defn : entry.«def» <;> simp [origin,lookup,defn] at hit
      simp [raw,lookup,defn,hit]

/-- The Valid invariant used by IfuncProjection allows the slot map to
redirect a name to another key. Section placement suffices to identify
its addend, without requiring a one-to-one table after alias processing. -/
theorem redirected (d : Sources σ) (t : IpltTable) {v}
    (built : finish d t = some v) (g : Igot) (word : g.word.val = 8)
    (room : g.address.val + 8*t.keys.val.length ≤ 2^64)
    (encode : GotTarget → Nat) (decode : Nat → GotTarget)
    (round : ∀ k, decode (encode k) = k)
    (body : SharedTypes.bald_input_types.InputSymbolId → Option IfuncCanonical.Place)
    (home : IfuncCanonical.Place → Option Std.U64)
    (placed : ∀ o p, body o = some p → d.sectionValue o = home p)
    (flags : Nat → UInt8)
    (valid : IfuncCanonical.Valid (fun n => (origin d (decode n)).bind body)
      ((t.keys.val.map encode).map fun n => (origin d (decode n)).bind body)
      (fun n => ⟨IpltSlots.slot t (decode n),decide (decode n ∈ t.canonical.keys),flags n⟩))
    {n i p} (slot : IpltSlots.slot t (decode n) = some i)
    (defined : (origin d (decode n)).bind body = some p) :
    ∃ rows r, writer g (alloc.vec.Vec.deref v) = ok rows ∧
      home p = some r ∧ raw d (decode n) = some r ∧
      (rows.map fields)[i]? = some [g.address.val+i*8,37,r.val] := by
  have run : (t.keys.val.map encode).mapM (raw d ∘ decode) =
      some (alloc.vec.Vec.deref v).val := by
    simpa [Function.comp_def,round] using ordered d t built
  obtain ⟨r,addr,resolved,_,request⟩ := aliasRequest (k := n) (home := home) valid (by
    intro j q h
    obtain ⟨o,source,loc⟩ := Option.bind_eq_some_iff.mp h
    exact (fromSection d (decode j) source).trans (placed o q loc)) run slot defined
      g.address.val (fun r => r.val)
  obtain ⟨rows,ran,eq⟩ := enumerated g word (alloc.vec.Vec.deref v) (by
    rw [(collected run).1,List.length_map]; exact room)
  refine ⟨rows,r,ran,addr,resolved,?_⟩
  rw [eq,List.getElem?_map,request]
  rfl

#print axioms redirected
#print axioms finished
#print axioms inserted
#print axioms ordered
#print axioms tableRows
#print axioms numbered
end DriverRelaResolvers
