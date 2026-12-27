import DriverBindRegions

/-! The handoff to DriverProductionDuplicate.Run and DriverResolvedStrong.reached.
A Walk records the constructor arguments and the section slice, not a law
for the constructed Table. Its LawfulFor/Steady, initial invariant, empty
state and returned walk remain obligations of the symbol visit proof. -/
open Aeneas Aeneas.Std Result LinkReference.Keys KeyNumbers.bald_resolve_names
namespace DriverBindRegions
set_option maxHeartbeats 2000000
variable {G : Type} {ns : Slice Row} {buf : List G} {enabled : Bool} {ranges : List Nat}
  {t : Trace G} {i : Nat} {r : Row}

theorem Bound.order (h : Bound ns buf enabled ranges t) :
    t.calls.map Walk.shard = List.range ns.val.length := by
  apply List.ext_getElem
  · simp [h.count]
  intro j left right
  have lt : j < ns.val.length := by simpa using right
  obtain ⟨b,_,_,atCall⟩ := h.each j _ (List.getElem?_eq_getElem lt)
  have loc := (List.getElem?_eq_some_iff.mp atCall).2
  rw [List.getElem_map,loc,List.getElem_range]
  rfl

theorem Bound.once (h : Bound ns buf enabled ranges t) (i : Nat) :
    (t.calls.map Walk.shard).count i = if i < ns.val.length then 1 else 0 := by
  rw [h.order,List.count_range]

theorem Bound.keyWindow (h : Bound ns buf enabled ranges t) (sixteen : ns.val.length = 16)
    {j a z : Nat} (start : ranges[j]? = some a) (stop : ranges[j+1]? = some z) :
    ∃ b w, t.keys[j]? = some (a / 64,z / 64,some b) ∧
      t.calls[j%16]? = some w ∧ w.base = b ∧ b.val = before ns.val (j%16) := by
  have lt : j%16 < ns.val.length := sixteen.symm ▸ Nat.mod_lt _ (by decide : 0 < 16)
  obtain ⟨b,here,eq,call⟩ := h.each _ _ (List.getElem?_eq_getElem lt)
  have window : (ranges.zip (ranges.drop 1))[j]? = some (a,z) :=
    List.getElem?_zip_eq_some.mpr ⟨start,by simpa [List.getElem?_drop,Nat.add_comm] using stop⟩
  refine ⟨b,_,?_,call,rfl,eq⟩
  rw [h.keys,keyCalls,List.getElem?_map,List.getElem?_zipIdx,window]
  simp [here]

theorem Bound.region (h : Bound ns buf enabled ranges t) (hit : ns.val[i]? = some r) :
    ∃ w, t.calls[i]? = some w ∧ w.shard = i ∧ t.bases.val[i]? = some w.base ∧
      w.base.val = before ns.val i ∧
      w.globals = (buf.drop w.base.val).take (width r) ∧ w.globals.length = width r ∧
      w.sections = List.replicate (if enabled then width r else 0) 0#u32 ∧
      w.entries = r.2.2.map (shift w.base) := by
  obtain ⟨b,here,beq,call⟩ := h.each _ _ hit
  obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
  have endAt := before_end ns.val (show i+1 ≤ ns.val.length from lt)
  rw [before_step lt,eq] at endAt
  have le : width r ≤ sum ns.val - before ns.val i := by omega
  refine ⟨_,call,rfl,here,beq,?_,?_,?_,rfl⟩
  · simp [expected,part,beq]
  · simp [expected,part,h.slots,Nat.min_eq_left le]
  · cases enabled <;> simp [expected,part,sections,List.drop_replicate,List.take_replicate,
      Nat.min_eq_left le]

/-- Use the assignment field of DriverProductionNames.Answer with the
machine-key table law below. The index stored by the occurrence and the
rebased hash entry now coincide with a slot of this very walk. -/
theorem Bound.assigned (h : Bound ns buf enabled ranges t) (hit : ns.val[i]? = some r)
    (localIds : Local r) {q : Std.U64 × Std.U32}
    {table : Std.U64 × Std.U32 → Option Nat} {slot : Option Nat}
    (lookup : ∀ k, table q = some k → ∃ e ∈ r.2.2,
      (e.confirm,e.name_len) = q ∧ e.global_index.val = k)
    (assigned : ∃ k, table q = some k ∧ slot = some k) :
    ∃ w e id token, t.calls[i]? = some w ∧ w.shard = i ∧
      slot = some e.global_index.val ∧ (e.confirm,e.name_len) = q ∧
      shift w.base e ∈ w.entries ∧ (shift w.base e).global_index = id ∧
      rebase e.global_index w.base = ok id ∧ id.val = before ns.val i + e.global_index.val ∧
      w.globals[e.global_index.val]? = some token ∧ buf[id.val]? = some token := by
  obtain ⟨k,answer,got⟩ := assigned
  obtain ⟨e,mem,matchKey,idx⟩ := lookup _ answer
  obtain ⟨w,call,shard,_,beq,piece,len,_,rows⟩ := h.region hit
  have small := (localIds e mem).2
  have inside : e.global_index.val < w.globals.length := len.symm ▸ small
  have here := List.getElem?_eq_getElem inside
  have fit : w.base.val + e.global_index.val < 2^32 := by
    have last := before_end ns.val (show i+1 ≤ ns.val.length from (List.getElem?_eq_some_iff.mp hit).1)
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp hit
    rw [before_step lt,eq,← h.total] at last
    have bound : t.total.val < 2^32 := t.total.bv.isLt
    omega
  obtain ⟨_,value,same⟩ := entry fit
  refine ⟨w,e,_,_,call,shard,idx.symm ▸ got,matchKey,?_,rfl,same,by rw [value,beq],here,?_⟩
  · rw [rows]
    exact List.mem_map_of_mem mem
  · rw [value]
    exact (List.getElem?_drop (xs := buf) (i := w.base.val) (j := e.global_index.val)).symm.trans (by
      rw [← List.getElem?_take_of_lt small,← piece]; exact here)

/-- The serial numbering and resolution enumerations have the same
index, even for repeated or empty inputs. The only table premise concerns
the output of number_shard on its own indexed input. -/
theorem handoff {A : Type} (owned : List A) (numberShard : Nat → A → Row)
    (sixteen : owned.length = 16)
    (rows : ns.val = number owned numberShard)
    (fit : sum ns.val < 2^32)
    (locals : ∀ (s : Nat) a, owned[s]? = some a → Local (numberShard s a))
    (enabled : Bool) (ranges : List Nat)
    {alloc : Nat → Option (List G)} {spare : List G}
    (made : alloc (reserve (sum ns.val)) = some spare)
    (room : reserve (sum ns.val) ≤ spare.length) :
    ∃ t, resolveMid ns ranges enabled alloc = some t ∧
      Bound ns (spare.take (sum ns.val)) enabled ranges t ∧
      ∀ (s : Nat) a, owned[s]? = some a →
        (t.calls.map Walk.shard).count s = 1 ∧
        ∃ b, t.bases.val[s]? = some b ∧ b.val = before ns.val s ∧
          t.calls[s]? = some (expected ns.val (spare.take (sum ns.val)) enabled s (numberShard s a) b) := by
  have len : ns.val.length = owned.length := by simp [rows,number]
  have indexed : ∀ (s : Nat) a, owned[s]? = some a → ns.val[s]? = some (numberShard s a) := by
    intro s a atOwned
    simp [rows,number,List.getElem?_zipIdx,atOwned]
  have tables : ∀ r ∈ ns.val, Local r := by
    intro row mem
    obtain ⟨s,hit⟩ := List.mem_iff_getElem?.mp mem
    have lt := (List.getElem?_eq_some_iff.mp hit).1
    rw [len] at lt
    have atOwned := List.getElem?_eq_getElem lt
    rw [indexed _ _ atOwned] at hit
    cases hit
    exact locals _ _ atOwned
  obtain ⟨t,run,h⟩ := serial (len.trans sixteen) fit tables ranges enabled made room
  refine ⟨t,run,h,fun s a hit => ⟨?_,h.each s _ (indexed _ _ hit)⟩⟩
  rw [h.once,len,ite_eq_left (List.getElem?_eq_some_iff.mp hit).1]

theorem Bound.apart (h : Bound ns buf enabled ranges t) {j : Nat} {w v : Walk G}
    (lt : i < j) (left : t.calls[i]? = some w) (right : t.calls[j]? = some v) :
    w.base.val + w.globals.length ≤ v.base.val := by
  have last := (List.getElem?_eq_some_iff.mp right).1
  rw [h.count] at last
  obtain ⟨_,one,_,_,b,_,length,_⟩ := h.region (List.getElem?_eq_getElem (lt.trans last))
  obtain ⟨_,two,_,_,c,_⟩ := h.region (List.getElem?_eq_getElem last)
  rw [left] at one
  rw [right] at two
  cases one
  cases two
  rw [length,b,c]
  exact separate lt last.le

#print axioms handoff
#print axioms Bound.apart
#print axioms Bound.order
#print axioms Bound.once
#print axioms Bound.keyWindow
#print axioms Bound.region
#print axioms Bound.assigned
end DriverBindRegions
