import LinkReadySpelling

/-! Reconstruct the original byte string after publication. The word
carrying the confirmation hash may already have been overwritten by
the local number. Neither the full scan nor the old hash is needed. -/
open Aeneas Aeneas.Std Result LinkObjects LinkPlan LinkResolve
open Relr.Elf Relr.Elf.Objects OccData
namespace LinkReference.Batch
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

def originalName (r : Request) (file : Nat) (o : Occ) : Result Binding.Bytes := do
  let tagged ← Occ.impl.name o
  match tagged with
  | .Wrapped _ => fail .panic
  | .Original len _ =>
    match r.members with
    | .error _ => fail .panic
    | .ok ms =>
      match (r.regular ++ ms)[file]? with
      | none => fail .arrayOutOfBounds
      | some b =>
        match readInfoAs 8 1 b with
        | .error _ => fail .panic
        | .ok f => symbolName b f o.sym len

def initialName (r : Request) (file : Nat) (o : Occ) : Result Binding.Bytes := do
  let key ← originalName r file o
  GlobalValue.initializeName key

variable {r : Request} {j : Job} {x : InputRow} {o : Occ}

theorem original_name (host : Binding.InMemory r) (mem : x ∈ activeRows r j)
    (physical : PhysicalSlot r x o.sym)
    (form : ∃ word, Occ.impl.name o = ok (.Original (Keys.hostIndex x.spelling.bytes.length) word)) :
    ∃ key, originalName r x.file o = ok key ∧ key.val.map UScalar.val = x.spelling.bytes := by
  obtain ⟨ms,b,f,archive,hit,read,eq,_⟩ := physical
  have size := host ms archive b (List.mem_iff_getElem?.mpr ⟨x.file,hit⟩)
  have selected := active_slot mem
  simp only [inputNames,archive,hit,read] at selected
  have present := List.mem_of_getElem? selected
  obtain ⟨extent,terminated⟩ := terminated_names read
  have room : x.spelling.bytes.length ≤ Std.Usize.max := by
    have := terminated _ present
    omega
  rw [names,List.getElem?_map,List.getElem?_drop,Array.getElem?_toList,← eq] at selected
  obtain ⟨sym,slot,same⟩ := Option.map_eq_some_iff.mp selected
  have length : (Keys.hostIndex x.spelling.bytes.length).val = sym.name.length := by
    rw [Keys.host_index room,← same]; rfl
  obtain ⟨key,call,bytes⟩ := symbol_name size read slot length
  obtain ⟨word,tag⟩ := form
  refine ⟨key,?_,by rw [← same]; exact bytes⟩
  simp only [originalName,tag,bind_ok,archive,hit,read,call]

theorem initial_name (host : Binding.InMemory r) (mem : x ∈ activeRows r j)
    (small : x.spelling.bytes.length < 2^32) (physical : PhysicalSlot r x o.sym)
    (form : ∃ word, Occ.impl.name o = ok (.Original (Keys.hostIndex x.spelling.bytes.length) word)) :
    ∃ key, originalName r x.file o = ok key ∧ key.val.map UScalar.val = x.spelling.bytes ∧
      Globals.bald_resolve_types.Global.impl.undefined key = ok (GlobalValue.initial key) ∧
      initialName r x.file o = ok key := by
  obtain ⟨key,call,bytes⟩ := original_name host mem physical form
  have fit : key.val.length < 2^32 := by rwa [← bytes,List.length_map] at small
  refine ⟨key,call,bytes,GlobalValue.undefined_global fit,?_⟩
  rw [initialName,call,bind_ok,(GlobalValue.initialized_name fit).2.2]

end LinkReference.Batch
