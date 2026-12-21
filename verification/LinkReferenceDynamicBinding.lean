import LinkReferenceDynamicProofs

/-! From an input call through the emitted displacement, PLT stub and
JUMP_SLOT to the runtime resolution in the decoded dependency graph. -/
namespace LinkReference.Dynamic
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

variable {j : Job} {b : ByteArray} {i sym : Nat}

theorem entry (c : Certificate j b) {r : Reference} (hr : r ∈ j.calls) (bias : Nat) :
    let m := (plan j).spots
    let k := j.jumps.idxOf r.sym
    j.jumps[k]? = some r.sym ∧
    rip (bias+nextPC m r) (number b (addr m ".text"+r.offset) 4) =
      bias+entryPC (bases m) k false := by
  have inside : r.sym ∈ j.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem hr)
  have lt := List.idxOf_lt_length_iff.mpr inside
  obtain ⟨reach,field⟩ := c.calls.2.2 r hr
  exact ⟨List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩,
    by rw [field]; exact displacement reach bias⟩

private theorem geometry (c : Certificate j b) (row : j.jumps[i]? = some sym) :
    PltX86.Layout (bases (plan j).spots) j.jumps.length false := by
  have h := c.calls.1 (by intro h; simp [h] at row)
  exact ⟨h.1,by simp,h.2.1,h.2.2⟩

/-- Decode the instructions and GOT initializer in this file. The cold
branch supplies the image cookie and relocation ordinal, and the hot
branch uses the cached address without disturbing the caller's stack. -/
theorem dispatchAt (c : Certificate j b) (row : j.jumps[i]? = some sym)
    (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let v := bases (plan j).spots
    let target := mem (bias+slot v i)
    Relr.Store.read (bytes b) (v.rel+24*i) 24 =
      Relr.serialize 8 false [slot v i,sym*2^32+7,0] ∧
    dispatch (atFile v (bytes b) i false) bias (bias+entryPC v i false) false mem stack =
      if target == bias+landing v i false then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::i::stack)
      else some (target,stack) :=
  dispatch_exact (geometry c row) c.calls.2.1 row bias mem stack

/-- The emitted PLT index counts from the start of DT_JMPREL, even in
an image with preceding ordinary data relocations. -/
theorem publishedRequest {o : Dso} {m : Map} {extra : List (Option Request)}
    (pub : PublishesAt j o m extra) (row : j.jumps[i]? = some sym) :
    ∃ s, o.symbols[sym]? = some s ∧
      o.rs[(j.packedRows m).length+(j.pointers.length+extra.length+i)]? = some ⟨slot (bases m) i,.jump s⟩ := by
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := pub
  have eq := congrArg (fun xs => xs[j.pointers.length+extra.length+i]?) rows
  rw [← List.append_assoc,List.getElem?_append_right (by simp)] at eq
  simp only [List.length_append,List.length_map,Nat.add_sub_cancel_left,List.getElem?_map,
    List.getElem?_drop,List.indexed,List.getElem?_indexedFrom,row,Option.map_some,Nat.zero_add] at eq
  change o.rs[(j.packedRows m).length+(j.pointers.length+extra.length+i)]?.map some =
    some (jumpRequest m o (i,sym)) at eq
  cases h : o.symbols[sym]? with
  | none => simp [jumpRequest,h] at eq
  | some s => exact ⟨s,rfl,by simpa [jumpRequest,h] using eq⟩

theorem requestAt (c : Certificate j b) (row : j.jumps[i]? = some sym) :
    ∃ s, c.obj.symbols[sym]? = some s ∧
      c.obj.rs[(j.packedRows (plan j).spots).length + (j.pointers.length +
        (j.fixups.requests (plan j).spots c.obj j.output.packRelative).length+i)]? =
          some ⟨slot (bases (plan j).spots) i,.jump s⟩ :=
  publishedRequest c.published row

/-- Every JUMP_SLOT in the discovered group can bind immediately.
The same resolution determines the call result and the word cached
after demand, including in libraries reached only through other DSOs. -/
theorem bindingInGroup (c : Certificate j b) (o : Dso) (ho : o ∈ c.group.objects)
    {site : Nat} {s : Relr.Dynamic.Symbol} (mem : Request.mk site (.jump s) ∈ o.rs)
    (calls : List Request) :
    let scope := scopeOf c.group.objects
    let state := c.group.after o calls
    ∃ v, Resolved scope s v ∧
      (Lazy.invoke policy scope o state ⟨site,.jump s⟩).1 = some (v % 2^64) ∧
      peek 8 state.mem site =
        if Lazy.eager policy o.dir.ts = false ∧ Request.mk site (.jump s) ∉ calls
        then (o.src.bias + peek 8 o.mem site) % 2^64 else v % 2^64 := by
  intro scope state
  have ok := List.all_eq_true.mp c.eager o ho
  have eager := (apply_sound ok o.src.bias (List.Perm.refl _)).1 _ mem
  obtain ⟨v,win,_⟩ := eager.2
  have resolved : resolveWith policy.dynamicWeak (scopeOf c.group.objects) s = some v :=
    (resolveWith_iff ..).mpr win
  have live := (((Lazy.group_sound c.group).2.2 o ho).2.2.2.2 calls).2 _ _ mem
  have word := Lazy.slot_word c.group o ho site s mem calls
  rw [resolved] at live word
  refine ⟨v,win,?_,?_⟩
  · simpa using live
  · simpa using word

theorem bindingMode (c : Certificate j b) : Lazy.eager policy c.obj.dir.ts = j.now := by
  obtain ⟨_,_,_,_,_,_,_,_,mode,_⟩ := c.published
  exact mode

/-- The input option decides whether the word initially names the
resolver continuation or already contains the resolved address. -/
theorem bindingAt (c : Certificate j b) (row : j.jumps[i]? = some sym)
    (calls : List Request) :
    let site := slot (bases (plan j).spots) i
    let scope := scopeOf c.group.objects
    let state := c.group.after c.obj calls
    ∃ s v, c.obj.symbols[sym]? = some s ∧ Resolved scope s v ∧
      (Lazy.invoke policy scope c.obj state ⟨site,.jump s⟩).1 = some (v % 2^64) ∧
      peek 8 state.mem site =
        if j.now = false ∧ Request.mk site (.jump s) ∉ calls
        then (c.obj.src.bias + peek 8 c.obj.mem site) % 2^64 else v % 2^64 := by
  intro site scope state
  obtain ⟨s,hs,hr⟩ := requestAt c row
  have mem : Request.mk site (.jump s) ∈ c.obj.rs := List.mem_iff_getElem?.mpr ⟨_,hr⟩
  obtain ⟨v,hit⟩ := bindingInGroup c c.obj (inScope c) mem calls
  rw [← bindingMode c]
  exact ⟨s,v,hs,hit⟩

end LinkReference.Dynamic
