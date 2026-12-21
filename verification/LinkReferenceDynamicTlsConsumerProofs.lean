import LinkReferenceDynamicTlsConsumer

namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records)

variable {x : Image} {b : ByteArray} {u : Use}

/-- No skipped call marker, spare PLT32, or overlapping instructions. -/
theorem input_exact {f : FileInfo} {text t : Section} {helper : Nat} {us : List Use}
    (ok : uses b f text t helper = .ok us) :
    rows b t = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold uses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  have h := LinkObjects.checked paired
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.2,of_decide_eq_true (LinkObjects.checked disjoint)⟩

private theorem member {us : List Use} (h : u ∈ us) : u.slot ∈ slots us :=
  List.mem_eraseDups.mpr (List.mem_map_of_mem h)

private theorem apart {a b : Slot} (ss : List Slot) (ha : a ∈ ss) (hb : b ∈ ss) (ne : a ≠ b) :
    let off := fun s => bytesFor (ss.take (ss.idxOf s))
    off a + a.width ≤ off b ∨ off b + b.width ≤ off a := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    by_cases ea : s = a
    · subst s; simp [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne]
    by_cases eb : s = b
    · subst s; simp [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea]
    have tail := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ea))
      ((List.mem_cons.mp hb).resolve_left (Ne.symm eb))
    simpa [bytesFor,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea,beq_eq_false_iff_ne.mpr eb,
      Nat.add_assoc] using tail

/-- Repeated requests for the same name and model reach the same slot.
Distinct requests have disjoint extents even when the names agree. -/
theorem sharing {us : List Use} {v : Use} (hu : u ∈ us) (hv : v ∈ us) (m : Map) :
    (u.slot = v.slot → target m us u.slot = target m us v.slot) ∧
    (u.slot ≠ v.slot → target m us u.slot + u.slot.width ≤ target m us v.slot ∨
      target m us v.slot + v.slot.width ≤ target m us u.slot) := by
  refine ⟨fun h => by rw [h],fun ne => ?_⟩
  simpa [target,offsetOf,Nat.add_assoc] using apart (slots us) (member hu) (member hv) ne

theorem linked (ok : link x = .ok b) :
    x.layout.Present b ∧ ∃ c, audit x b = .ok c ∧ records c.obj = .ok (requests x) := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := LinkObjects.bind_read ok
    cases ok
    exact ⟨built made,c,read,c.relocated⟩
  · contradiction

def HasRows (m : Model) (p i : Nat) (rs : List Record) :=
  match m with
  | .gd => Record.mk p 16 i 0 false ∈ rs ∧ Record.mk (p+8) 17 i 0 false ∈ rs
  | .ie => Record.mk p 18 i 0 false ∈ rs
  | .desc => Record.mk p 36 i 0 false ∈ rs

/-- Connect each actual instruction to its writable GOT entry, the
decoded dynamic relocation(s), the import row and the provider lookup. -/
theorem access (c : Certificate x b) (hu : u ∈ x.sites) (bias : Nat) :
    let m := x.layout.spots
    let p := target m x.sites u.slot
    let i := (names x.sites).idxOf u.slot.name+1
    rip (bias+(field m u+4)) (number b (field m u) 4) = bias+p ∧
    c.obj.raw[i]? = some ⟨u.slot.name,0x16,0,0,0⟩ ∧
    (∃ winner, Relr.Dynamic.Tls.lookup x.modules u.slot.name = some winner) ∧
    ∃ rs, records c.obj = .ok rs ∧ HasRows u.slot.model p i rs := by
  obtain ⟨reach,word⟩ := c.accesses u hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,imports⟩ := c.published
  have named : u.slot.name ∈ names x.sites := List.mem_eraseDups.mpr (List.mem_map_of_mem hu)
  obtain ⟨found,imp⟩ := imports u.slot.name named
  refine ⟨by rw [word]; exact displacement reach bias,imp,Option.isSome_iff_exists.mp found,
    requests x,c.relocated,?_⟩
  have contains (r : Rela) (hr : r ∈ u.slot.relas x.sites) :
      row x.layout.spots r ∈ requests x :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,member hu,hr⟩))
  cases h : u.slot.model <;> simp only [HasRows]
  · constructor
    · exact contains ⟨".got",offsetOf x.sites u.slot,16,_,0⟩ (by simp [Slot.relas,h])
    · simp only [target,Nat.add_assoc]
      exact contains ⟨".got",offsetOf x.sites u.slot+8,17,_,0⟩ (by simp [Slot.relas,h])
  · exact contains ⟨".got",offsetOf x.sites u.slot,18,_,0⟩ (by simp [Slot.relas,h])
  · exact contains ⟨".got",offsetOf x.sites u.slot,36,_,0⟩ (by simp [Slot.relas,h])

/-- Each GD sequence calls the shared PLT entry whose JUMP_SLOT
names the loader's GLIBC_2.3 service. -/
theorem resolver (c : Certificate x b) (hu : u ∈ x.sites) (gd : u.slot.model = .gd)
    (bias : Nat) :
    let m := x.layout.spots
    let i := (names x.sites).length+1
    let k := x.job.jumps.idxOf i
    let p := addr m ".text"+(u.field+8)
    rip (bias+(p+4)) (number b p 4) = bias+entryPC (bases m) k false ∧
    c.obj.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    c.obj.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    ∃ rs, records c.obj = .ok rs ∧
      Record.mk (slot (bases m) k) 7 i 0 true ∈ rs := by
  obtain ⟨_,_,_,_,_,planned,_,version,_,_⟩ := c.published
  let i := (names x.sites).length+1
  let r : Reference := ⟨u.field+8,i,".text",2^64-4⟩
  have member : r ∈ x.job.calls := by
    rw [planned]
    exact List.mem_map.mpr ⟨u,List.mem_filter.mpr ⟨hu,by simp [gd]⟩,rfl⟩
  obtain ⟨symbol,ver⟩ := version (List.ne_nil_of_mem member)
  obtain ⟨fit,call⟩ := c.calls.2.2 r member
  have named : i ∈ x.job.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  have lt := List.idxOf_lt_length_iff.mpr named
  have pair := List.mk_mem_indexed_iff_getElem?.mpr
    (List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩)
  refine ⟨?_,symbol,ver,requests x,c.relocated,List.mem_append_right _ (List.mem_map_of_mem pair)⟩
  simp only [dest,nextPC,r,i] at call fit
  rw [call]
  exact displacement fit bias

open Relr.Dynamic.Tls (Block Binding dtpoff dtpmod tpoff gd ie desc runDesc)

/-- Interpret the model's GD pair, IE word or static descriptor for
the thread selected by tp. -/
def address (model : Model) (xs : List Block) (tp resolver : Nat) (w : Binding) :=
  let block : Block := ⟨tp,w.id,w.delta,[]⟩
  match model with
  | .gd => gd xs tp (dtpmod block) (dtpoff w.value 0)
  | .ie => some (ie tp (tpoff block w.value 0))
  | .desc => runDesc resolver tp (desc resolver block w.value 0)

/-- The provider is picked in command order. For a valid loader
placement, all three forms reach that definition in the calling thread. -/
theorem providerAddress (c : Certificate x b) (hu : u ∈ x.sites) :
    ∃ w m s, Relr.Dynamic.Tls.lookup x.modules u.slot.name = some w ∧
      m ∈ x.modules ∧ s ∈ m.defs ∧ s.name = u.slot.name ∧
      ∀ xs tp resolver, Relr.Dynamic.Tls.layout xs → m.block tp ∈ xs →
        dtpoff s.value 0 < (m.block tp).init.length →
        address u.slot.model xs tp resolver w = some ((m.block tp).base + dtpoff s.value 0) := by
  obtain ⟨w,found⟩ := (access c hu 0).2.2.1
  obtain ⟨m,hm,s,hs,name,id,delta,value⟩ := (Relr.Dynamic.Tls.selected found).2.2
  refine ⟨w,m,s,found,hm,hs,name,fun xs tp resolver ok mem live => ?_⟩
  obtain ⟨general,initial,descriptor⟩ := Relr.Dynamic.Tls.addresses ok mem resolver _ _ live
  unfold address
  rw [← id,← delta,← value]
  cases u.slot.model
  · exact general
  · exact congrArg some initial
  · exact descriptor

end LinkReference.Dynamic.TlsUse
