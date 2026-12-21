import LinkReferenceDynamicTlsConsumer
import LinkReferenceOrigin
import LinkReferenceDynamicGotProofs

namespace LinkReference.Dynamic.TlsUse
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records)

variable {x : Image} {b : ByteArray} {u : Use}

/-- No skipped marker, spare resolver call, or overlapping instructions. -/
theorem input_exact {f : FileInfo} {text : Section} {rs : List Record} {helper : Nat} {us : List Use}
    (ok : uses b f text rs helper = .ok us) :
    rs = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold uses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  have h := LinkObjects.checked paired
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.2,of_decide_eq_true (LinkObjects.checked disjoint)⟩

/-- Every selected row contributes to one decoded TLS sequence, in
input order. Every other row goes to ordinary resolution unchanged. -/
theorem split_exact {f : FileInfo} {text : Section} {ps rest : List Nat}
    {syms : List Import} {us : List Use} (tls : syms.any (·.kind == 6) = true)
    (ok : separate b f text syms ps = .ok (us,rest)) :
    rest = ps.filter (not ∘ selected b f syms) ∧
    ∃ helper, (ps.filter (selected b f syms)).map (fun p => Relr.Dynamic.Runtime.record b p false) =
      us.flatMap (·.input helper) := by
  unfold separate at ok
  simp only [tls,Bool.not_true,Bool.false_eq_true,↓reduceIte,List.partition_eq_filter_filter] at ok
  split at ok
  · rename_i empty
    cases ok
    exact ⟨rfl,0,by simp [List.isEmpty_iff.mp empty]⟩
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,decoded,ok⟩ := LinkObjects.bind_read ok
  cases ok
  exact ⟨rfl,_,(input_exact decoded).1⟩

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
theorem sharing {us : List Use} {v : Use} (hu : u ∈ us) (hv : v ∈ us) (m : Map) (base : Nat) :
    (u.slot = v.slot → target m us u.slot base = target m us v.slot base) ∧
    (u.slot ≠ v.slot → target m us u.slot base + u.slot.width ≤ target m us v.slot base ∨
      target m us v.slot base + v.slot.width ≤ target m us u.slot base) := by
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
    let p := target m x.sites u.slot (first x.job)
    let i := indexOf x.job.imports u.slot.name
    rip (bias+(field m u+4)) (number b (field m u) 4) = bias+p ∧
    c.obj.raw[i]? = some ⟨u.slot.name,0x16,0,0,0⟩ ∧
    (∃ winner, Relr.Dynamic.Tls.lookup x.modules u.slot.name = some winner) ∧
    ∃ rs, records c.obj = .ok rs ∧ HasRows u.slot.model p i rs := by
  obtain ⟨reach,word,_⟩ := c.accesses u hu
  obtain ⟨_,_,_,_,_,_,_,_,_,_,imports,_⟩ := c.published
  have named : u.slot.name ∈ names x.sites := List.mem_eraseDups.mpr (List.mem_map_of_mem hu)
  obtain ⟨found,imp⟩ := imports u.slot.name named
  refine ⟨by rw [word]; exact displacement reach bias,imp,Option.isSome_iff_exists.mp found,
    requests x,c.relocated,?_⟩
  have contains (r : Rela) (hr : r ∈ u.slot.relas x.sites x.job.imports (first x.job)) :
      row x.layout.spots r ∈ requests x :=
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_flatMap.mpr ⟨_,member hu,hr⟩)))
  cases h : u.slot.model <;> simp only [HasRows]
  · constructor
    · exact contains ⟨".got",first x.job + offsetOf x.sites u.slot,16,_,0⟩ (by simp [Slot.relas,h,indexOf])
    · simp only [target,Nat.add_assoc]
      exact contains ⟨".got",first x.job + offsetOf x.sites u.slot+8,17,_,0⟩ (by simp [Slot.relas,h,indexOf])
  · exact contains ⟨".got",first x.job + offsetOf x.sites u.slot,18,_,0⟩ (by simp [Slot.relas,h,indexOf])
  · exact contains ⟨".got",first x.job + offsetOf x.sites u.slot,36,_,0⟩ (by simp [Slot.relas,h,indexOf])

/-- In a mixed GOT, an ordinary relocation cannot overwrite either
word of a TLS descriptor. This includes lazy jump slots. -/
theorem isolated (c : Certificate x b) {a d : Record}
    (ha : a ∈ (relocations x.job x.sites).map (row x.layout.spots))
    (hd : d ∈ ordinaryRows x.job x.layout.spots ++ jumps x.job x.layout.spots) :
    a.offset + width a ≤ d.offset ∨ d.offset + width d ≤ a.offset := by
  have valid := c.ordinary.2.2.2
  unfold requests at valid
  obtain ⟨prior,_,last⟩ := List.pairwise_append.mp valid
  rcases List.mem_append.mp hd with h | h
  · exact ((List.pairwise_append.mp prior).2.2 d h a ha).symm
  · exact last a (List.mem_append_right _ ha) d h

/-- Repacking the code leaves the opcode, descriptor call marker
and GD call prefix adjacent to the patched displacement. -/
theorem intact (c : Certificate x b) (hu : u ∈ x.sites) :
    let p := field x.layout.spots u
    Relr.Store.read (bytes b) (p-u.before.length) u.before.length = u.before ∧
    Relr.Store.read (bytes b) (p+4) u.after.length = u.after :=
  (c.accesses u hu).2.2

/-- The instruction bytes on either side of a packed field come from
the actual input object, even for two sites sharing one GOT slot. -/
theorem packedInstruction (c : Certificate x b) {src : ByteArray} {f : FileInfo}
    {t : Section} {r : Record} {base kind : Nat} (input : decode src f t r kind = .ok u)
    (site : {u with field := base+u.field} ∈ x.sites) :
    let p := addr x.layout.spots ".text"+(base+u.field)
    let n := u.field-u.start
    let k := if u.slot.model == .gd then 4 else if u.slot.model == .desc then 2 else 0
    Relr.Store.read (bytes b) (p-n) n = Relr.Store.read (bytes src) (t.start+u.start) n ∧
    Relr.Store.read (bytes b) (p+4) k = Relr.Store.read (bytes src) (t.start+u.field+4) k := by
  have h := intact c site
  unfold decode at input
  split at input <;> try contradiction
  obtain ⟨_,_,input⟩ := LinkObjects.bind_read input
  split at input <;> try contradiction
  all_goals
    obtain ⟨_,_,input⟩ := LinkObjects.bind_read input
    obtain ⟨_,_,input⟩ := LinkObjects.bind_read input
    cases input
    simpa only [field,Use.start,Relr.Store.read,List.length_map,List.length_range] using h

/-- Each direct GD sequence calls the shared PLT entry whose JUMP_SLOT
names the loader's GLIBC_2.3 service. -/
theorem resolver (c : Certificate x b) (hu : u ∈ x.sites) (gd : u.slot.model = .gd)
    (direct : viaGot u.callKind = false) (bias : Nat) :
    let m := x.layout.spots
    let i := indexOf x.job.imports resolverName
    let k := x.job.jumps.idxOf i
    let p := addr m ".text"+(u.field+8)
    rip (bias+(p+4)) (number b p 4) = bias+entryPC (bases m) k false ∧
    c.obj.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    c.obj.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    ∃ rs, records c.obj = .ok rs ∧
      Record.mk (slot (bases m) k) 7 i 0 true ∈ rs := by
  obtain ⟨_,_,_,_,_,_,_,_,_,resolve,_⟩ := c.published
  let i := indexOf x.job.imports resolverName
  let r := u.call i
  obtain ⟨member,symbol,ver⟩ := resolve u hu gd
  simp only [direct,Bool.false_eq_true,↓reduceIte] at member
  obtain ⟨fit,call⟩ := c.calls.2.2 r member
  have named : i ∈ x.job.jumps := List.mem_eraseDups.mpr (List.mem_map_of_mem member)
  have lt := List.idxOf_lt_length_iff.mpr named
  have pair := List.mk_mem_indexed_iff_getElem?.mpr
    (List.getElem?_eq_some_iff.mpr ⟨lt,List.getElem_idxOf lt⟩)
  refine ⟨?_,symbol,ver,requests x,c.relocated,List.mem_append_right _ (List.mem_map_of_mem pair)⟩
  simp only [dest,nextPC,Use.call,r,i] at call fit
  rw [call]
  exact displacement fit bias

/-- With -fno-plt, the resolver call is RIP-relative to a shared
GLOB_DAT word. Its ordinary GOT slot precedes the TLS tuples and
uses the same exact ABI version as the PLT form. -/
theorem indirectResolver (c : Certificate x b) (hu : u ∈ x.sites) (gd : u.slot.model = .gd)
    (got : viaGot u.callKind) (bias : Nat) :
    let m := x.layout.spots
    let i := indexOf x.job.imports resolverName
    let p := addr m ".text"+(u.field+8)
    let site := x.job.fixups.target m (u.access i)
    GotOperand.call.Intact b p ∧
    rip (bias+(p+4)) (number b p 4) = bias+site ∧
    site+8 ≤ addr m ".got"+first x.job ∧
    c.obj.raw[i]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    c.obj.ver.entries[i]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    ∃ rs, records c.obj = .ok rs ∧ Record.mk site 6 i 0 false ∈ rs := by
  intro m i p site
  obtain ⟨_,_,_,_,_,_,_,_,_,resolve,_⟩ := c.published
  obtain ⟨member,symbol,ver⟩ := resolve u hu gd
  simp only [got,↓reduceIte] at member
  obtain ⟨op,fit,call⟩ := c.ordinary.2.1 (u.access i) member
  have idx := Fixups.slot member
  have pos := List.mk_mem_indexed_iff_getElem?.mpr idx
  have lt := (List.getElem?_eq_some_iff.mp idx).1
  have rela : Rela.mk ".got" (8*x.job.fixups.slots.idxOf i) 6 i 0 ∈
      x.job.fixups.relas m x.job.output.packRelative :=
    List.mem_append_left _ (List.mem_map_of_mem pos)
  have rowAt := List.mem_map_of_mem (f := row m) rela
  refine ⟨op,?_,?_,symbol,ver,requests x,c.relocated,?_⟩
  · rw [show number b p 4 = _ from call]
    exact displacement fit bias
  · change x.job.fixups.slots.idxOf i < x.job.fixups.slots.length at lt
    change addr m ".got"+8*x.job.fixups.slots.idxOf i+8 ≤ _
    unfold first
    omega
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ rowAt))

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
