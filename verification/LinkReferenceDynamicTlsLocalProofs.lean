import LinkReferenceDynamicTlsLocal

namespace LinkReference.Dynamic.TlsLocal
open Relr.Elf Relr.Elf.Objects Relr.Dynamic.PltX86
open Relr.Dynamic.Runtime (Record records Config Modules lower word)
open Relr.Dynamic.Tls (Block dtpmod dtpoff gd template)
open TlsUse (rows loader resolverName)

variable {x : Image} {b : ByteArray} {u : Access}

/-- Every input row is accounted for, including the PLT32 following
each TLSLD, and no independent field can clobber a lookup sequence. -/
theorem input_exact {f : FileInfo} {ts : List Piece} {text t : Section}
    {helper : Nat} {us : List Access} (ok : accesses b f ts text t helper = .ok us) :
    rows b t = us.flatMap (·.input helper) ∧
    us.Pairwise (fun a b => a.stop ≤ b.start ∨ b.stop ≤ a.start) := by
  unfold accesses at ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,paired,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,disjoint,ok⟩ := LinkObjects.bind_read ok
  cases ok
  have h := LinkObjects.checked paired
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.2,of_decide_eq_true (LinkObjects.checked disjoint)⟩

theorem linked (ok : link x = .ok b) :
    x.placed.Present b ∧ ∃ c, audit x b = .ok c ∧ records c.obj = .ok (requests x.placed.spots) := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := LinkObjects.bind_read ok
    cases ok
    exact ⟨built made,c,read,c.relocated⟩
  · contradiction

/-- All TLSLD instructions share a module index and the same versioned
loader service. The second word of the index remains zero. -/
theorem resolver (c : Certificate x b) (hu : u ∈ x.accesses) (lookup : u.lookup = true)
    (bias : Nat) :
    let m := x.placed.spots
    let p := addr m ".text" + u.field
    rip (bias+(p+4)) (number b p 4) = bias+addr m ".got" ∧
    rip (bias+(p+9)) (number b (p+5) 4) = bias+entryPC (bases m) 0 false ∧
    number b (addr m ".got"+8) 8 = 0 ∧
    c.obj.raw[1]? = some ⟨resolverName,0x12,0,0,0⟩ ∧
    c.obj.ver.entries[1]? = some (some ⟨ascii "GLIBC_2.3",false,some loader⟩) ∧
    records c.obj = .ok [⟨addr m ".got",16,0,0,false⟩,⟨slot (bases m) 0,7,1,0,true⟩] := by
  have installed := c.installed.2 u hu
  simp only [Access.Installed,lookup,ite_true] at installed
  obtain ⟨_,_,fit,lea,member⟩ := installed
  obtain ⟨_,_,_,_,sym,ver,jumps,_⟩ := c.published
  obtain ⟨reach,call⟩ := c.calls.2.2 u.call member
  refine ⟨by rw [lea]; exact displacement fit bias,?_,c.installed.1,sym,ver,c.relocated⟩
  simp only [dest,nextPC,Access.call,jumps,Nat.add_assoc] at call reach ⊢
  rw [call]
  exact displacement reach bias

/-- A zero-symbol DTPMOD64 uses this DSO's own module even in a
scope containing earlier definitions with identical names. -/
theorem moduleId (c : Certificate x b) (cfg : Config) (os : List Relr.Dynamic.Mixed.Image)
    {mods : Modules} {w : Block} (found : mods.lookup c.obj.dir.soname = some w) :
    ∃ r rs, records c.obj = .ok (r :: rs) ∧ r.offset = addr x.placed.spots ".got" ∧
      lower cfg os mods c.obj r = .ok (.data (word (dtpmod w))) := by
  have rows := c.relocated
  unfold requests at rows
  generalize addr x.placed.spots ".got" = a at rows ⊢
  refine ⟨_,_,rows,rfl,?_⟩
  simp [lower,Relr.Dynamic.Runtime.tlsAction,need,found]
  rfl

/-- The DTPOFF32 field names the expected byte, including bytes in
the zero tail. Adding it to the module base returned by the helper
reaches this thread's own copy of the initializer. -/
theorem address (c : Certificate x b) (hu : u ∈ x.accesses) (lookup : u.lookup = false)
    {xs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout xs) (hw : w ∈ xs)
    (init : w.init = template b c.segment) :
    let m := x.placed.spots
    let off := number b (addr m ".text"+u.field) 4
    off = u.offset m ∧ w.init[off]? = some u.initial ∧
    (gd xs w.tp (dtpmod w) (number b (addr m ".got"+8) 8)).map (·+off) =
      some (w.base+u.offset m) := by
  have installed := c.installed.2 u hu
  simp only [Access.Installed,lookup,Bool.false_eq_true,ite_false] at installed
  obtain ⟨field,_,small,initial⟩ := installed
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,size,_⟩ := c.published
  have len : w.init.length = c.segment.memsz := by
    rw [init, Relr.Dynamic.Tls.template_size size]
  have base := (Relr.Dynamic.Tls.addresses ok hw 0 0 0 (by simp [dtpoff,len]; omega)).1
  simp only [field,c.installed.1]
  refine ⟨trivial,?_,?_⟩
  · rw [init,Relr.Dynamic.Tls.template_exact b _ _ small,initial]
  · simp [dtpoff] at base
    rw [base]
    rfl

/-- Installing every thread block into a common memory still gives
the input byte at the address computed from the emitted fields. -/
theorem initialized (c : Certificate x b) (hu : u ∈ x.accesses) (lookup : u.lookup = false)
    {xs : List Block} {w : Block} (ok : Relr.Dynamic.Tls.layout xs) (hw : w ∈ xs)
    (init : w.init = template b c.segment) (mem : Relr.Store.File) :
    let m := x.placed.spots
    let off := number b (addr m ".text"+u.field) 4
    (gd xs w.tp (dtpmod w) (number b (addr m ".got"+8) 8)).map
      (fun base => Relr.Dynamic.Tls.initialMemory mem xs (base+off)) = some u.initial := by
  obtain ⟨field,byte,location⟩ := address c hu lookup ok hw init
  rw [field,← Relr.Dynamic.Tls.initialized ok hw mem] at byte
  obtain ⟨_,value⟩ := List.getElem?_eq_some_iff.mp byte
  rw [Relr.Store.read_at] at value
  have read := congrArg (Option.map (Relr.Dynamic.Tls.initialMemory mem xs)) location
  rw [Option.map_map,Option.map_some,value] at read
  exact read

end LinkReference.Dynamic.TlsLocal
