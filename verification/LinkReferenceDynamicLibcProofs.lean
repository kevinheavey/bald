import LinkReferenceDynamicRelrProofs
import LinkReferenceDynamicLibc

namespace LinkReference.Dynamic.Libc
open Relr.Dynamic Relr.Dynamic.PltX86 Relr.Elf

variable {x : Image} {b : ByteArray}

theorem linked (ok : link x = .ok b) :
    x.layout.Present b ∧ ∃ c, audit x b = .ok c ∧ Entry x b c.obj := by
  unfold link at ok
  split at ok
  · rename_i image made
    obtain ⟨c,read,ok⟩ := Dir.bound ok
    cases ok
    exact ⟨built made,c,read,c.entry⟩
  · contradiction

/-- Starting at the physical ELF entry point at any load bias, the
RIP-relative LEA names the published main, and the call reaches the
first PLT entry. Row one is the versioned undefined function. -/
theorem startupAt {j : Job} {m : Map} {main : Nat} {needed : List Name}
    {raw : List DynSym} {v : Relr.Dynamic.Versions}
    (entry : EntryAt j m main b needed raw v) (calls : Calls j m b) (bias : Nat) :
    let pc := number b 24 8
    rip (bias+(pc+mainPC)) (number b (pc+prologue.length) 4) = bias+main ∧
    raw[j.imports.length+1]? = some ⟨ascii "main",0x12,0,index m ".text",main⟩ ∧
    rip (bias+(pc+call.offset+4)) (number b (pc+call.offset) 4) =
      bias+entryPC (bases m) 0 false ∧
    j.jumps[0]? = some 1 ∧
    raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
    v.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) := by
  obtain ⟨pc,_,fit,lea,_,_,member,first,_,sym,ver,symbol⟩ := entry
  obtain ⟨reach,branch⟩ := calls.2.2 call member
  have idx : j.jumps.idxOf call.sym = 0 := by
    change j.jumps.idxOf 1 = 0
    cases h : j.jumps with
    | nil => simp [h] at first
    | cons n ns =>
      simp [h] at first
      simp [first]
  simp only [pc,lea,branch]
  refine ⟨displacement fit bias,symbol,?_,first,sym,ver⟩
  have landing := displacement reach bias
  simp only [dest,idx,nextPC] at landing ⊢
  exact landing

theorem startup (c : Certificate x b) (bias : Nat) :
    let pc := number b 24 8
    let m := x.layout.spots
    rip (bias+(pc+mainPC)) (number b (pc+prologue.length) 4) = bias+x.main ∧
    c.obj.raw[x.job.imports.length+1]? = some ⟨ascii "main",0x12,0,index m ".text",x.main⟩ ∧
    rip (bias+(pc+call.offset+4)) (number b (pc+call.offset) 4) =
      bias+entryPC (bases m) 0 false ∧
    x.job.jumps[0]? = some 1 ∧
    c.obj.raw[1]? = some ⟨start.name,0x12,0,0,0⟩ ∧
    c.obj.vers.entries[1]? = some (some ⟨ascii "GLIBC_2.34",false,some soname⟩) :=
  startupAt c.entry c.calls bias

/-- The call's relocation names symbol one. In the cold state PLT0
passes the image cookie and ordinal zero to the resolver. In the hot
state this same entry jumps to the address cached by the loader. -/
theorem firstSlot (c : Certificate x b) (bias : Nat) (mem : Nat → Nat) (stack : List Nat) :
    let v := bases x.layout.spots
    let target := mem (bias+slot v 0)
    Relr.Store.read (bytes b) v.rel 24 = Relr.serialize 8 false [slot v 0,2^32+7,0] ∧
    dispatch (atFile v (bytes b) 0 false) bias (bias+entryPC v 0 false) false mem stack =
      if target == bias+landing v 0 false then
        some (mem (bias+v.got+16),mem (bias+v.got+8)::0::stack)
      else some (target,stack) := by
  have row := (startup c bias).2.2.2.1
  have h := c.calls.1 (by intro h; simp [h] at row)
  simpa only [Nat.mul_zero,Nat.add_zero,Nat.one_mul,Bool.false_eq_true,ite_false] using
    dispatch_exact ⟨h.1,by simp,h.2.1,h.2.2⟩ c.calls.2.1 row bias mem stack

/-- Read the rebased instruction field from the final executable,
including fields adjacent to PLT patches. -/
theorem internal (c : Certificate x b) {f : LinkLayout.Field} (mem : f ∈ x.fields) :
    LinkLayout.loaded (x.physical b) f = (↑f.target + f.addend) % LinkLayout.modulus :=
  LinkLayout.loaded_ok c.valid mem

/-- The indirect instruction in the PIE reaches the slot of its
GLOB_DAT request. In every valid relocation order the slot contains
the address selected in the supplied runtime scope. -/
theorem indirectAccess (c : Certificate x b) {r : Access} (mem : r ∈ x.fixups.indirect)
    (bias : Nat) :
    let p := addr x.layout.spots ".text" + r.offset
    let dest := x.fixups.target x.layout.spots r
    r.operand.Intact b p ∧
    rip (bias+(p+r.operand.width)) (number b p 4) = bias+dest ∧
    ∃ s, c.obj.symbols[r.sym]? = some s ∧ Relr.Dynamic.Request.mk dest (.glob s) ∈ c.obj.rs ∧
      ∀ scope, applies scope c.obj.mem c.obj.rs →
        ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
          ∃ v, ResolvedWith false scope s v ∧
            peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) dest = v % 2^64 := by
  intro p dest
  obtain ⟨code,fit,field,s,h,req⟩ := c.installed.1 r mem
  refine ⟨code,?_,s,by simpa using h,req,?_⟩
  · rw [show number b p 4 = _ from field]
    exact displacement fit bias
  · intro scope ok schedule pm
    exact ((apply_sound ok bias pm).1 _ req).2

/-- The vtable or source location is rebased exactly once, even if
the loader processes its RELATIVE request after the symbol requests. -/
theorem relocatedPointer (c : Certificate x b) {p : LocalPointer} (mem : p ∈ x.fixups.locals)
    (bias : Nat) :
    let site := addr x.layout.spots p.source + p.offset
    let value := p.value x.layout.spots
    rebaseRequest c.obj site value ∈ c.obj.rs ∧
    ∀ scope, applies scope c.obj.mem c.obj.rs →
      ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
        (schedule.map Op.site).count site = 1 ∧
        peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) site = (bias+value) % 2^64 := by
  have req := c.installed.2.1 p mem
  exact ⟨req,fun _ ok _ pm => rebaseApplied req ok bias pm⟩

open LinkObjects.Unwind

/-- The indirect CIE pointer reaches the location of the expected
personality relocation for every load bias. -/
theorem personality (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) (ext : e.language ≠ .staticRust) (bias : Nat) :
    rip (bias+(e.cie+19)) (number b (e.cie+19) 4) = bias+e.slot ∧
    e.language.library ∈ c.obj.dir.needed ∧
    ∃ (i : Nat) (s : Relr.Dynamic.Symbol), c.obj.raw[i]? = some ⟨e.language.personality,0x12,0,0,0⟩ ∧
      c.obj.vers.entries[i]? = some e.language.version ∧
      c.obj.symbols[i]? = some s ∧ (Exceptions.relas c.obj)[e.ordinal]? = some ⟨e.slot,.absolute s 0⟩ := by
  obtain ⟨_,fit,field,binding,_⟩ := c.exceptions e has
  rw [Exceptions.HandlerBinding,ite_eq_right ext] at binding
  obtain ⟨lib,i,_,sym,ver,present,req⟩ := binding
  obtain ⟨s,eq⟩ := Option.isSome_iff_exists.mp present
  rw [field]
  exact ⟨displacement fit bias,lib,i,s,sym,ver,eq,by simpa [eq] using req⟩

/-- A lookup anywhere inside the rebased function finds the same FDE
whose LSDA field leads to the original call-site and action bytes.
The CFA program following that field is also unchanged. -/
theorem exceptionTable (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) {r : Exceptions.Placed} (member : r ∈ e.records)
    (bias pc : Nat) (inside : Contains ⟨bias+r.row.span.start,r.row.span.size⟩ pc) :
    (∃ t, output b true true = .ok t ∧ search t.index (pc-bias) = some r.row) ∧
    rip (bias+(r.row.fde+17)) (number b (r.row.fde+17) 4) = bias+r.lsda ∧
    Relr.Store.read (bytes b) r.lsda r.payload.length = r.payload ∧
    Relr.Store.read (bytes b) (r.row.fde+21) r.instructions.length = r.instructions := by
  obtain ⟨nonempty,_,_,_,rows⟩ := c.exceptions e has
  obtain ⟨inFile,fit,field,data,code,_⟩ := rows r member
  obtain ⟨t,read,ok,_⟩ := FrameIndex.lookup c.frames nonempty
  rw [field]
  refine ⟨⟨t,read,(ok.index_exact _ _).mpr ⟨?_,?_⟩⟩,displacement fit bias,data,code⟩
  · simpa [Exceptions.physical,read,Except.toOption] using inFile
  · simp only [Contains] at inside ⊢
    omega

/-- Follow the PC search, physical FDE backlink, CIE indirection and
the matching absolute relocation, even when several languages have
identically encoded CIEs. Every valid schedule installs this handler. -/
theorem dispatch (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) (ext : e.language ≠ .staticRust) {r : Exceptions.Placed} (member : r ∈ e.records)
    (bias pc : Nat) (inside : Contains ⟨bias+r.row.span.start,r.row.span.size⟩ pc) :
    (∃ t, output b true true = .ok t ∧ search t.index (pc-bias) = some r.row) ∧
    bias+r.row.fde+4 - number b (r.row.fde+4) 4 = bias+e.cie ∧
    rip (bias+(e.cie+19)) (number b (e.cie+19) 4) = bias+e.slot ∧
    e.language.library ∈ c.obj.dir.needed ∧
    ∃ (i : Nat) (s : Relr.Dynamic.Symbol), c.obj.raw[i]? = some ⟨e.language.personality,0x12,0,0,0⟩ ∧
      c.obj.vers.entries[i]? = some e.language.version ∧ c.obj.symbols[i]? = some s ∧
      Relr.Dynamic.Request.mk e.slot (.absolute s 0) ∈ c.obj.rs ∧
      ∀ scope, applies scope c.obj.mem c.obj.rs →
        ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
          ∃ v, ResolvedWith false scope s v ∧
            peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) e.slot = v % 2^64 := by
  obtain ⟨hit,_⟩ := exceptionTable c has member bias pc inside
  obtain ⟨_,_,_,_,rows⟩ := c.exceptions e has
  obtain ⟨_,_,_,_,_,_,back,_⟩ := rows r member
  obtain ⟨ptr,lib,i,s,sym,ver,slot,rel⟩ := personality c has ext bias
  have req := (List.mem_filter.mp (List.mem_of_getElem? rel)).1
  refine ⟨hit,by omega,ptr,lib,i,s,sym,ver,slot,req,?_⟩
  intro scope ok schedule pm
  exact ((apply_sound ok bias pm).1 _ req).2

/-- For a statically linked Rust runtime there is no dynamic lookup
of the personality. Every valid loader schedule reaches the executable
definition at its rebased address via this FDE and CIE. -/
theorem staticDispatch (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) (localRust : e.language = .staticRust)
    {r : Exceptions.Placed} (member : r ∈ e.records) (bias pc : Nat)
    (inside : Contains ⟨bias+r.row.span.start,r.row.span.size⟩ pc) :
    (∃ t, output b true true = .ok t ∧ search t.index (pc-bias) = some r.row) ∧
    bias+r.row.fde+4 - number b (r.row.fde+4) 4 = bias+e.cie ∧
    rip (bias+(e.cie+19)) (number b (e.cie+19) 4) = bias+e.slot ∧
    ∃ s ∈ c.obj.raw, s.name = RustStd.personality ∧ s.info = 0x12 ∧ s.visibility = 0 ∧
      0 < s.shndx ∧ s.shndx < 0xff00 ∧
      (∃ p ∈ c.obj.dir.ss.indexed, Relr.Mapping.hit s.value p.2 ∧
        (number c.obj.src.bytes (number c.obj.src.bytes 32 8+p.1*56+4) 4).testBit 0) ∧
      ∀ scope, applies scope c.obj.mem c.obj.rs →
        ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
          (schedule.map Op.site).count e.slot = 1 ∧
          peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) e.slot = (bias+s.value) % 2^64 := by
  obtain ⟨hit,_⟩ := exceptionTable c has member bias pc inside
  obtain ⟨_,fit,field,binding,rows⟩ := c.exceptions e has
  obtain ⟨_,_,_,_,_,_,back,_⟩ := rows r member
  rw [Exceptions.HandlerBinding,ite_eq_left localRust] at binding
  obtain ⟨s,mem,name,info,vis,lo,hi,req,exec⟩ := binding
  rw [field]
  exact ⟨hit,by omega,displacement fit bias,s,mem,name,info,vis,lo,hi,exec,
    fun _ valid _ perm => rebaseApplied req valid bias perm⟩

/-- A positive type filter counts backwards in four-byte units from
the LSDA end. Follow the physical signed displacement to the RTTI
slot. Under any valid relocation schedule this slot receives the
selected object address from the supplied symbol scope. -/
theorem catchType (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) {r : Exceptions.Placed} (member : r ∈ e.records)
    {t : Exceptions.TypeEntry} (typed : t ∈ r.types) (ext : Cxx.imported t.name) (bias : Nat) :
    let p := r.typeField t
    0 < t.index ∧ r.lsda ≤ p ∧ p+4*t.index = r.lsda+r.payload.length ∧
    number b p 4 ≠ 0 ∧ rip (bias+p) (number b p 4) = bias+t.slot ∧
    Cxx.stdlib ∈ c.obj.dir.needed ∧
    ∃ i, i = (c.obj.raw.map DynSym.name).idxOf t.name ∧
      c.obj.raw[i]? = some ⟨t.name,0x11,0,0,0⟩ ∧
      c.obj.vers.entries[i]? = some (some ⟨Cxx.typeVersion t.name,false,some Cxx.stdlib⟩) ∧
      ∃ s, c.obj.symbols[i]? = some s ∧ Relr.Dynamic.Request.mk t.slot (.absolute s 0) ∈ c.obj.rs ∧
      ∀ scope, applies scope c.obj.mem c.obj.rs →
        ∀ schedule, List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower) →
          ∃ v, ResolvedWith false scope s v ∧
            peek 8 (relocate scope c.obj.mem c.obj.rs bias schedule) t.slot = v % 2^64 := by
  obtain ⟨_,_,_,_,rows⟩ := c.exceptions e has
  obtain ⟨_,_,_,_,_,types,_⟩ := rows r member
  obtain ⟨pos,fit,reach,field,nz,installed⟩ := types t typed
  rw [ite_eq_left ext] at installed
  obtain ⟨lib,i,_,idx,raw,ver,s,ref,req⟩ := installed
  refine ⟨pos,?_,?_,nz,?_,lib,i,idx,raw,ver,s,by simpa using ref,req,?_⟩
  · exact Nat.le_add_right _ _
  · unfold Exceptions.Placed.typeField
    omega
  · rw [field]
    exact displacement reach bias
  · intro scope ok schedule pm
    exact ((apply_sound ok bias pm).1 _ req).2

/-- If the thrower's indirect operand names the type selected by a
handler, both indirections receive the very same RTTI pointer. The
loader can process their GLOB_DAT and absolute requests in either order. -/
theorem typeAgreement (c : Certificate x b) {e : Exceptions.Expected}
    (has : e ∈ x.exceptions) {r : Exceptions.Placed} (member : r ∈ e.records)
    {t : Exceptions.TypeEntry} (typed : t ∈ r.types) (ext : Cxx.imported t.name)
    {a : Access} (mem : a ∈ x.fixups.indirect)
    (same : a.sym = (c.obj.raw.map DynSym.name).idxOf t.name)
    (bias : Nat) {scope} (ok : applies scope c.obj.mem c.obj.rs)
    {schedule} (pm : List.Perm schedule (c.obj.rs.map Relr.Dynamic.Request.lower)) :
    let p := addr x.layout.spots ".text" + a.offset
    let got := x.fixups.target x.layout.spots a
    let image := relocate scope c.obj.mem c.obj.rs bias schedule
    rip (bias+(p+a.operand.width)) (number b p 4) = bias+got ∧
    rip (bias+r.typeField t) (number b (r.typeField t) 4) = bias+t.slot ∧
    peek 8 image got = peek 8 image t.slot := by
  obtain ⟨_,code,s,access,_,read⟩ := indirectAccess c mem bias
  obtain ⟨_,_,_,_,edge,_,i,idx,_,_,s',handler,_,load⟩ := catchType c has member typed ext bias
  rw [same,← idx] at access
  have eq := Option.some.inj (access.symm.trans handler)
  subst s'
  obtain ⟨v,hv,h⟩ := read _ ok _ pm
  obtain ⟨w,hw,k⟩ := load _ ok _ pm
  rw [← resolveWith_iff] at hv hw
  have value := Option.some.inj (hv.symm.trans hw)
  exact ⟨code,edge,h.trans (value ▸ k.symm)⟩

end LinkReference.Dynamic.Libc
