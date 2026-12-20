import IndexedList
import DynKernelGroup
import DynUnifiedAlloc
import DynRuntimeTls

/-! Derive the contents of mixed runtime frames from checked ELF groups.
Instantiate one dynamic descriptor group, leave the other relocation cells
in their original order, and initialize TLS from post-relocation memory. -/
namespace Relr.Dynamic.Unified.Physical

open Store Elf Mapping
variable {W : Type}

/-- An external service supplies a target for an unresolved lazy import.
The existing jump stub and relocation site are preserved. -/
def expand (p : Dtv.RuntimePlan) (host : Option (Nat × Nat)) (c : Runtime.Cell) :
    List Runtime.Cell :=
  if c.site = p.site+16 then p.cells.drop 2 else
    match c.action, host with
    | .jump stub none, some (site,addr) =>
      if site = c.site then [⟨c.site,.jump stub (some ⟨.direct addr,0⟩)⟩] else [c]
    | _, _ => [c]

structure Input (W : Type) where
  cfg : Runtime.Config
  root : Mixed.Image
  files : List Mixed.Image
  group : Runtime.Group cfg root files
  owner : NameBytes
  row : Nat
  arg : Nat
  generation : Nat
  host : Option (Nat × Nat)
  calls : Concurrent.GroupConfig W
  initial : W

namespace Input
variable (s : Input W)

def position (r : Table) := r.offset + 24*s.row

def plan (b : Tls.Block) (x : Dtv.Group) :=
  Dtv.RuntimePlan.lower x s.root.src.bias b.id s.cfg.descriptor s.arg s.generation

def cells (b : Tls.Block) (x : Dtv.Group) :=
  s.group.batches.flatten.flatMap (expand (s.plan b x) s.host)

def eligible (b : Tls.Block) (x : Dtv.Group) :=
  let p := s.plan b x
  let old := Runtime.Cell.mk (p.site+16) (.data (Runtime.word s.cfg.descriptor ++
    Runtime.word (Tls.tpoff b x.sym.value x.addend)))
  [Dtv.RuntimePlan.slot p.site p.modid,Dtv.RuntimePlan.slot (p.site+8) p.offset,old].all
    (fun c => decide (c ∈ s.group.batches.flatten)) && p.offset < b.init.length &&
    p.modid > 0 && p.entry > 0 && p.arg > 0 && p.arg%8 == 0 &&
    p.cells.all (fun c => decide (c ∈ s.cells b x)) &&
    decide (p.modid < 2^64 ∧ p.offset < 2^64 ∧ p.entry < 2^64 ∧ p.arg < 2^64 ∧
      p.generation < 2^64)

def alignment (o : Mixed.Image) (i : Nat) :=
  max 1 (number o.src.bytes (number o.src.bytes 32 8+i*56+48) 8)

end Input

structure Bundle (W : Type) where
  input : Input W
  dep : Mixed.Image
  index : Nat
  seg : Segment
  rela : Table
  block : Tls.Block
  group : Dtv.Group
  ref : Runtime.Entry
  winner : Runtime.Entry
  source : dep ∈ input.group.os
  name : dep.dir.soname = input.owner
  segment : dep.dir.ss[index]? = some seg
  layout : seg.kind = 7 ∧ seg.filesz ≤ seg.memsz ∧
    seg.memsz = block.init.length ∧ seg.vaddr % Input.alignment dep index = 0
  moduleId : input.group.tlsRows.reduceOption.lookup input.owner = some block
  tableAt : table input.root.src.bytes input.root.dir.ss input.root.dir.ts 7 8 9 24 = .ok (some rela)
  enough : (input.row+3)*24 ≤ rela.size
  decoded : Dtv.decode input.root.src.bytes input.root.raw dep.raw (input.position rela) = some group
  atIndex : Runtime.atIndex input.root (number input.root.src.bytes (input.position rela+12) 4) =
    some ref
  binding : Runtime.choose input.cfg.dynamicWeak (Runtime.entries input.group.os) ref.sym =
    .ok (some winner)
  symbol : winner.raw = group.sym ∧ winner.sym.owner = input.owner ∧ group.sym.info%16 = 6
  original : input.eligible block group
  safe : Runtime.valid (input.cells block group)
  mapped : Kernel.accept input.group.os

private def expect (p : Prop) [Decidable p] : Option (PLift p) :=
  if h : p then some ⟨h⟩ else none

private def record {α : Type} (x : Option α) : Option {y : α // x = some y} :=
  match x with
  | some y => some ⟨y,rfl⟩
  | none => none

private def checked {α : Type} (x : Except String (Option α)) :
    Option {y : α // x = .ok (some y)} :=
  match x with
  | .ok (some y) => some ⟨y,rfl⟩
  | _ => none

private structure Provider (s : Input W) where
  o : Mixed.Image
  i : Nat
  seg : Segment
  b : Tls.Block
  source : o ∈ s.group.os
  name : o.dir.soname = s.owner
  segment : o.dir.ss[i]? = some seg
  layout : seg.kind = 7 ∧ seg.filesz ≤ seg.memsz ∧
    seg.memsz = b.init.length ∧ seg.vaddr % Input.alignment o i = 0
  moduleId : s.group.tlsRows.reduceOption.lookup s.owner = some b

private def provider (s : Input W) : Option (Provider s) := do
  let o ← record (s.group.os.find? (fun o => o.dir.soname == s.owner))
  let seg ← record (o.val.dir.ss.indexed.find? (fun pair => pair.2.kind == 7))
  let b ← record (s.group.tlsRows.reduceOption.lookup s.owner)
  let layout ← expect (seg.val.2.kind = 7 ∧ seg.val.2.filesz ≤ seg.val.2.memsz ∧
    seg.val.2.memsz = b.val.init.length ∧ seg.val.2.vaddr % Input.alignment o.val seg.val.1 = 0)
  return ⟨o.val,seg.val.1,seg.val.2,b.val,
    List.mem_of_find?_eq_some o.property,by simpa using List.find?_some o.property,
    List.mem_indexed_iff_getElem?.mp (List.mem_of_find?_eq_some seg.property),layout.down,b.property⟩

private structure Binding (s : Input W) (o : Mixed.Image) where
  r : Table
  x : Dtv.Group
  ref : Runtime.Entry
  winner : Runtime.Entry
  tableAt : table s.root.src.bytes s.root.dir.ss s.root.dir.ts 7 8 9 24 = .ok (some r)
  enough : (s.row+3)*24 ≤ r.size
  decoded : Dtv.decode s.root.src.bytes s.root.raw o.raw (s.position r) = some x
  atIndex : Runtime.atIndex s.root (number s.root.src.bytes (s.position r+12) 4) = some ref
  binding : Runtime.choose s.cfg.dynamicWeak (Runtime.entries s.group.os) ref.sym = .ok (some winner)
  symbol : winner.raw = x.sym ∧ winner.sym.owner = s.owner ∧ x.sym.info%16 = 6

private def binding (s : Input W) (o : Mixed.Image) : Option (Binding s o) := do
  let r ← checked (table s.root.src.bytes s.root.dir.ss s.root.dir.ts 7 8 9 24)
  let enough ← expect ((s.row+3)*24 ≤ r.val.size)
  let x ← record (Dtv.decode s.root.src.bytes s.root.raw o.raw (s.position r.val))
  let ref ← record (Runtime.atIndex s.root (number s.root.src.bytes (s.position r.val+12) 4))
  let winner ← checked (Runtime.choose s.cfg.dynamicWeak (Runtime.entries s.group.os) ref.val.sym)
  let sym ← expect (winner.val.raw = x.val.sym ∧ winner.val.sym.owner = s.owner ∧ x.val.sym.info%16 = 6)
  return ⟨r.val,x.val,ref.val,winner.val,r.property,enough.down,x.property,ref.property,
    winner.property,sym.down⟩

/-- Recover all inputs used by this specialization from the checked group. -/
def build (s : Input W) : Option (Bundle W) := do
  let o ← provider s
  let x ← binding s o.o
  let eligible ← expect (s.eligible o.b x.x)
  let safe ← expect (Runtime.valid (s.cells o.b x.x))
  let mapped ← expect (Kernel.accept s.group.os)
  return ⟨s,o.o,o.i,o.seg,x.r,o.b,x.x,x.ref,x.winner,o.source,o.name,o.segment,o.layout,o.moduleId,
    x.tableAt,x.enough,x.decoded,x.atIndex,x.binding,x.symbol,eligible.down,safe.down,mapped.down⟩

namespace Bundle
variable (b : Bundle W)

def plan := b.input.plan b.block b.group
def cells := b.input.cells b.block b.group
def post (m : File) := Runtime.loaded m b.cells []

def package : Package W :=
  let m := Runtime.mapped b.input.group.os
  let bytes := Runtime.postTemplate (b.post m) b.dep.src.bias b.seg
  ⟨b.input.owner,⟨b.input.generation,Input.alignment b.dep b.index,bytes⟩,
    b.input.initial,b.input.calls,m,b.cells,b.safe⟩

theorem cover {f : Frame W} (h : f.pkg = b.package) : f.covers b.plan := by
  have e := b.original
  simp only [Input.eligible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at e
  rw [Frame.covers,h]
  exact ⟨rfl,e.2,fun {_} hx => e.1.2 _ hx⟩

theorem selected :
    b.winner ∈ Runtime.entries b.input.group.os ∧
    SelectedWith b.input.cfg.dynamicWeak ((Runtime.entries b.input.group.os).map Runtime.Entry.sym)
      b.ref.sym b.winner.sym ∧
    b.group.sym ∈ b.dep.raw ∧ b.group.sym.name = b.group.ref.name ∧
    ∃ idx, b.input.root.raw[idx]? = some b.group.ref ∧
      Tls.row b.input.root.src.bytes (b.input.position b.rela) b.group.site idx 16 0 ∧
      Tls.row b.input.root.src.bytes (b.input.position b.rela+24) (b.group.site+8) idx 17 b.group.addend ∧
      Tls.row b.input.root.src.bytes (b.input.position b.rela+48) (b.group.site+16) idx 36 b.group.addend := by
  obtain ⟨found,sel⟩ := Runtime.chosen b.binding
  obtain ⟨sym,name,_,_,_,rows⟩ := Dtv.decoded b.decoded
  exact ⟨found,sel,sym,name,rows⟩

theorem complete (o : Mixed.Image) (ho : o ∈ b.input.group.os) :
    ∃ rs cs, Runtime.records o = .ok rs ∧ cs ∈ b.input.group.batches ∧ cs.length = rs.length ∧
      ∀ (i : Nat) r, rs[i]? = some r → ∃ c, cs[i]? = some c ∧
        Runtime.lower b.input.cfg b.input.group.os b.input.group.tlsRows.reduceOption o r =
          .ok c.action ∧ c.site = o.src.bias + r.offset ∧
        expand b.plan b.input.host c ⊆ b.package.cells := by
  obtain ⟨rs,cs,h,m,len,all⟩ := Runtime.complete b.input.group o ho
  refine ⟨rs,cs,h,m,len,fun i r hr => ?_⟩
  obtain ⟨c,hc,act,atSite,_⟩ := all i r hr
  have mem := List.mem_flatten.mpr ⟨cs,m,List.mem_iff_getElem?.mpr ⟨i,hc⟩⟩
  exact ⟨c,hc,act,atSite,fun {_} hm => List.mem_flatMap.mpr ⟨c,mem,hm⟩⟩

theorem mapping (m : Kernel.Space) {xs : List Kernel.Region}
    (pm : xs.Perm (Kernel.plan b.input.group.os)) :
    b.package.mapped = Kernel.project b.input.group.os xs m ∧
    b.package.tls.data.length = b.seg.memsz ∧
    ∀ i < b.seg.memsz, b.package.tls.data[i]? =
      some (if i < b.seg.filesz then (b.post (Kernel.project b.input.group.os xs m))
        (b.dep.src.bias+b.seg.vaddr+i) else 0) := by
  obtain ⟨ok,sep⟩ := Kernel.accepted b.mapped
  rw [Kernel.memory_eq m ok sep pm]
  exact ⟨rfl,Runtime.post_size _ _ _ b.layout.2.1,fun i hi => Runtime.post_byte _ _ _ i hi⟩

end Bundle

/-- Every mount must be sourced from an ELF bundle. Calls, writes and
lifecycle operations stay in the same event language as the general model. -/
def Certified (xs : List (Op W × Nat)) : Prop :=
  ∀ i pkg raw, (.mount i pkg,raw) ∈ xs → ∃ b : Bundle W, b.plan.modid = i ∧ b.package = pkg

def Origin (z : Backed.State W) : Prop :=
  ∀ i f, z.space.mapping i = some f → ∃ b : Bundle W, b.plan.modid = i ∧ b.package = f.pkg

variable {c : Lifetime.Catalog} {z t : Backed.State W} {xs : List (Op W × Nat)}
  {o : Op W × Nat}

private theorem advance (hz : Backed.Invariant c z) (old : Origin z)
    (cert : Certified [o]) (ok : Backed.step c z o = some t) : Origin t := by
  intro i f hf
  obtain ⟨op,raw⟩ := o
  have step : Unified.step c z.toProcess op = some t.toProcess := (Backed.project ok).1
  cases op with
  | control cmd =>
    have settled := (Unified.control step).2.1
    unfold settle at settled
    split at settled
    · exact old i f (((sweep hz.loader.space settled).2.1 i f).mp hf).1
    · exact old i f (by rw [Option.some.inj settled]; exact hf)
  | demand p e =>
    cases access : z.space.address p e with
    | none => simp [Unified.step,access] at step
    | some v =>
      simp [Unified.step,access] at step
      have eq := congrArg (fun y : Process W => y.space.mapping) step
      rw [← show v.mapping = t.space.mapping from eq,(address hz.loader.space access).2.1] at hf
      exact old i f hf
  | mount j pkg =>
    cases hg : Lifetime.retained c z.life.handles pkg.owner with
    | false => simp [Unified.step,hg,guard] at step; cases step
    | true =>
      cases hl : Dtv.load z.space.dtv j pkg.tls with
      | none => simp [Unified.step,hg,guard,Space.mount,hl] at step
      | some w =>
        simp [Unified.step,hg,guard,Space.mount,hl] at step
        have hm : (if i = j then some (Frame.cold pkg) else z.space.mapping i) = some f :=
          (congrArg (fun y : Process W => y.space.mapping i) step).trans hf
        split at hm
        · rename_i eq
          subst j; cases hm
          exact cert i pkg raw (by simp)
        · exact old i f hm
  | fix j gen ev =>
    cases find : z.space.find j gen with
    | none => simp [Unified.step,Space.fixup,find] at step
    | some a =>
      cases pushed : a.push ev with
      | none => simp [Unified.step,Space.fixup,find,pushed] at step
      | some b =>
        simp [Unified.step,Space.fixup,find,pushed] at step
        have hm : (if i = j then some b else z.space.mapping i) = some f :=
          (congrArg (fun y : Process W => y.space.mapping i) step).trans hf
        split at hm
        · rename_i eq
          subst j; cases hm
          obtain ⟨bundle,mid,he⟩ := old i a (by
            unfold Space.find Option.filter at find
            cases hx : z.space.mapping i with
            | none => simp [hx] at find
            | some prev =>
              by_cases b : prev.pkg.tls.generation = gen <;> simp [hx,b] at find
              rw [find])
          exact ⟨bundle,mid,he.trans (Frame.push_exact pushed).1.symm⟩
        · exact old i f hm
  | exit tp =>
    simp [Unified.step] at step
    exact old i f ((congrArg (fun y : Process W => y.space.mapping i) step).trans hf)
  | write j gen tp data =>
    cases found : z.space.find j gen with
    | none => simp [Unified.step,found] at step
    | some a =>
      cases put : Dtv.replace z.space.dtv tp j data with
      | none => simp [Unified.step,found,put] at step
      | some v =>
        simp [Unified.step,found,put] at step
        exact old i f ((congrArg (fun y : Process W => y.space.mapping i) step).trans hf)

private theorem origin (hz : Backed.Invariant c z) (old : Origin z)
    (cert : Certified xs) (ok : Backed.run c z xs = some t) : Origin t := by
  induction xs generalizing z with
  | nil => cases ok; exact old
  | cons y ys ih =>
    cases h : Backed.step c z y with
    | none => simp [Backed.run,h] at ok
    | some u =>
      have head : Certified [y] := fun i pkg raw hm =>
        cert i pkg raw (List.mem_cons.mpr (.inl (List.mem_singleton.mp hm)))
      have tail : Certified ys := fun i pkg raw hm => cert i pkg raw (List.mem_cons_of_mem y hm)
      exact ih (Backed.preserves hz h) (advance hz old head h) tail (by simpa [Backed.run,h] using ok)

/-- Every mounted frame has a physical ELF source. The exact same mapped
bytes arise from any valid order of the VM page events. -/
structure Materialized (c : Lifetime.Catalog) (z : Backed.State W) : Prop where
  invariant : Backed.Invariant c z
  sources : Origin z
  image : ∀ i f, z.space.mapping i = some f → ∃ b : Bundle W,
    b.plan.modid = i ∧ b.package = f.pkg ∧ b.plan.Published (Backed.memory z) ∧
    ∀ m xs, xs.Perm (Kernel.plan b.input.group.os) →
      let vm := Kernel.project b.input.group.os xs m
      f.pkg.mapped = vm ∧
      f.pkg.tls.data = Runtime.postTemplate (b.post vm) b.dep.src.bias b.seg ∧
      Concurrent.Image f.pkg.config b.cells [] (b.post vm) f.pkg.initial f.events f.machine

private theorem materialized (hz : Backed.Invariant c z) (src : Origin z) : Materialized c z := by
  refine ⟨hz,src,?_⟩
  intro i f hf
  obtain ⟨b,mid,pkg⟩ := src i f hf
  refine ⟨b,mid,pkg,Backed.descriptor hz (by rw [mid]; exact hf) (b.cover pkg.symm),?_⟩
  intro m xs pm
  have img := f.image.1
  rw [← pkg] at img
  simp only [← pkg,← (b.mapping m pm).1]
  exact ⟨trivial,rfl,img⟩

theorem history (cert : Certified xs) (ok : Backed.run c (Backed.start W) xs = some t) :
    Observed c (xs.map Prod.fst) t.toProcess ∧ Materialized c t := by
  have h := Backed.history ok
  have initial : Backed.Invariant c (Backed.start W) :=
    (Backed.history (c := c) (xs := []) (t := Backed.start W) rfl).2.1
  exact ⟨h.1,materialized h.2.1
    (origin initial (by simp [Origin,Backed.start,Unified.start]) cert ok)⟩

theorem interleaving (cert : Certified xs) (ok : Backed.run c (Backed.start W) xs = some t) :
    ∀ pre op post, xs = pre ++ op :: post →
      ∃ a b, Backed.run c (Backed.start W) pre = some a ∧ Backed.step c a op = some b ∧
        Backed.run c b post = some t ∧ Materialized c a ∧ Materialized c b ∧
        Effect c a.toProcess b.toProcess op.1 := by
  intro pre op post eq
  obtain ⟨a,b,ha,hb,h,ah,bh,eff⟩ := Backed.interleaving ok pre op post eq
  subst xs
  have prior : Certified pre := fun i pkg raw hm => cert i pkg raw (List.mem_append_left _ hm)
  have head : Certified [op] := fun i pkg raw hm => cert i pkg raw
    (List.mem_append_right _ (List.mem_cons.mpr (.inl (List.mem_singleton.mp hm))))
  have before := (history prior ha).2
  exact ⟨a,b,ha,hb,h,before,materialized bh (advance ah before.sources head hb),eff⟩

/-- At a cold access, the allocated block contains the post-relocation
PT_TLS prefix and zero tail for every permutation of the VM schedule. -/
theorem first_read (hz : Materialized c z) {p : Dtv.RuntimePlan} {e : Dtv.RuntimePlan.Demand}
    {raw : Nat} (ok : Backed.step c z (.demand p e,raw) = some t)
    (miss : Dtv.visible z.space.dtv e.tp p.modid = none) :
    ∃ b : Bundle W, b.plan.modid = p.modid ∧ b.plan.generation = p.generation ∧
      ∀ m xs, xs.Perm (Kernel.plan b.input.group.os) →
        Store.read (Backed.memory t) e.base b.seg.memsz =
          Runtime.postTemplate (b.post (Kernel.project b.input.group.os xs m)) b.dep.src.bias b.seg ∧
        Backed.memory t (e.base+p.offset) =
          if p.offset < b.seg.filesz then
            b.post (Kernel.project b.input.group.os xs m) (b.dep.src.bias+b.seg.vaddr+p.offset)
          else 0 := by
  obtain ⟨img,d,x,live,_,_,val,_,_,_,_,vis,data,gd,_⟩ := Backed.miss hz.invariant ok miss
  obtain ⟨_,_,y,visible,_,bound,addr,_,bytes,byte⟩ := Backed.shared_demand hz.invariant ok
  have xy : x = y := Option.some.inj (vis.symm.trans visible)
  subst x
  have base : y.base = e.base := Nat.add_right_cancel (addr.symm.trans (gd.trans (by rw [val])))
  rw [hz.invariant.loader.space.paired] at live
  cases hf : z.space.mapping p.modid with
  | none => simp [hf] at live
  | some f =>
    simp [hf] at live
    obtain ⟨b,mid,pkg,_,image⟩ := hz.image p.modid f hf
    have init : y.data = b.package.tls.data := by rw [pkg,live,data]
    have h := (Backed.project ok).1
    have ac : z.space.address p e = some t.space := by
      cases a : z.space.address p e <;> simp [Unified.step,a] at h
      rw [← h]
    obtain ⟨f',map,covered,_⟩ := (address hz.invariant.loader.space ac).2.2.1
    have ff : f' = f := Option.some.inj (map.symm.trans hf)
    subst f'
    have gen : p.generation = img.generation := covered.1.symm.trans (by rw [live])
    refine ⟨b,mid,by rw [gen,← live,← pkg]; rfl,?_⟩
    intro m xs pm
    obtain ⟨_,length,all⟩ := b.mapping m pm
    rw [base,init,length] at bytes
    rw [base,init] at byte
    rw [init,length] at bound
    exact ⟨bytes.trans (by rw [pkg]; exact (image m xs pm).2.1),
      Option.some.inj (byte.symm.trans (all _ bound))⟩

end Relr.Dynamic.Unified.Physical
