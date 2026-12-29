import DriverOpenStaticRead
import DriverPositiveExampleCommand

/-! Case.edges checks linker-defined names. The two text and two data
contributions exhaust nonempty storage in this command. Their LOAD ends
suffice even when the linker leaves padding between contributions. -/
namespace LinkReference.Equivalence.DriverImageEdges
open SystemLink SystemLink.Meaning DriverPositiveExample Relr.Mapping
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

structure Placement where
  places : SystemLink.Meaning.Places
  startup : Nat
  caller : Nat
  provider : Nat
  text : Relr.Mapping.Segment
  data : Relr.Mapping.Segment

def Placement.offset (l : Placement) := translate l.text (l.caller+3)

noncomputable def placed (l : Placement) (f : File) : Case :=
  ⟨PC.program.grown [],l.places,f⟩

/-- A boundary may be absent. A returned value must be justified by
the corresponding segment, including both aliases for the ELF base. -/
inductive Origin (l : Placement) (b : ByteArray) : String → Nat → Prop where
  | code {n a} (name : n = "_etext" ∨ n = "etext" ∨ n = "__etext")
      (endText : l.text.vaddr+l.text.filesz ≤ a) : Origin l b n a
  | split {n a} (name : n = "_edata" ∨ n = "edata" ∨ n = "__bss_start")
      (endData : l.data.vaddr+l.data.filesz ≤ a) : Origin l b n a
  | last {n a} (name : n = "_end" ∨ n = "end")
      (endText : l.text.vaddr+l.text.filesz ≤ a)
      (endData : l.data.vaddr+l.data.filesz ≤ a) : Origin l b n a
  | header {n} (name : n = "__ehdr_start" ∨ n = "__executable_start")
      (s : Relr.Mapping.Segment) (row : s ∈ segments b) (load : s.kind = 1) (zero : s.offset = 0)
      (room : Relr.Elf.number b 32 8 + 56 * Relr.Elf.number b 56 2 ≤ s.filesz) :
      Origin l b n s.vaddr
  | got (a) : Origin l b "_GLOBAL_OFFSET_TABLE_" a
  | dynamic : Origin l b "_DYNAMIC" 0
  | first (paired : l.places.edge["__rela_iplt_end"]? = some l.startup) :
      Origin l b "__rela_iplt_start" l.startup
  | stop (paired : l.places.edge["__rela_iplt_start"]? = some l.startup) :
      Origin l b "__rela_iplt_end" l.startup

structure Coordinates (l : Placement) (b : ByteArray) : Prop where
  headers : DriverOpenStatic.Headers b
  empty : l.places.startup = some (l.startup,l.startup)
  source : l.places.base[(0,1)]? = some l.caller
  target : l.places.base[(1,1)]? = some l.provider
  textRow : l.text ∈ segments b
  textLoad : l.text.kind = 1
  low : l.text.vaddr ≤ l.caller
  high : l.caller+8 ≤ l.text.vaddr+l.text.filesz
  providerLow : l.text.vaddr ≤ l.provider
  providerHigh : l.provider+1 ≤ l.text.vaddr+l.text.filesz
  dataRow : l.data ∈ segments b
  dataLoad : l.data.kind = 1
  bytes : ∀ s ∈ [(0,3),(1,2)], ∀ a, l.places.base[s]? = some a →
    l.data.vaddr ≤ a ∧ a+1 ≤ l.data.vaddr+l.data.filesz

structure Located (l : Placement) (b : ByteArray) : Prop extends Coordinates l b where
  symbols : ∀ n a, l.places.edge[n]? = some a → Origin l b n a

variable {l : Placement} {b : ByteArray} {f : File}

/-- For a projection that records only globals whose owner is the linker,
the pilot needs no bounds on synthetic names. Evaluate owner tags only,
without computing any output addresses or assuming an empty edge map. -/
theorem Coordinates.ofOwners (h : Coordinates l b)
    (owners : ∀ n a, l.places.edge[n]? = some a →
      ∃ g ∈ PC.program.link.source.globals.toList, g.name = n ∧ ∃ moves, g.owner = .layout moves) :
    Located l b := by
  refine ⟨h,?_⟩
  intro n a value
  obtain ⟨g,mem,_,moves,owner⟩ := owners n a value
  have none_ : (PC.program.link.source.globals.toList.filter fun x =>
      x.owner matches .layout _) = [] := by kernel_rfl
  have bad : g ∈ PC.program.link.source.globals.toList.filter (fun x => x.owner matches .layout _) :=
    List.mem_filter.mpr
      ⟨mem,by rw [owner]⟩
  rw [none_] at bad
  contradiction

theorem Located.view (h : Located l b) (opened : File.open b l.places.startup = .ok f) :
    f.bytes = b ∧ DriverOpenStatic.EmptyView b f.view := by
  obtain ⟨g,read,info⟩ := h.headers.opened l.startup
  rw [h.empty,read] at opened
  cases opened
  exact info

noncomputable abbrev pilot := PC.program.grown []

noncomputable def key (i : Nat) := (pilot.atoms[i]!.file,pilot.atoms[i]!.data.index)

-- Closed form of Case.data for kernel evaluation independent of placement.
noncomputable def part (i : Nat) : SystemLink.Contribution :=
  let a := pilot.atoms[i]!
  if !a.data.code then a.data else
    let d := pilot.link.source.files[a.file]!.sections[a.data.index]!
    if d.size == a.data.size && d.name == a.data.name then d else a.data

private theorem storage (h : Located l b) {i a : Nat} (m : (i,a) ∈ (placed l f).present)
    (nz : ((placed l f).data i).size ≠ 0) :
    let d := (placed l f).data i
    (d.code = true ∧ d.writes = false ∧ a+d.size ≤ l.text.vaddr+l.text.filesz) ∨
    (d.code = false ∧ d.zero = false ∧ a+d.size ≤ l.data.vaddr+l.data.filesz) := by
  change (part i).size ≠ 0 at nz
  change ((part i).code = true ∧ (part i).writes = false ∧ a+(part i).size ≤ l.text.vaddr+l.text.filesz) ∨
    ((part i).code = false ∧ (part i).zero = false ∧ a+(part i).size ≤ l.data.vaddr+l.data.filesz)
  have len : pilot.atoms.size = 6 := by kernel_rfl
  obtain ⟨j,mem,hit⟩ := List.mem_filterMap.mp m
  obtain ⟨addr,found,eq⟩ := Option.map_eq_some_iff.mp hit
  have lt := List.mem_range.mp mem
  change j < pilot.atoms.size at lt
  rw [len] at lt
  obtain ⟨ei,ea⟩ := Prod.mk.inj eq
  subst i a
  have cases_ : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  change l.places.base[key j]? = some addr at found
  rcases cases_ with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show key 0 = (0,1) by kernel_rfl] at found
    rw [show (part 0).size = 8 by kernel_rfl]
    have e : l.places.base[(0,1)]? = some addr := found
    rw [h.source] at e
    cases e
    exact .inl ⟨by kernel_rfl,by kernel_rfl,h.high⟩
  · rw [show key 1 = (0,3) by kernel_rfl] at found
    rw [show (part 1).size = 1 by kernel_rfl]
    exact .inr ⟨by kernel_rfl,by kernel_rfl,(h.bytes (0,3) (by simp) addr found).2⟩
  · exact (nz (by kernel_rfl)).elim
  · rw [show key 3 = (1,1) by kernel_rfl] at found
    rw [show (part 3).size = 1 by kernel_rfl]
    have e : l.places.base[(1,1)]? = some addr := found
    rw [h.target] at e
    cases e
    exact .inl ⟨by kernel_rfl,by kernel_rfl,h.providerHigh⟩
  · rw [show key 4 = (1,2) by kernel_rfl] at found
    rw [show (part 4).size = 1 by kernel_rfl]
    exact .inr ⟨by kernel_rfl,by kernel_rfl,(h.bytes (1,2) (by simp) addr found).2⟩
  · exact (nz (by kernel_rfl)).elim

private def bounds (c : Case) (a : Nat) (before after : SystemLink.Contribution → Bool) :=
  c.present.all fun (i,base) =>
    let d := c.data i
    d.size == 0 || !Case.whole d || (!before d || base+d.size ≤ a) && (!after d || a ≤ base)

private theorem byteBounds (h : Located l b) (f : File) (a : Nat) :
    let c := placed l f
    (l.text.vaddr+l.text.filesz ≤ a → bounds c a (·.code) (fun _ => false) = true) ∧
    (l.data.vaddr+l.data.filesz ≤ a →
      bounds c a (fun d => d.writes && !d.zero && !d.tls && d.flags &&& 0x10000000 == 0)
        (fun d => d.writes && d.zero && !d.tls && outputName d.name == ".bss") = true) ∧
    (l.text.vaddr+l.text.filesz ≤ a → l.data.vaddr+l.data.filesz ≤ a →
      bounds c a (fun d => !(d.zero && d.tls)) (fun _ => false) = true) := by
  refine ⟨fun text => ?_,fun data => ?_,fun text data => ?_⟩
  all_goals
    apply List.all_eq_true.mpr
    rintro ⟨i,base⟩ m
    by_cases nz : ((placed l f).data i).size = 0
    · simp [nz]
    rcases storage h m nz with ⟨code,writes,le⟩ | ⟨code,zero,le⟩
  · simp [Nat.le_trans le text]
  · simp [code]
  · simp [writes]
  · simp [zero,Nat.le_trans le data]
  · simp [Nat.le_trans le text]
  · simp [Nat.le_trans le data]

theorem Located.edges (h : Located l b) (opened : File.open b l.places.startup = .ok f) :
    (placed l f).edges = true := by
  let c := placed l f
  obtain ⟨bytes,_,segs,tags,_⟩ := h.view opened
  have same : c.bytes = b := bytes
  have quiet : c.view.tags = [] := tags
  have empty : c.places.startup = some (l.startup,l.startup) := h.empty
  unfold Case.edges
  apply List.all_eq_true.mpr
  rintro ⟨n,a⟩ m
  have checks := byteBounds h f a
  cases h.symbols n a (Std.HashMap.mem_toList_iff_getElem?_eq_some.mp m) with
  | code name hi => rcases name with rfl|rfl|rfl <;> exact checks.1 hi
  | split name hi => rcases name with rfl|rfl|rfl <;> exact checks.2.1 hi
  | last name text data => rcases name with rfl|rfl <;> exact checks.2.2 text data
  | header name s row load zero room =>
    have start := (of_decide_eq_true h.headers.bounded).2.2.1
    have positive := (of_decide_eq_true h.headers.bounded).2.2.2.2.1
    have mem : s ∈ c.view.segments := segs.symm ▸ row
    have head : c.near s.vaddr 64 = some 0 := by
      apply (certified_iff f.read.layout).mpr
      exact ⟨s,mem,load,Nat.le_refl _,by omega,by omega,by simp [translate,zero]⟩
    have table : c.near (s.vaddr+Relr.Elf.number b 32 8) (56*Relr.Elf.number b 56 2) =
        some (Relr.Elf.number b 32 8) := by
      apply (certified_iff f.read.layout).mpr
      exact ⟨s,mem,load,by omega,by omega,by omega,by simp [translate,zero]⟩
    have ok : (c.near s.vaddr 64 == some 0 && c.near (s.vaddr+Relr.Elf.number c.bytes 32 8)
        (56*Relr.Elf.number c.bytes 56 2) == some (Relr.Elf.number c.bytes 32 8)) = true := by
      rw [same,head,table]; simp
    rcases name with rfl|rfl <;> exact ok
  | got => change (c.view.tags.lookup 3).all _ = true; rw [quiet]; rfl
  | dynamic =>
    change (if c.view.tags.isEmpty then (0 : Nat) == 0 else _) = true
    rw [quiet]; rfl
  | first paired =>
    change (l.places.edge["__rela_iplt_end"]?).any _ = true
    rw [paired,Option.any_some]
    apply Bool.or_eq_true_iff.mpr
    left
    change c.places.startup.any _ = true
    rw [empty]; simp
  | stop paired =>
    change (l.places.edge["__rela_iplt_start"]?).any _ = true
    rw [paired,Option.any_some]
    apply Bool.or_eq_true_iff.mpr
    left
    change c.places.startup.any _ = true
    rw [empty]; simp

#print axioms Coordinates.ofOwners
#print axioms Located.edges
end LinkReference.Equivalence.DriverImageEdges
