import DynRuntimeElf

/-! Observable effects of COPY reservations and PLT demands. -/
namespace Relr.Dynamic.Runtime
open Mixed Store

variable {cfg : Config} {root : Image} {files : List Image}

private theorem copy_lower {os : List Image} {mods : Modules} {o : Image} {r : Record}
    {act : Action} (kind : r.kind = 5) (ok : lower cfg os mods o r = .ok act) :
    ∃ ref x, atIndex o r.index = some ref ∧
      os.head?.map (fun d => d.dir.soname) = some o.dir.soname ∧
      ref.raw.value = r.offset ∧ x ∈ entries os.tail ∧
      SelectedWith cfg.dynamicWeak ((entries os.tail).map Entry.sym) ref.sym x.sym ∧
      act = .copy x.sym.addr ref.size x.size := by
  unfold lower at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  simp only [kind,show (5 == 8 || 5 == 37) = false from rfl,
    show ([16,17,18,36] : List Nat).contains 5 = false from rfl,Bool.and_false,
    Bool.false_eq_true,if_false,beq_self_eq_true,if_true] at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  split at ok
  · rename_i ref href
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    obtain ⟨_,test,ok⟩ := Dir.bound ok
    obtain ⟨opt,hc,ok⟩ := Dir.bound ok
    cases opt with
    | none => cases ok
    | some x =>
      obtain ⟨_,_,ok⟩ := Dir.bound ok
      cases ok
      have pass : ∀ {b : Bool} {err : String} {u : Unit}, Elf.need b err = .ok u → b := by
        intro b err u h; cases b <;> first | cases h | rfl
        rfl
      have hv := pass test
      simp only [Bool.and_eq_true,beq_iff_eq] at hv
      exact ⟨_,_,href,hv.1.1.1.1,hv.1.1.1.2,(chosen hc).1,(chosen hc).2,rfl⟩
  · cases ok

private theorem size_le (c : Cell) : c.size ≤ reservation c := by
  unfold Cell.size reservation
  cases eq : c.action <;> simp [Cell.size,eq] <;> omega

theorem suffix (g : Group cfg root files) {dst src n k : Nat}
    (cp : Cell.mk dst (.copy src n k) ∈ g.batches.join)
    (h : List Call) (i : Nat) (lo : k ≤ i) (hi : i < n) :
    g.mem h (dst+i) = mapped g.os (dst+i) := by
  apply preserved
  intro d hd
  have nd := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp g.safe).1
  have other := (Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp g.reserved _ cp)).1
  have sep := List.all_eq_true.mp other _ hd
  simp only [reservation,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at sep
  rcases sep with (same|before)|after
  · have eq := uniqueCell nd cp hd same
    subst d
    simp [Cell.size]
    omega
  · omega
  · have bound := size_le d
    unfold reservation at bound
    omega

theorem copy_record (g : Group cfg root files) {o : Image} (ho : o ∈ g.os)
    {rs : List Record} (raw : records o = .ok rs) {r : Record}
    (hr : r ∈ rs) (kind : r.kind = 5) :
    ∃ ref x, atIndex o r.index = some ref ∧
      g.os.head?.map (fun d => d.dir.soname) = some o.dir.soname ∧
      ref.raw.value = r.offset ∧ x ∈ entries g.os.tail ∧
      SelectedWith cfg.dynamicWeak ((entries g.os.tail).map Entry.sym) ref.sym x.sym ∧
      ∀ h i, i < ref.size → g.mem h (o.src.bias+r.offset+i) =
        if i < x.size then relocated (mapped g.os) g.batches.join (x.sym.addr+i)
        else mapped g.os (o.src.bias+r.offset+i) := by
  obtain ⟨_,cs,got,hm,_,each⟩ := complete g o ho
  rw [raw] at got
  cases got
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨⟨site,act⟩,hc,ok,rfl,res⟩ := each j r hj
  obtain ⟨ref,x,h1,h2,h3,h4,h5,ha⟩ := copy_lower kind ok
  simp only at ha
  subst act
  refine ⟨ref,x,h1,h2,h3,h4,h5,?_⟩
  intro h i hi
  split
  · rename_i small
    have readback := res h
    simp only [Cell.size,content] at readback
    have p := congrArg (fun xs => xs[i]?) readback
    simp only [List.getElem?_eq_getElem (show i < (read (g.mem h) (o.src.bias+r.offset)
      (min ref.size x.size)).length by rw [read_length]; omega),List.getElem?_eq_getElem
      (show i < (read (relocated (mapped g.os) g.batches.join) x.sym.addr
      (min ref.size x.size)).length by rw [read_length]; omega),read_at,Option.some.injEq] at p
    exact p
  · exact suffix g (List.mem_join.mpr ⟨cs,hm,List.mem_iff_getElem?.mpr ⟨j,hc⟩⟩) h i (by omega) hi

def route (r : Record) (x : Entry) : Ifunc.Plan :=
  ⟨if x.raw.info % 16 == 10 then .invoke x.sym.addr else .direct x.sym.addr,
    if r.kind == 7 then 0 else r.addend⟩

def delay (cfg : Config) (o : Image) (r : Record) :=
  r.kind == 7 && !Lazy.eager ⟨cfg.policy == .now,cfg.dynamicWeak,true⟩ o.dir.ts

def stub (o : Image) (r : Record) :=
  o.src.bias + Elf.peek 8 (memory o.src o.dir) r.offset

private theorem symbol_lower {os : List Image} {mods : Modules} {o : Image}
    {r : Record} {act : Action} {ref x : Entry}
    (kind : r.kind = 1 ∨ r.kind = 6 ∨ r.kind = 7)
    (index : atIndex o r.index = some ref) (global : ref.sym.bindLocal = false)
    (vis : ref.sym.visibility = 0)
    (found : choose cfg.dynamicWeak (entries os) ref.sym = .ok (some x))
    (ok : lower cfg os mods o r = .ok act) :
    act = if delay cfg o r then .jump (stub o r) (some (route r x))
      else .data (word ((route r x).value cfg.answer (o.src.bias+r.offset))) := by
  have plain : (r.kind == 8 || r.kind == 37) = false := by simp; omega
  have nt : [16,17,18,36].contains r.kind = false := by simp; omega
  have nc : (r.kind == 5) = false := by simp; omega
  unfold lower at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  simp only [plain,nt,nc,Bool.and_false,Bool.false_eq_true,if_false,index,
    global,vis,bne_self_eq_false,Bool.or_self,found] at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨winner,h,ok⟩ := Dir.bound ok
  cases h
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,h,ok⟩ := Dir.bound ok
  cases h
  unfold delay
  split at ok
  · rename_i test
    rw [if_pos test]
    split at ok
    · obtain ⟨_,_,ok⟩ := Dir.bound ok
      cases ok
      rfl
    · cases ok
  · rename_i test
    rw [if_neg test]
    obtain ⟨_,_,ok⟩ := Dir.bound ok
    cases ok
    rfl

def result (cfg : Config) (o : Image) (r : Record) (x : Entry) (h : List Call) :=
  let site := o.src.bias+r.offset
  let f := route r x
  if delay cfg o r then
    match first site (if cfg.policy == .noCache then [] else h) with
    | none => stub o r
    | some e => f.value e.answer site
  else f.value cfg.answer site

/-- The winner supplies the type and resolver address. A marked jump
uses its addend to identify code and never adds it to the target. -/
theorem symbol_record (g : Group cfg root files) {o : Image} (ho : o ∈ g.os)
    {rs : List Record} (raw : records o = .ok rs) {r : Record} (hr : r ∈ rs)
    {ref x : Entry} (kind : r.kind = 1 ∨ r.kind = 6 ∨ r.kind = 7)
    (index : atIndex o r.index = some ref) (global : ref.sym.bindLocal = false)
    (vis : ref.sym.visibility = 0)
    (found : choose cfg.dynamicWeak (entries g.os) ref.sym = .ok (some x)) :
    x ∈ entries g.os ∧ SelectedWith cfg.dynamicWeak ((entries g.os).map Entry.sym) ref.sym x.sym ∧
    ∀ h, read (g.mem h) (o.src.bias+r.offset) 8 = word (result cfg o r x h) := by
  obtain ⟨_,_,got,_,_,each⟩ := complete g o ho
  rw [raw] at got
  cases got
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hr
  obtain ⟨c,_,ok,eq,stored⟩ := each j r hj
  have ha := symbol_lower kind index global vis found ok
  refine ⟨(chosen found).1,(chosen found).2,?_⟩
  intro h
  cases lazy : delay cfg o r
  · simpa only [result,lazy,eq,ha,content,Cell.size,Bool.false_eq_true,if_false,width] using stored h
  · cases hit : first (o.src.bias+r.offset) (if cfg.policy == .noCache then [] else h) <;>
      simpa only [result,lazy,eq,ha,content,Cell.size,if_true,hit] using stored h


/-- Invert a complete row traversal to recover the source of a write. -/
private theorem origin {α β : Type} {f : α → Except String β}
    {xs : List α} {ys : List β} {y : β} (ok : xs.mapM f = .ok ys) (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  obtain ⟨n,hn,rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨len,each⟩ := Dir.mapped ok
  have h : n < xs.length := len ▸ hn
  obtain ⟨z,hz,hf⟩ := each n _ (List.getElem?_eq_getElem h)
  rw [List.getElem?_eq_getElem hn] at hz
  cases hz
  exact ⟨_,List.mem_iff_getElem.mpr ⟨n,h,rfl⟩,hf⟩

open Elf in
def PhysicalRecord (o : Image) (r : Record) : Prop :=
  (∃ t, table o.src.bytes o.dir.ss o.dir.ts 36 35 37 8 = .ok t ∧
    let data := payload o.src.bytes t
    data.length % 8 = 0 ∧ readable none (readWords 8 false (data.length/8) data) ∧
    r.offset ∈ readWire 8 false data ∧ r.kind = 8 ∧ r.index = 0 ∧ r.plt = false ∧
    r.addend = peek 8 (memory o.src o.dir) r.offset) ∨
  ∃ t i, (if r.plt then pltTable o.src o.dir else table o.src.bytes o.dir.ss o.dir.ts 7 8 9 24) =
    .ok (some t) ∧ i < t.size/24 ∧ r = record o.src.bytes (t.offset+24*i) r.plt

open Elf in
private theorem raw_record {o : Image} {rs : List Record} {r : Record}
    (read : records o = .ok rs) (hr : r ∈ rs) : PhysicalRecord o r := by
  unfold records at read
  obtain ⟨packed,hp,read⟩ := Dir.bound read
  obtain ⟨main,hm,read⟩ := Dir.bound read
  obtain ⟨jump,hj,read⟩ := Dir.bound read
  split at read
  · rename_i sites hs
    obtain ⟨_,_,read⟩ := Dir.bound read
    obtain ⟨_,_,read⟩ := Dir.bound read
    cases read
    have direct (flag : Bool) (t : Option Table)
        (ok : (if flag then pltTable o.src o.dir else
          table o.src.bytes o.dir.ss o.dir.ts 7 8 9 24) = .ok t)
        (h : r ∈ recordsAt o.src.bytes t flag) : PhysicalRecord o r := by
      obtain ⟨a,ha,h⟩ := List.mem_bind.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      cases t with
      | none => cases ha
      | some k =>
        simp only [Option.toList_some,List.mem_singleton] at ha
        subst a
        exact .inr ⟨_,_,ok,List.mem_range.mp hi,rfl⟩
    simp only [List.mem_append] at hr
    rcases hr with (h|h)|h
    · obtain ⟨site,hsit,rfl⟩ := List.mem_map.mp h
      rw [incrementalSpec] at hs
      split at hs
      · rename_i valid
        cases hs
        exact .inl ⟨packed,hp,valid.1,valid.2,hsit,rfl,rfl,rfl,rfl⟩
      · cases hs
    · exact direct false main hm h
    · exact direct true jump hj h
  · cases read

/-- Reverse direction of complete. No cell can be introduced without
a reachable image and an actual packed site or ELF64 relocation row. -/
theorem provenance (g : Group cfg root files) {c : Cell} (hc : c ∈ g.batches.join) :
    ∃ o ∈ g.os, Reach (node root) (files.map node) o.dir.soname ∧
    ∃ r, PhysicalRecord o r ∧ c.site = o.src.bias + r.offset ∧
      lower cfg g.os g.tlsRows.reduceOption o r = .ok c.action := by
  obtain ⟨cs,hm,h⟩ := List.mem_join.mp hc
  obtain ⟨o,ho,hb⟩ := origin g.plans hm
  unfold batch at hb
  obtain ⟨_,_,hb⟩ := Dir.bound hb
  obtain ⟨_,raw,hb⟩ := Dir.bound hb
  obtain ⟨r,hr,ok⟩ := origin hb h
  unfold lowerCell at ok
  obtain ⟨a,ha,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨o,ho,((graph g).1.exact _).mp (List.mem_map.mpr ⟨o,ho,rfl⟩),
    r,raw_record raw hr,rfl,ha⟩

end Relr.Dynamic.Runtime
