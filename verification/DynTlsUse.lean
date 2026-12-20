import DynFlowInput

/-! Multiple x86-64 TLS instruction sites per import. Each stream has three
distinct orders: unique names, unique GOT demands, and relocation rows
grouped by symbol. All are computed before consulting linked payloads. -/
namespace Relr.Dynamic.Flow.Input.Repeated
open Elf Store

def unique {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => x :: (unique xs).filter (fun y => decide (y ≠ x))

theorem unique_mem {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    x ∈ unique xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons y ys ih =>
    by_cases e : x = y <;> simp [unique,e,ih]

theorem distinct {α : Type} [DecidableEq α] (xs : List α) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    rw [unique,List.nodup_cons]
    exact ⟨by simp, List.Pairwise.filter _ ih⟩

private theorem indexed {α : Type} [BEq α] [LawfulBEq α] (x : α) (xs : List α)
    (mem : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : y = x
    · simp [e]
    · have m : x ∈ ys := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr e,ih m]

abbrev Key := NameBytes × Bool

/-- LLD retains separate shared IE and descriptor requests. GNU's
second scan changes a descriptor to IE if its target has any IE use.
Executables always relax these imported descriptors to IE. -/
def key (gnu shared : Bool) (us : List Use) (u : Use) : Key :=
  (u.name,shared && u.desc && !(gnu && us.any fun v => v.name == u.name && !v.desc))

def groupRows (ns : List NameBytes) (ks : List Key) : List Key :=
  ns.flatMap fun n => ks.filter fun k => k.1 == n

private theorem grouped (ns : List NameBytes) (ks : List Key) (k : Key) :
    k ∈ groupRows ns ks ↔ k.1 ∈ ns ∧ k ∈ ks := by
  simp [groupRows,List.mem_flatMap,and_comm,and_left_comm]

private theorem groupDistinct (ns : List NameBytes) (ks : List Key)
    (hn : ns.Nodup) (hk : ks.Nodup) : (groupRows ns ks).Nodup := by
  induction ns with
  | nil => exact List.Pairwise.nil
  | cons n ns ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp hn
    apply List.pairwise_append.mpr
    refine ⟨List.Pairwise.filter _ hk,ih tail,?_⟩
    intro a ha b hb e
    subst b
    have h := eq_of_beq (List.mem_filter.mp ha).2
    exact fresh (h ▸ ((grouped ns ks a).mp hb).1)

structure Plan where
  imports : List NameBytes
  slots : List Key
  rows : List Key

def arrange (gnu shared : Bool) (us : List Use) : Plan :=
  let ns := unique (us.map Use.name)
  let ks := unique (us.map (key gnu shared us))
  ⟨ns,ks,groupRows ns ks⟩

/-- Exactly one symbol per name and one slot and row per effective
TLS model and name. No uniqueness precondition on input symbols. -/
theorem inventory (gnu shared : Bool) (us : List Use) :
    let p := arrange gnu shared us
    p.imports.Nodup ∧ p.slots.Nodup ∧ p.rows.Nodup ∧
    (∀ n, n ∈ p.imports ↔ ∃ u ∈ us, u.name = n) ∧
    (∀ k, k ∈ p.slots ↔ ∃ u ∈ us, key gnu shared us u = k) ∧
    (∀ k, k ∈ p.rows ↔ k ∈ p.slots) := by
  refine ⟨distinct _,distinct _,groupDistinct _ _ (distinct _) (distinct _),
    fun n => (unique_mem n _).trans List.mem_map,
    fun k => (unique_mem k _).trans List.mem_map,?_⟩
  intro k
  rw [show (arrange gnu shared us).rows =
      groupRows (arrange gnu shared us).imports (arrange gnu shared us).slots from rfl,grouped]
  refine ⟨And.right,fun hk => ⟨?_,hk⟩⟩
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ((unique_mem k _).mp hk)
  exact (unique_mem _ _).mpr (List.mem_map.mpr ⟨u,hu,rfl⟩)

def bytesFor (k : Key) : Nat := if k.2 then 16 else 8

def total : List Key → Nat
  | [] => 0
  | k :: ks => bytesFor k + total ks

def offset (ks : List Key) (k : Key) := total (ks.take (ks.idxOf k))

private theorem inside (ks : List Key) (k : Key) (mem : k ∈ ks) :
    offset ks k + bytesFor k ≤ total ks := by
  induction ks with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j = k
    · simp [offset,e,total]
    · have b := ih ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
      simp [offset,List.idxOf_cons,beq_eq_false_iff_ne.mpr e,total,Nat.add_assoc] at b ⊢
      exact b

theorem separate (ks : List Key) (a b : Key) (ha : a ∈ ks) (hb : b ∈ ks) (ne : a ≠ b) :
    offset ks a + bytesFor a ≤ offset ks b ∨ offset ks b + bytesFor b ≤ offset ks a := by
  induction ks with
  | nil => contradiction
  | cons k ks ih =>
    by_cases ea : k = a
    · subst k; simp [offset,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,total]
    by_cases eb : k = b
    · subst k; simp [offset,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea,total]
    have sub := ih ((List.mem_cons.mp ha).resolve_left (Ne.symm ea))
      ((List.mem_cons.mp hb).resolve_left (Ne.symm eb))
    simpa [offset,List.idxOf_cons,beq_eq_false_iff_ne.mpr ea,beq_eq_false_iff_ne.mpr eb,total,Nat.add_assoc] using sub

def row (p : Plan) (k : Key) : Binding :=
  ⟨⟨0,0,k.1,k.2⟩,offset p.slots k,p.imports.idxOf k.1 + 1,k.2⟩

def atUse (p : Plan) (k : Key) (u : Use) : Binding := {row p k with use := u}

/-- Every instruction is mapped to an extant, in-bounds slot and
physical relocation row. The row number depends only on the key. -/
theorem allocatedUse (gnu shared : Bool) (us : List Use) (u : Use) (h : u ∈ us) :
    let p := arrange gnu shared us
    let k := key gnu shared us u
    p.imports[p.imports.idxOf u.name]? = some u.name ∧
    p.slots[p.slots.idxOf k]? = some k ∧
    p.rows[p.rows.idxOf k]? = some k ∧
    offset p.slots k + bytesFor k ≤ total p.slots := by
  obtain ⟨_,_,_,ns,ks,rs⟩ := inventory gnu shared us
  have mem := (ks _).mpr ⟨u,h,rfl⟩
  exact ⟨indexed _ _ ((ns _).mpr ⟨u,h,rfl⟩),indexed _ _ mem,
    indexed _ _ ((rs _).mpr mem),inside _ _ mem⟩

private theorem indexEqual {α : Type} [BEq α] (xs : List α) (x y : α)
    (hx : xs[xs.idxOf x]? = some x) (hy : xs[xs.idxOf y]? = some y) :
    xs.idxOf x = xs.idxOf y ↔ x = y := by
  constructor
  · intro eq
    rw [eq,hy] at hx
    exact (Option.some.inj hx).symm
  · intro eq; rw [eq]

/-- Physical slot sharing and relocation sharing coincide exactly.
Dynamic symbol sharing is determined by name alone. -/
theorem sharing (gnu shared : Bool) (us : List Use) (u v : Use) (hu : u ∈ us) (hv : v ∈ us) :
    let p := arrange gnu shared us
    let a := key gnu shared us u
    let b := key gnu shared us v
    ((row p a).sym = (row p b).sym ↔ u.name = v.name) ∧
    (p.rows.idxOf a = p.rows.idxOf b ↔ a = b) ∧
    ((row p a).slot = (row p b).slot ↔ a = b) := by
  let p := arrange gnu shared us
  let a := key gnu shared us u
  let b := key gnu shared us v
  obtain ⟨su,gu,ru,_⟩ := allocatedUse gnu shared us u hu
  obtain ⟨sv,gv,rv,_⟩ := allocatedUse gnu shared us v hv
  refine ⟨?_,indexEqual _ _ _ ru rv,⟨?_,fun h => by rw [h]⟩⟩
  · exact ⟨fun e => (indexEqual _ _ _ su sv).mp (Nat.succ.inj e),
      fun e => congrArg Nat.succ ((indexEqual _ _ _ su sv).mpr e)⟩
  intro eq
  change offset p.slots a = offset p.slots b at eq
  by_cases h : a = b
  · exact h
  have disjoint := separate p.slots a b (List.mem_iff_getElem?.mpr ⟨_,gu⟩)
    (List.mem_iff_getElem?.mpr ⟨_,gv⟩) h
  have positive (k : Key) : 0 < bytesFor k := by unfold bytesFor; split <;> decide
  have ap := positive a
  have bp := positive b
  omega

def uses (b : ByteArray) (o : Object) : Except String (List Use) := do
  let rs := (List.range (o.rela.size/24)).map (relAt b o.rela)
  let us ← (rs.filter fun r => r.kind != 35).mapM (decode b o)
  need (rs == us.flatMap Use.records) "wrong TLS kind, addend or descriptor call pairing"
  need (!us.isEmpty) "no TLS uses"
  return us

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

theorem exactInput (b : ByteArray) (o : Object) (us : List Use) (ok : uses b o = .ok us) :
    (List.range (o.rela.size/24)).map (relAt b o.rela) = us.flatMap Use.records := by
  unfold uses at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,records,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  exact eq_of_beq (passed records)

private theorem origin (b : ByteArray) (o : Object) (us : List Use)
    (ok : uses b o = .ok us) (i : Nat) (u : Use) (hit : us[i]? = some u) :
    ∃ k, k < o.rela.size/24 ∧ decode b o (relAt b o.rela k) = .ok u := by
  unfold uses at ok
  obtain ⟨xs,mapped,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  cases ok
  let rs := ((List.range (o.rela.size/24)).map (relAt b o.rela)).filter fun r => r.kind != 35
  obtain ⟨len,each⟩ := Dir.mapped mapped
  have h : i < rs.length := len ▸ (List.getElem?_eq_some_iff.mp hit).choose
  obtain ⟨y,hy,f⟩ := each i _ (List.getElem?_eq_getElem h)
  rw [hit] at hy
  cases hy
  have hx : rs[i] ∈ rs := List.getElem_mem h
  obtain ⟨row,_⟩ := List.mem_filter.mp hx
  obtain ⟨k,hk,e⟩ := List.mem_map.mp row
  exact ⟨k,List.mem_range.mp hk,e.symm ▸ f⟩

def symList (p : Plan) : List Use := p.imports.map fun n => ⟨0,0,n,false⟩

def layOut (input disk : ByteArray) (o : Object) (p : Plan) : Except String Layout := do
  let us := symList p
  let ss ← sections disk false
  let text ← find ss ".text" 1
  let got ← find ss ".got" 1
  let rela ← find ss ".rela.dyn" 4
  let dyn ← find ss ".dynamic" 6
  let imports ← find ss ".dynsym" 11
  let strings ← find ss ".dynstr" 3
  let shared := number disk 16 2 == 3
  let base := if shared then 0 else 0x200000
  let ins ← sections input true
  let dataIn ← find ins ".data" 1
  let dataSec ← if dataIn.size == 0 && !(ss.any fun s => s.name == string ".data") then
    pure {got with off := got.off+got.size, size := 0}
  else find ss ".data" 1
  let first := if dataIn.size == 0 then 0 else 1
  if first == 1 then
    let dr ← find ins ".rela.data" 4
    let r := relAt input dr 0
    let p := o.syms.off + r.sym*24
    need (shared && dr.link == o.syms.idx && dr.info == dataIn.idx && dr.size == 24 &&
      dr.stride == 24 && r.offset == 0 && r.kind == 1 && r.addend == 0 &&
      (r.sym+1)*24 ≤ o.syms.size && number input (p+4) 1 == 3 &&
      number input (p+6) 2 == dataIn.idx && number input (p+8) 8 == 0 &&
      dataIn.size == 8 && number input dataIn.off 8 == 0) "expected self-relative pointer"
  let relaOff := (strings.off + strings.size + 7)/8 * 8
  need (imports.stride == 24 && imports.link == strings.idx && rela.link == imports.idx &&
    imports.size ≥ 24*(us.length+1) && strings.size ≥ (names us).length &&
    imports.off + imports.size == strings.off && rela.off == relaOff)
    "wrong imported symbol layout"
  let textOff := align (relaOff + 24*(p.rows.length+first))
  let dynOff := align (textOff + o.text.size)
  let gotOff := dynOff + dyn.size
  need (text.off == textOff && text.addr == base+textOff && text.size == o.text.size &&
    dyn.off == dynOff && dyn.addr == base+dynOff &&
    got.off == gotOff && got.addr == base+gotOff && got.size == total p.slots &&
    dataIn.size == dataSec.size && got.off+got.size ≤ dataSec.off &&
    rela.size == 24*(first+p.rows.length) && rela.stride == 24 && rela.addr == base+rela.off)
    "wrong TLS section layout"
  return ⟨text,got,rela,dataSec,{imports with size := 24*(us.length+1)},
    {strings with size := (names us).length},shared,first⟩

def sites (gnu shared : Bool) (us : List Use) : List Binding :=
  let p := arrange gnu shared us
  us.map fun u => atUse p (key gnu shared us u) u

def areas (l : Layout) := [l.text,l.rela,l.got,l.dataSec,l.imports,l.strings]

def job (gnu : Bool) (input disk : ByteArray) (o : Object) (l : Layout) (us : List Use) : Job :=
  let p := arrange gnu l.shared us
  let erase := (areas l).map fun s => Write.mk s.off (List.replicate s.size 165)
  let src : Source := ⟨disk,0,if l.shared then none else some [1]⟩
  let symbols := [Write.mk l.imports.off (dynsyms (symList p)),Write.mk l.strings.off (names (symList p))]
  let patches := (sites gnu l.shared us).flatMap fun x => patch x.desc l.text l.got x
  let entries := (p.rows.map (row p)).map Binding.entry
  ⟨src,erase ++ (symbols ++ writes input o l [] ++ patches),[],config l.got.addr l.shared,false,8,
    l.rela.off+24*l.first,l.first,entries⟩

def matchesSite (img : Mixed.Image) (l : Layout) (x : Binding) : Bool :=
  agrees img l x && (!x.use.desc ||
    number img.src.bytes (l.text.off+x.use.field+8) 2 == (if x.desc then 0x10ff else 0x9066))

def verify (gnu : Bool) (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source) :
    Except String (Result cfg) := do
  let o ← readObject input
  let us ← uses input o
  let l ← layOut input disk o (arrange gnu (number disk 16 2 == 3) us)
  let f ← certifyFile (job gnu input disk o l us) disk cfg libs
  need ((sites gnu l.shared us).all (matchesSite f.root l)) "mismatched linked TLS instruction"
  return ⟨o,l,us,f⟩

theorem verified (gnu : Bool) (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source)
    (r : Result cfg) (ok : verify gnu input disk cfg libs = .ok r) :
    readObject input = .ok r.source ∧ uses input r.source = .ok r.inputUses ∧
    layOut input disk r.source (arrange gnu (number disk 16 2 == 3) r.inputUses) = .ok r.layout ∧
    certifyFile (job gnu input disk r.source r.layout r.inputUses) disk cfg libs = .ok r.file ∧
    ∀ x ∈ sites gnu r.layout.shared r.inputUses, matchesSite r.file.root r.layout x := by
  unfold verify at ok
  obtain ⟨o,ho,ok⟩ := Dir.bound ok
  obtain ⟨us,hu,ok⟩ := Dir.bound ok
  obtain ⟨l,hl,ok⟩ := Dir.bound ok
  obtain ⟨f,hf,ok⟩ := Dir.bound ok
  obtain ⟨_,test,ok⟩ := Dir.bound ok
  cases ok
  exact ⟨ho,hu,hl,hf,List.all_eq_true.mp (passed test)⟩

open Relr.Dynamic.Runtime Emit in
/-- Arbitrarily many occurrences, including nonconsecutive repeats, share
one published cell at the index of their effective key. -/
theorem publication (gnu : Bool) (input disk : ByteArray) (cfg : Config) (libs : List Source)
    (r : Result cfg) (ok : verify gnu input disk cfg libs = .ok r) :
    (List.range (r.source.rela.size/24)).map (relAt input r.source.rela) =
        r.inputUses.flatMap Use.records ∧
    r.file.root.src.bytes = disk ∧
    ∃ (base : Nat) (cs : List Cell), cs ∈ r.file.group.batches ∧
      ∀ u ∈ r.inputUses,
        let p := arrange gnu r.layout.shared r.inputUses
        let k := key gnu r.layout.shared r.inputUses u
        let req := (row p k).request r.layout.got.addr
        ∃ cell, cs[base+p.rows.idxOf k]? = some cell ∧
          lower cfg r.file.group.os r.file.group.tlsRows.reduceOption r.file.root
            (requested req false) = .ok cell.action ∧
          cell.site = r.file.root.src.bias + (r.layout.got.addr + offset p.slots k) ∧
          ∀ h, read (r.file.group.mem h) cell.site cell.size =
            content (relocated (mapped r.file.group.os) r.file.group.batches.flatten)
              (if cfg.policy == .noCache then [] else h) cell := by
  obtain ⟨_,decoded,_,file,all⟩ := verified _ _ _ _ _ _ ok
  obtain ⟨same,base,cs,member,lookup⟩ := certifiedFile _ _ _ _ _ file
  refine ⟨exactInput _ _ _ decoded,same,base,cs,member,?_⟩
  intro u hit
  dsimp only
  have h := (allocatedUse gnu r.layout.shared _ _ hit).2.2.1
  let p := arrange gnu r.layout.shared r.inputUses
  let k := key gnu r.layout.shared r.inputUses u
  have agree := all (atUse p k u) (List.mem_map.mpr ⟨u,hit,rfl⟩)
  have site := ((Bool.and_eq_true _ _).mp agree).1
  unfold agrees at site
  simp only [Bool.and_eq_true,decide_eq_true_eq] at site
  have safe : r.layout.got.addr + offset p.slots k < 2^64 := site.1.2
  have same : (expected ((row p k).request r.layout.got.addr)).site =
      r.layout.got.addr + offset p.slots k := by
    simp only [Binding.request,row]
    by_cases val : k.2 = true
    · erw [ite_eq_left val]
      simp [expected,Nat.mod_eq_of_lt safe]
    · erw [ite_eq_right val]
      simp [expected,Nat.mod_eq_of_lt safe]
  obtain ⟨cell,member,lowered,placed,eff⟩ :=
    lookup (p.rows.idxOf k) ((row p k).request r.layout.got.addr) (by
      simp only [Job.rows,job,chosen,List.getElem?_map,p,k,h]
      rfl)
  rw [same] at placed
  exact ⟨cell,member,lowered,placed,eff⟩

/-- Every decoded ET_REL use, including repeated references, is associated
with a real input symbol and its own output instruction and call site. -/
theorem provenance (gnu : Bool) (input disk : ByteArray) (cfg : Runtime.Config) (libs : List Source)
    (r : Result cfg) (ok : verify gnu input disk cfg libs = .ok r)
    (i : Nat) (u : Use) (hit : r.inputUses[i]? = some u) :
    let plan := arrange gnu r.layout.shared r.inputUses
    let k := key gnu r.layout.shared r.inputUses u
    let pc := r.layout.text.addr + u.field - 3
    let sym := r.source.syms.off + u.index*24
    Dir.StringAt input r.source.names.table (number input sym 4) u.name ∧
    number input (sym+4) 1 = 22 ∧ number input (sym+6) 2 = 0 ∧
    number input (r.source.text.off+u.field-3) 3 = (if u.desc then 0x058d48 else 0x058b48) ∧
    tlsIndex r.file.root u.name = some (plan.imports.idxOf u.name+1) ∧
    (u.desc → number disk (r.layout.text.off+u.field+8) 2 = (if k.2 then 0x10ff else 0x9066)) ∧
    ∃ p, Mapping.offsetOf r.file.root.dir.ss pc = some p ∧
      r.layout.got.addr + offset plan.slots k = ripTarget pc (number disk (p+3) 4) ∧
      number disk p 3 = (if k.2 then 0x058d48 else 0x058b48) := by
  obtain ⟨_,read,_,file,all⟩ := verified _ _ _ _ _ _ ok
  obtain ⟨_,_,decoded⟩ := origin _ _ _ read i u hit
  obtain ⟨_,_,_,_,ty,undef,name,_,_,op⟩ := symbolInput _ _ _ _ decoded
  let p := arrange gnu r.layout.shared r.inputUses
  let k := key gnu r.layout.shared r.inputUses u
  have agree := all (atUse p k u) (List.mem_map.mpr ⟨u,List.mem_iff_getElem?.mpr ⟨i,hit⟩,rfl⟩)
  obtain ⟨site,call⟩ := (Bool.and_eq_true _ _).mp agree
  obtain ⟨index,q,address,target,kind⟩ := actualReference _ _ _ site
  have same := (certifiedFile _ _ _ _ _ file).1
  rw [same] at target kind call
  refine ⟨name,ty,undef,op,index,?_,q,address,target,kind⟩
  intro desc
  simpa [atUse,row,desc] using! call

/-- For fixed section boundaries the regenerated payloads supply
no initial values to the writer, even for writes that overlap each other. -/
theorem independent (gnu : Bool) (input a b left right : ByteArray) (o : Object) (l : Layout) (us : List Use)
    (size : a.size = b.size)
    (rest : ∀ i, (∀ s ∈ areas l, i < s.off ∨ s.off+s.size ≤ i) →
      bytes a i = bytes b i)
    (ha : Relr.ByteStore.batch a (job gnu input a o l us).ops = some left)
    (hb : Relr.ByteStore.batch b (job gnu input b o l us).ops = some right) :
    left.size = right.size ∧ bytes left = bytes right := by
  obtain ⟨ls,le⟩ := Relr.ByteStore.batchExact _ _ _ ha
  obtain ⟨rs,re⟩ := Relr.ByteStore.batchExact _ _ _ hb
  have ops : (job gnu input a o l us).ops = (job gnu input b o l us).ops := by
    simp only [Job.ops,Job.actual,job,size]
  refine ⟨ls.trans (size.trans rs.symm),?_⟩
  rw [le,re,ops]
  funext i
  rw [last_byte,last_byte]
  cases h : (events i (job gnu input b o l us).ops).getLast? with
  | some v => rfl
  | none =>
    have empty := List.getLast?_eq_none_iff.mp h
    have misses := List.filterMap_eq_nil_iff.mp empty
    apply rest
    intro s hs
    have member : Write.mk s.off (List.replicate s.size 165) ∈ (job gnu input b o l us).ops :=
      List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨s,hs,rfl⟩))
    simpa using (miss _ _).mp (misses _ member)

end Relr.Dynamic.Flow.Input.Repeated
