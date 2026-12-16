import DynFlow

/-! Physical byte-array writes for the x86-64 dynamic relocation pass.
Reopen the finished file with the ordinary mixed ELF reader. -/
namespace Relr.Dynamic.Flow
open Store Elf Emit Runtime

def blit : ByteArray → Nat → List Nat → Option ByteArray
  | b, _, [] => some b
  | b, p, x :: xs =>
    if h : p < b.size then
      if x < 256 then blit (b.set ⟨p,h⟩ (.ofNat x)) (p+1) xs else none
    else none

def batch : ByteArray → List Write → Option ByteArray
  | b, [] => some b
  | b, w :: ws => (blit b w.offset w.bytes).bind fun b' => batch b' ws

private theorem setSize (b : ByteArray) (i : Fin b.size) (x : UInt8) :
    (b.set i x).size = b.size := by
  cases b
  exact Array.size_set ..

private theorem setAt (b : ByteArray) (p x : Nat) (h : p < b.size) (hx : x < 256) (i : Nat) :
    bytes (b.set ⟨p,h⟩ (.ofNat x)) i = if p = i then x else bytes b i := by
  unfold bytes
  by_cases hi : i < b.size
  · rw [dif_pos (by rw [setSize]; exact hi),dif_pos hi]
    cases b with
    | mk a =>
      change ((a.set ⟨p,h⟩ (UInt8.ofNat x))[i]'(by rw [Array.size_set]; exact hi)).toNat = if p = i then x else (a[i]'hi).toNat
      rw [Array.getElem_set]
      split
      · exact UInt8.toNat_ofNat_of_lt hx
      · rfl
  · rw [dif_neg (by rw [setSize]; exact hi),dif_neg hi,if_neg (by omega)]

private theorem blitExact (b : ByteArray) (p : Nat) (xs : List Nat) (c : ByteArray)
    (ok : blit b p xs = some c) :
    c.size = b.size ∧ bytes c = applyWrite (bytes b) ⟨p,xs⟩ := by
  induction xs generalizing b p with
  | nil =>
    rw [blit] at ok
    cases ok
    refine ⟨rfl,?_⟩
    funext i
    exact (unchanged _ _ _ (by dsimp; omega)).symm
  | cons x xs ih =>
    rw [blit] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    rename_i range width
    obtain ⟨size,eq⟩ := ih _ _ ok
    refine ⟨size.trans (setSize ..),?_⟩
    rw [eq]
    funext i
    simp only [applyWrite,setAt _ _ _ range width]
    by_cases lt : i < p
    · simp [show ¬ p ≤ i by omega,show ¬ p+1 ≤ i by omega,show p ≠ i by omega]
    by_cases atP : i = p
    · subst i; simp [show ¬ p+1 ≤ p by omega]
    rw [if_pos (show p+1 ≤ i by omega),if_pos (show p ≤ i by omega),if_neg (show p ≠ i by omega),
      show i-p = (i-(p+1))+1 by omega]
    simp

theorem batchExact (b : ByteArray) (ws : List Write) (c : ByteArray)
    (ok : batch b ws = some c) : c.size = b.size ∧ bytes c = queue (bytes b) ws := by
  induction ws generalizing b with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    rw [batch,Option.bind_eq_some] at ok
    obtain ⟨d,first,tail⟩ := ok
    obtain ⟨sd,ed⟩ := blitExact _ _ _ _ first
    obtain ⟨sc,ec⟩ := ih _ tail
    refine ⟨sc.trans sd,?_⟩
    rw [ec,ed]
    rfl

private theorem blitTotal (b : ByteArray) (p : Nat) (xs : List Nat)
    (room : p + xs.length ≤ b.size) (width : ∀ x ∈ xs, x < 256) :
    ∃ c, blit b p xs = some c := by
  induction xs generalizing b p with
  | nil => exact ⟨b,rfl⟩
  | cons x xs ih =>
    rw [List.length_cons] at room
    have h : p < b.size := by omega
    rw [blit,dif_pos h,if_pos (width x (by simp))]
    exact ih _ _ (by rw [setSize]; omega) (fun y hy => width y (by simp [hy]))

theorem batchTotal (b : ByteArray) (ws : List Write)
    (ready : ∀ w ∈ ws, w.offset + w.bytes.length ≤ b.size ∧ ∀ x ∈ w.bytes, x < 256) :
    ∃ c, batch b ws = some c := by
  induction ws generalizing b with
  | nil => exact ⟨b,rfl⟩
  | cons w ws ih =>
    obtain ⟨space,width⟩ := ready w (by simp)
    obtain ⟨d,first⟩ := blitTotal b w.offset w.bytes space width
    have sd := (blitExact _ _ _ _ first).1
    rw [batch,first,Option.some_bind]
    exact ih d (by rw [sd]; exact fun x hx => ready x (by simp [hx]))

private theorem opened (s : Source) (o : Mixed.Image) (ok : Mixed.image s = .ok o) :
    o.src = s := by
  unfold Mixed.image at ok
  obtain ⟨_,_,ok⟩ := Dir.bound ok
  split at ok
  · cases ok
  · obtain ⟨_,_,ok⟩ := Dir.bound ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    rfl

structure Job where
  src : Source
  before : List Write
  after : List Write
  cfg : Cfg
  onlyAddr : Bool
  word : Nat
  start : Nat
  first : Nat
  entries : List Entry

def Job.actual (j : Job) :=
  run j.cfg j.onlyAddr j.word j.start j.src.bytes.size j.entries

def Job.rows (j : Job) := (plan j.cfg j.entries).rows

def Job.ops (j : Job) :=
  j.before ++ (Writer.stores (Mir.stores j.start j.actual.rows) ++ j.after)

def Job.valid (j : Job) : Bool :=
  !j.actual.failed &&
  (!j.onlyAddr || j.entries.all fun e => e.kind == .addr || e.kind == .addrAt) &&
  (j.entries.all fun e => j.cfg.got + e.slot < 2^64) &&
  (j.rows.all fun x =>
    (expected x).site < 2^64 && (expected x).sym < 2^32 && (expected x).addend < 2^64) &&
  (j.after.all fun w =>
    w.offset + w.bytes.length ≤ j.start || j.start + 24*j.rows.length ≤ w.offset)

def link (j : Job) : Except String Mixed.Image := do
  need j.valid "invalid relocation input or overlapping later write"
  let some out := batch j.src.bytes j.ops | throw "write outside output file"
  let o ← Mixed.image { j.src with bytes := out }
  let some t ← directoryTable o j.cfg.plt | throw "missing relocation table"
  need (j.start == t.offset + 24*j.first && 24*(j.first+j.rows.length) ≤ t.size)
    "relocation range outside mapped table"
  return o

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

/-- The relocation image and the loader input come from the very same
byte-array build. The initial bytes and all earlier writes are unrestricted.
The linker check obtains the final table location from the parsed file. -/
theorem linkedPublication {cfg : Config} {root : Mixed.Image} {files : List Mixed.Image}
    (g : Group cfg root files) (o : Mixed.Image) (member : o ∈ g.os)
    (j : Job) (built : link j = .ok o) :
    ∃ (base : Nat) (cs : List Cell), cs ∈ g.batches ∧
      ∀ (i : Nat) x, j.rows[i]? = some x → ∃ cell, cs[base+i]? = some cell ∧
      lower cfg g.os g.tlsRows.reduceOption o (requested x j.cfg.plt) = .ok cell.action ∧
      cell.site = o.src.bias + (expected x).site ∧
      ∀ h, read (g.mem h) cell.site cell.size = content (relocated (mapped g.os) g.batches.join)
        (if cfg.policy == .noCache then [] else h) cell := by
  unfold link at built
  obtain ⟨_,test,built⟩ := Dir.bound built
  have valid := passed test
  simp only [Job.valid,Bool.and_eq_true,Bool.not_eq_true',Bool.or_eq_true,
    List.all_eq_true,decide_eq_true_eq,beq_iff_eq] at valid
  obtain ⟨⟨⟨⟨ok,index⟩,fit⟩,width⟩,frame⟩ := valid
  split at built <;> try contradiction
  rename_i out wrote
  obtain ⟨obj,parse,built⟩ := Dir.bound built
  obtain ⟨table,hdir,built⟩ := Dir.bound built
  split at built <;> try contradiction
  rename_i t
  obtain ⟨_,range,built⟩ := Dir.bound built
  cases built
  have layout := passed range
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at layout
  have loc := layout.1
  have source := opened _ _ parse
  have final := (batchExact _ _ _ wrote).2
  rw [Job.ops,queue_append] at final
  have file : bytes o.src.bytes =
      queue (queue (bytes j.src.bytes) j.before)
        (Writer.stores (Mir.stores j.start j.actual.rows) ++ j.after) := by
    rw [source]
    exact final
  apply publication g o member t j.first j.cfg hdir j.onlyAddr j.word
    j.src.bytes.size j.entries _ fit _ layout.2 (queue (bytes j.src.bytes) j.before)
    j.after _ _ (fun x hx => and_assoc.mp (width x hx))
  · intro h
    exact index.resolve_left (by simp [h])
  · rw [← loc]
    exact ok
  · rw [← loc]
    exact frame
  · rw [← loc,file]
    rfl

structure CheckedFile (cfg : Config) where
  root : Mixed.Image
  files : List Mixed.Image
  group : Group cfg root files

def certifyFile (j : Job) (disk : ByteArray) (cfg : Config) (libs : List Source) :
    Except String (CheckedFile cfg) := do
  let root ← link j
  need (decide (root.src.bytes.data = disk.data)) "reconstructed file differs from linker output"
  let files ← libs.mapM Mixed.image
  let group ← Runtime.check cfg root files
  return ⟨root,files,group⟩

/-- The executable checker consumes all files as bytes. Discovery supplies
root membership. No caller-supplied graph, table, or byte-agreement proof. -/
theorem certifiedFile (j : Job) (disk : ByteArray) (cfg : Config) (libs : List Source)
    (d : CheckedFile cfg) (ok : certifyFile j disk cfg libs = .ok d) :
    d.root.src.bytes = disk ∧
    ∃ (base : Nat) (cs : List Cell), cs ∈ d.group.batches ∧
      ∀ (i : Nat) x, j.rows[i]? = some x → ∃ cell, cs[base+i]? = some cell ∧
      lower cfg d.group.os d.group.tlsRows.reduceOption d.root (requested x j.cfg.plt) = .ok cell.action ∧
      cell.site = d.root.src.bias + (expected x).site ∧
      ∀ h, read (d.group.mem h) cell.site cell.size =
        content (relocated (mapped d.group.os) d.group.batches.join)
          (if cfg.policy == .noCache then [] else h) cell := by
  unfold certifyFile at ok
  obtain ⟨root,built,ok⟩ := Dir.bound ok
  obtain ⟨_,test,ok⟩ := Dir.bound ok
  obtain ⟨files,_,ok⟩ := Dir.bound ok
  obtain ⟨g,_,ok⟩ := Dir.bound ok
  cases ok
  have member : root ∈ g.os := by
    rw [g.objects]
    apply List.mem_bind.mpr
    exact ⟨root.dir.soname, ((discover_sound g.discovery).exact _).mpr .start, by simp⟩
  exact ⟨congrArg ByteArray.mk (of_decide_eq_true (passed test)),linkedPublication g root member j built⟩

/-- Recover the dynamic index of an undefined global TLS name.
Reject ambiguous names, definitions and other symbol classes. -/
def tlsIndex (o : Mixed.Image) (name : NameBytes) : Option Nat :=
  match o.raw.enum.filter (fun p => p.2.name == name) with
  | [(i,s)] => if i > 0 && s.info == 22 && s.visibility == 0 && s.shndx == 0 then some i else none
  | _ => none

theorem tlsIndexSound (o : Mixed.Image) (name : NameBytes) (i : Nat)
    (ok : tlsIndex o name = some i) :
    i > 0 ∧ (∀ k s, o.raw[k]? = some s → s.name = name → k = i) ∧
    ∃ addr off, o.dir.ts.lookup 6 = some addr ∧
      Mapping.mapRange o.dir.ss o.src.bytes.size addr (o.raw.length*24) = some off ∧
      let p := off+i*24
      Dir.StringAt o.src.bytes o.dir.strs (number o.src.bytes p 4) name ∧
      number o.src.bytes (p+4) 1 = 22 ∧ number o.src.bytes (p+6) 2 = 0 := by
  unfold tlsIndex at ok
  split at ok <;> try contradiction
  rename_i n s rows
  split at ok <;> try contradiction
  rename_i valid
  cases ok
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  have selected : (i,s) ∈ o.raw.enum.filter (fun p => p.2.name == name) := by simp [rows]
  obtain ⟨member,hn⟩ := List.mem_filter.mp selected
  have hit : o.raw[i]? = some s := List.mem_enum_iff_getElem?.mp member
  obtain ⟨h,_⟩ := List.mem_enum member
  obtain ⟨addr,off,tag,mapped,_,physical⟩ := (readSymbols_sound o.symbols).rows
  obtain ⟨t,ht,fields⟩ := physical i h
  rw [hit] at ht
  cases ht
  refine ⟨valid.1.1.1,?_,addr,off,tag,mapped,?_⟩
  · intro k t hk eq
    have found : (k,t) ∈ o.raw.enum.filter (fun p => p.2.name == name) :=
      List.mem_filter.mpr ⟨List.mem_enum_iff_getElem?.mpr hk,by simp [eq]⟩
    rw [rows] at found
    exact congrArg Prod.fst (List.mem_singleton.mp found)
  · rw [← show s.name = name from eq_of_beq hn]
    exact ⟨fields.1,fields.2.1.symm.trans valid.1.1.2,fields.2.2.2.2.1.symm.trans valid.2⟩

def ripTarget (pc displacement : Nat) :=
  (pc + 7 + displacement + 2^64 - (if displacement < 2^31 then 0 else 2^32)) % 2^64

/-- The fixture references each TLS symbol by a seven-byte RIP-relative
MOV (initial exec) or LEA (descriptor). No relocation table read here. -/
def reference (o : Mixed.Image) (got pc : Nat) (name : NameBytes) : Option Entry := do
  let sym ← tlsIndex o name
  let p ← Mapping.mapRange o.dir.ss o.src.bytes.size pc 7
  let op := number o.src.bytes p 3
  let target := ripTarget pc (number o.src.bytes (p+3) 4)
  if got ≤ target && Runtime.permission o pc 7 0 && (op == 0x058b48 || op == 0x058d48) then
    return ⟨if op == 0x058b48 then .tp else .desc,target-got,true,1,sym,0,0,false,false⟩
  else none

theorem referenceSound (o : Mixed.Image) (got pc : Nat) (name : NameBytes) (e : Entry)
    (ok : reference o got pc name = some e) :
    tlsIndex o name = some e.sym ∧ external e = true ∧
    ∃ p, Mapping.offsetOf o.dir.ss pc = some p ∧ p+7 ≤ o.src.bytes.size ∧
      Runtime.permission o pc 7 0 ∧
      got + e.slot = ripTarget pc (number o.src.bytes (p+3) 4) ∧
      ((number o.src.bytes p 3 = 0x058b48 ∧ e.kind = .tp) ∨
       (number o.src.bytes p 3 = 0x058d48 ∧ e.kind = .desc)) := by
  unfold reference at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some] at ok
  obtain ⟨sym,hs,p,hp,ok⟩ := ok
  split at ok <;> try contradiction
  rename_i guard
  cases ok
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq] at guard
  obtain ⟨file,fit⟩ := Mapping.mapRange_sound hp
  refine ⟨hs,by simp [external],p,file,fit,guard.1.2,Nat.add_sub_of_le guard.1.1,?_⟩
  rcases guard.2 with h | h <;> simp [h]


/-- The writer selects a symbolic RELA record for the very address used
by this instruction. The opcode determines the ELF relocation kind. -/
theorem referenceRecord (o : Mixed.Image) (c : Cfg) (pc : Nat) (name : NameBytes)
    (e : Entry) (ok : reference o c.got pc name = some e)
    (data : c.plt = false) (eager : c.lazyDesc = false) :
    ∃ p x, Mapping.offsetOf o.dir.ss pc = some p ∧ CfgMir.slot c e = one x ∧
      tlsIndex o name = some (expected x).sym ∧
      Mir.fields x = [ripTarget pc (number o.src.bytes (p+3) 4),
        (expected x).sym*2^32 + (if number o.src.bytes p 3 = 0x058b48 then 18 else 36),0] := by
  obtain ⟨index,ext,p,file,_,_,slot,choice⟩ := referenceSound _ _ _ _ _ ok
  have wrap : (c.got + e.slot)%2^64 = ripTarget pc (number o.src.bytes (p+3) 4) := by
    rw [slot]
    exact Nat.mod_mod ..
  rw [selected]
  rcases choice with ⟨op,k⟩ | ⟨op,k⟩
  · refine ⟨p,.tp c.got e.slot e.sym 0,file,?_,index,?_⟩
    · simp [spec,data,ext,k]
    · rw [constructor]
      simp [expected,Row.info,op,wrap]
  · refine ⟨p,.desc c.got e.slot e.sym,file,?_,index,?_⟩
    · simp [spec,data,eager,ext,k]
    · rw [constructor]
      simp [expected,Row.info,op,wrap]

end Relr.Dynamic.Flow
