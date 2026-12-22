import LinkReferenceDynamicRuntimeRangeProofs
import LinkReferenceDynamicPltCfa
import LinkReferenceDynamicRuntimeBindings
import LinkReferencePropertyProofs

/-! Execute the split PLT's two frame programs on loaded bytes. A
JUMP_SLOT starts at its own push, while the bound entry just jumps.
The pushed index and both PC-relative destinations survive binding. -/
namespace LinkReference.Dynamic.RuntimeCompare
open Relr.Elf
open Relr.Dynamic.PltX86 (rip)
open Relr.Dynamic.Runtime (Call Record)
open TlsCompare (initial)
variable {x : Subject} {b : ByteArray} {s : Scan x b}

private theorem unchanged (t : Schedule s) (calls : List Call) {p n q k v : Nat}
    (stable : Stable s.obj s.rows p n) (start : p ≤ q) (stop : q+k ≤ p+n)
    (eq : peek k (initial s.obj) q = v) : peek k (t.mem calls) q = v :=
  (congrArg Relr.value (preserved t calls stable start stop)).trans eq

theorem coldSlot (t : Schedule s) (calls : List Call) (bias : Nat)
    (enabled : x.job.ibt = true) {first r : Record} {i : Nat}
    (head : first ∈ (Ibt.jumps s.rows).head?) (hit : (Ibt.jumps s.rows)[i]? = some r) :
    let p := peek 8 (initial s.obj) first.offset - 16
    let q := p+16*(i+1)
    let m := t.mem calls
    peek 8 (initial s.obj) r.offset = q ∧ peek 4 m q = 0xfa1e0ff3 ∧
    peek 1 m (q+4) = 0x68 ∧ peek 4 m (q+5) = i ∧ i < 2^31 ∧
    peek 1 m (q+9) = 0xe9 ∧ rip (bias+(q+10+4)) (peek 4 m (q+10)) = bias+p ∧
    ∃ g ∈ s.obj.dir.ts.lookup 3, TlsStub.Reserved s.obj s.rows (width s.obj) g 24 ∧
      peek 8 (initial s.obj) g = s.obj.dir.dyn.vaddr ∧ peek 16 (initial s.obj) (g+8) = 0 ∧
      peek 2 m p = 0x35ff ∧
      rip (bias+(p+2+4)) (peek 4 m (p+2)) = bias+(g+8) ∧ peek 2 m (p+6) = 0x25ff ∧
      rip (bias+(p+8+4)) (peek 4 m (p+8)) = bias+(g+16) := by
  obtain ⟨_,code,⟨g,has,push,link,jmp,resolver,_,reserved,base,zero⟩,slots⟩ :=
    s.protection.2 enabled first head
  obtain ⟨word,mark,op,index,small,jump,back,_⟩ :=
    slots (i,r) (List.mk_mem_indexed_iff_getElem?.mpr hit)
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have safe := code.2.2.2.2
  dsimp only
  refine ⟨word,unchanged t calls safe ?_ ?_ mark,unchanged t calls safe ?_ ?_ op,
    unchanged t calls safe ?_ ?_ index,small,unchanged t calls safe ?_ ?_ jump,
    relative t calls bias safe ?_ ?_ back,g,has,reserved,base,zero,unchanged t calls safe ?_ ?_ push,
    relative t calls bias safe ?_ ?_ link,unchanged t calls safe ?_ ?_ jmp,
    relative t calls bias safe ?_ ?_ resolver⟩ <;> omega

namespace Application
open Relr.Dynamic.Mixed (Image)

/-- Each nonempty descriptor list is decoded from a unique, read-only
PT_GNU_PROPERTY, including when the section table is absent. -/
def Published (o : Image) (rows : LinkProperty.Rows) :=
  if rows.isEmpty then (loads o.src.bytes).filter PropertyAudit.property = []
  else ∃ p, (loads o.src.bytes).filter PropertyAudit.property = [p] ∧
    PropertyAudit.Valid o.src.bytes p ∧
    LinkProperty.decode o.src.bytes p.segment.offset p.segment.filesz = .ok rows

private theorem published {o : Image} {rows : LinkProperty.Rows} (ok : Ibt.Advertised rows o) :
    Published o rows := by
  have read := ok.1
  cases eq : PropertyAudit.program rows o.src.bytes with
  | error e => simp [eq,Except.toOption] at read
  | ok result =>
    have success := eq
    unfold PropertyAudit.program at eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    dsimp only at eq
    unfold Published
    split at eq
    · rename_i empty
      obtain ⟨_,yes,_⟩ := LinkObjects.bind_read eq
      have h := LinkObjects.checked yes
      simp [empty] at h ⊢
      exact h.1
    rename_i nonempty
    simp only [nonempty]
    split at eq
    case h_2 => cases eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    obtain ⟨_,_,eq⟩ := LinkObjects.bind_read eq
    cases eq
    obtain ⟨p,single,matchSeg,valid,words⟩ := PropertyAudit.observed success
    exact ⟨p,single,valid,by rwa [matchSeg]⟩

theorem sameProperties {p : Pair x b} (ok : Agreement p) {o : Image} {i : Nat}
    (row : ok.left.libs[i]? = some o) :
    ∃ other rows, ok.right.libs[i]? = some other ∧ o.dir.soname = other.dir.soname ∧
      Published o rows ∧ Published other rows := by
  obtain ⟨other,pos,name,rows,_,l,r⟩ :=
    ok.properties.2 (i,o) (List.mk_mem_indexed_iff_getElem?.mpr row)
  exact ⟨other,rows,pos,name,published l,published r⟩

end Application

namespace Unwind
open Frames.Cfa (Words return_slot)
open Compare.Unwind (pltCodeFor pltExpression splitRow)
variable {f : Frame}

/-- All unmatched frames of a protected shared library are extra
PLT frames, with the ordinary CIE supplying the saved RIP slot. -/
theorem protectedFrame {p : Pair x b} (a : Alignment p)
    (live : f ∈ a.right.frames) (extra : f ∉ (a.hits.map (·.second)).map Visit.frame)
    (dso : x.job.startup = none) (plain : helpers x = []) (ibt : x.job.ibt = true)
    (t : Schedule p.right) (calls : List Call) :
    let bytes := Relr.Store.read (t.mem calls) f.cie (f.kind.bytes f.cie).length
    f.kind = .regular ∧
    Frames.Cfa.decode (bytes.drop 17) = some [.define 7 8,.save 16 (.slot (-8))] ∧
    (Split f p.right.obj p.right.rows ∨ BoundEntries f p.right.obj p.right.rows) := by
  obtain ⟨_,other⟩ := (a.second.2.2 f live).resolve_left extra
  have gen := other.resolve_right (by simp [plain])
  cases kind : f.kind with
  | regular =>
    have standard := loadedInitial a.right t calls live (by simp [kind])
    refine ⟨rfl,?_,?_⟩
    · simpa only [kind,ite_true] using standard
    · simpa only [Generated,kind,ibt,ite_true] using gen
  | startup => simp [Generated,kind,dso] at gen
  | handler => simp [Generated,kind] at gen

theorem splitCaller (d : Catalog s) (t : Schedule s) (calls : List Call)
    (live : f ∈ d.frames) (split : Split f s.obj s.rows)
    {i bias : Nat} (stub : 16 ≤ i) (inside : i < f.row.span.size)
    {sp pc : Nat} (regs mem : Words) (rsp : regs 7 = some sp)
    (ip : regs 16 = some (bias+f.row.span.start+i))
    (stack : sp+16 < 2^64) (inst : bias+f.row.span.start+i < 2^64)
    (aligned : bias%16 = 0) (saved : mem (sp + if i%16 ≥ 9 then 8 else 0) = some pc) :
    LinkObjects.Unwind.search d.index.rows (bias+f.row.span.start+i-bias) = some f.row ∧
    (f.rule (t.mem calls) i).bind (·.caller regs mem) =
      some (sp + if i%16 ≥ 9 then 16 else 8,pc) := by
  obtain ⟨_,ops,align,_⟩ := split
  obtain ⟨_,_,decoded,_⟩ := loadedProgram d t calls bias live
  refine ⟨(lookup d live bias _ (by omega)).mpr (by omega),?_⟩
  have cfa := pltExpression 9 (by decide) ⟨regs,mem,none⟩ rfl rsp ip stack inst
  rw [Nat.add_mod (bias+f.row.span.start) i,Nat.add_mod bias,aligned,align] at cfa
  simp only [Nat.zero_add,Nat.zero_mod,Nat.mod_mod] at cfa
  rw [Frame.rule,decoded,← ops,splitRow stub inside,Option.bind_some]
  apply return_slot (r := {Frames.Cfa.initial with offset := 24, frame := some (pltCodeFor 9)}) rfl cfa
  · split <;> omega
  · rw [show sp + (if i%16 ≥ 9 then 16 else 8) - 8 =
        sp + (if i%16 ≥ 9 then 8 else 0) by split <;> omega]
    exact saved

private theorem simpleCaller {regs mem : Words} {sp pc offset : Nat} (rsp : regs 7 = some sp)
    (room : 8 ≤ offset) (stack : sp+offset < 2^64) (saved : mem (sp+offset-8) = some pc) :
    ({Frames.Cfa.initial with offset := offset} : Frames.Cfa.Row).caller regs mem =
      some (sp+offset,pc) := by
  have cfa : ({Frames.Cfa.initial with offset := offset} : Frames.Cfa.Row).cfa regs mem =
      some (sp+offset) := by
    have lo : 0 ≤ (sp : Int)+offset := by omega
    have hi : (sp : Int)+offset < 2^64 := by omega
    have eq : ((sp : Int)+offset).toNat = sp+offset := by omega
    have shift : Frames.Cfa.shifted sp offset = some (sp+offset) := by
      simp only [Frames.Cfa.shifted,guard,lo,hi,and_self,ite_true,eq]
      rfl
    rw [Frames.Cfa.Row.cfa]
    simp only [Frames.Cfa.initial,rsp,bind,Option.bind]
    exact shift
  exact return_slot (r := {Frames.Cfa.initial with offset := offset}) rfl cfa (by omega) saved

theorem headerCaller (d : Catalog s) (t : Schedule s) (calls : List Call) (bias : Nat)
    (live : f ∈ d.frames) (split : Split f s.obj s.rows)
    {i sp pc : Nat} (inside : i < 16)
    (regs mem : Words) (rsp : regs 7 = some sp) (stack : sp+24 < 2^64)
    (saved : mem (sp + if 6 ≤ i then 16 else 8) = some pc) :
    LinkObjects.Unwind.search d.index.rows (bias+f.row.span.start+i-bias) = some f.row ∧
    (f.rule (t.mem calls) i).bind (·.caller regs mem) =
      some (sp + if 6 ≤ i then 24 else 16,pc) := by
  obtain ⟨room,ops,_⟩ := split
  have size : 16 ≤ f.row.span.size := by
    split at room <;> omega
  obtain ⟨_,_,decoded,_⟩ := loadedProgram d t calls bias live
  refine ⟨(lookup d live bias _ (by omega)).mpr (by omega),?_⟩
  rw [Frame.rule,decoded,← ops,Compare.Unwind.headerRow inside size,Option.bind_some]
  by_cases h : 6 ≤ i
  · simp only [h,ite_true] at saved ⊢
    exact simpleCaller (offset := 24) rsp (by decide) stack
      (by rwa [show sp+24-8 = sp+16 by omega])
  · simp only [h,ite_false] at saved ⊢
    exact simpleCaller (offset := 16) rsp (by decide) (by omega)
      (by rwa [show sp+16-8 = sp+8 by omega])

theorem boundCaller (d : Catalog s) (t : Schedule s) (calls : List Call) (bias : Nat)
    (live : f ∈ d.frames) (bound : BoundEntries f s.obj s.rows)
    {i sp pc : Nat} (inside : i < f.row.span.size)
    (regs mem : Words) (rsp : regs 7 = some sp)
    (stack : sp+8 < 2^64) (saved : mem sp = some pc) :
    LinkObjects.Unwind.search d.index.rows (bias+f.row.span.start+i-bias) = some f.row ∧
    (f.rule (t.mem calls) i).bind (·.caller regs mem) = some (sp+8,pc) := by
  obtain ⟨_,_,decoded,_⟩ := loadedProgram d t calls bias live
  refine ⟨(lookup d live bias _ (by omega)).mpr (by omega),?_⟩
  have empty : Frames.Cfa.lookup [] f.row.span.size i = some Frames.Cfa.initial := by
    simp [Frames.Cfa.lookup,guard,Frames.Cfa.interpret,Frames.Cfa.State.find,Frames.Cfa.State.rows,inside]
  rw [Frame.rule,decoded,bound.1,Option.bind_some,empty,Option.bind_some]
  exact simpleCaller (offset := 8) rsp (by decide) stack (by simpa using saved)

end Unwind
end LinkReference.Dynamic.RuntimeCompare
