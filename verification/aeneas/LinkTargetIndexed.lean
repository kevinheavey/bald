import LinkTargetLocal
import LinkTargetImage
import LinkTargetPhysical

/-! The retained map may choose any eligible row under the requested
name. It must answer every query, including names that are absent.
No symbol index, value, size or existence assumption is needed. -/
open Aeneas Aeneas.Std Result
open LinkPlan LinkResolve LinkLayout LinkObjects
open LinkReference.Extracted Relr.Elf

namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def Indexed (j : Job) (out : ByteArray) (q : Query) : Prop :=
  ∃ answer, q.globals.named q.context.globals q.key = ok answer ∧
    match answer with
    | some g => ImageGlobal j out q.key g
    | none => ∀ g, ¬ ImageGlobal j out q.key g

structure Unchanged (j : Job) (out : ByteArray) (q : Query) : Prop where
  preempt : q.imports.preemptible q.context.imports q.key = ok none
  own : q.changed.named q.context.changed q.key = ok none
  table : Indexed j out q
  fallback : q.imports.get q.context.imports q.key = ok none
  bound : Within q

variable {r : Request} {j : Job} {out : ByteArray} {a : Site} {k : Nat}

/-- Non-absolute external uses go through the retained image lookup.
This covers resolved and undefined weak names with the same index
contract, even in the presence of local symbols with the same name. -/
theorem indexed_bytes (ok : prepare r = .ok j) (file : Executable j out) (host : InMemory r)
    (fits : out.size ≤ Std.Usize.max)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k) (ext : external k) :
    ∃ ms p idx b f sec pos s spelling, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Rela b f sec pos ∧
      Reads b f (number b (pos+12) 4) s spelling ∧
      k = key (spelling.val.map UScalar.val) ∧ a.owner = p.block.id ∧
      number b (pos+12) 4 < f.symbols.size ∧
      a.offset = number b pos 8 ∧ kindOf (number b (pos+8) 4) = .ok a.kind ∧
      a.addend = signed64 (number b (pos+16) 8) ∧
      ∀ (bindings : Query) (u : Use), let q := { bindings with key := spelling }
        s.shndx ≠ 65521#u32 → s.shndx ≠ 65522#u32 →
        Unchanged j out q → u.operand = operand (layout j) p.size a →
        u.context.pie = false → (u.kind = .size32 → u.context.lld = false) →
        u.buffer.val.length + 8 ≤ Std.Usize.max → Stores out (layout j) a q s u := by
  obtain ⟨ms,p,idx,b,f,sec,pos,archive,mem,src,real,sym,row,owner,off,code,nm,add,flags⟩ :=
    site_origin ok live named
  have table := tables src.2.1
  obtain ⟨md,parsed,_⟩ := src.2.2.2.2.2.2.2.1
  have bounds := (declarations parsed).bounds _ sym row
  have global : sym.binding ≠ 0 := by
    intro loc
    rw [named,ite_eq_left loc,Option.some.injEq] at nm
    rw [nm,local_key] at ext
    contradiction
  rw [named,ite_eq_right global,Option.some.injEq] at nm
  obtain ⟨s,spelling,read,same⟩ := read_row
    (host ms archive _ (List.mem_iff_getElem?.mpr ⟨idx,src.1⟩)) table row
  have query : k = key (spelling.val.map UScalar.val) := by rwa [same.spelling]
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,src,real,read,query,owner,(Array.getElem?_eq_some_iff.mp row).choose,off,code,add,?_⟩
  intro bindings u q ordinary storage state args fixed mode small
  have contract := implements file (supported ok)
  obtain ⟨part,m,id,agree⟩ := image_agrees contract (supported ok) a k live named
  have eq := part_unique ok m mem (id.trans owner)
  subst part
  apply agree q s u _ args fixed mode small
  obtain ⟨answer,found,index⟩ := state.table
  have regular := (bounds.1.resolve_left global).2.ordinary
    (fun com => storage (UScalar.eq_of_val_eq (same.sect.trans com)))
  cases answer with
  | none =>
    have absent : lookup j.source.input k = none := by
      cases win : lookup j.source.input k with
      | none => rfl
      | some d =>
        obtain ⟨g,seen⟩ := (globals_exact ok file fits live named ext query).mp (by simp [win])
        exact False.elim (index g seen)
    rw [absent]
    rw [lookup_oracle] at absent
    have weak := (live_binding contract.2 live named).2 absent
    rw [flags] at weak
    simp only [weakZero,Bool.and_eq_true,beq_iff_eq] at weak
    exact absent_source same weak.1.1 weak.1.2 regular weak.2
      ⟨state.preempt,state.own,found,state.fallback⟩ _
  | some g =>
    obtain ⟨d,win,addr,size,normal⟩ := image_winner ok file fits index
    change lookup j.source.input (key (spelling.val.map UScalar.val)) = _ at win
    rw [← query] at win
    rw [win]
    have limit : sym.sect < 0xff00 := by
      by_cases zero : sym.sect = 0
      · rw [zero]; decide
      have defn : defines f sym := by simp [defines,global,zero]
      rcases (bounds.2 defn).2.2 with abs | ⟨sec,atSec,_⟩ | ⟨tag,_⟩
      · exact False.elim (ordinary (UScalar.eq_of_val_eq (same.sect.trans abs)))
      · exact Nat.lt_trans (Array.getElem?_eq_some_iff.mp atSec).choose table.2.1
      exact False.elim (storage (UScalar.eq_of_val_eq (same.sect.trans tag)))
    have ty := same.header.2.1.trans_le regular
    refine .retained _ ⟨ordinary_of_bounds (same.sect.trans_lt limit) (by omega),?_,?_⟩
      state.preempt state.own _ found state.bound normal addr size
    · intro h
      exact global (same.header.1.symm.trans (congrArg UScalar.val h))
    · intro h; rw [h] at ty; revert ty; decide

end LinkReference.Binding
