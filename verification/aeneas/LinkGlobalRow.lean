import LinkReferenceWinnerRow
import LinkLocalFind
import LinkTargetPhysical

/-! Decode the winning row with the generated Rust ELF reader. Its
section and value determine the input to the two assignment paths. -/
open Aeneas Aeneas.Std Result Relr.Extracted.Reader
open LinkLayout LinkObjects LinkPlan LinkResolve Relr.Elf Relr.Elf.Objects
namespace LinkReference.GlobalValue
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def base (l : Layout) (x : Winning.Row) (sec : Nat) :=
  (atId l (sec + LinkIndex.stride * x.file)).address

structure Input (x : Winning.Row) (s : Binding.Sym) (spelling : Binding.Bytes) : Prop where
  valid : x.index < Batch.count x.obj
  narrow : x.index < 2^32
  size : x.bytes.size ≤ Std.Usize.max
  read : Binding.Reads x.bytes x.obj x.index s spelling
  kind : s.info.val % 16 ≤ 3

structure Ordinary (l : Layout) (x : Winning.Row) (s : Binding.Sym) (sec : Nat) : Prop where
  field : Binding.SectionField (Binding.extra x.bytes x.obj) x.index s.shndx.val sec
  positive : 0 < sec
  slot : sec < x.obj.sections.size
  inside : x.obj.sections.size < 2^32
  small : base l x sec + s.value.val + s.size.val < 2^47

theorem decode (idx : Nat) {b : ByteArray} {f : FileInfo} {i : Nat} {t : Objects.Symbol}
    (limit : b.size ≤ Std.Usize.max) (read : readInfoAs 8 1 b = .ok f) (row : f.symbols[i]? = some t)
    (fit : i < 2^32) (kind : t.kind ≤ 3) :
    ∃ s key, Input ⟨idx,b,f,i⟩ s key ∧ Binding.SameSymbol s key t ∧
      Binding.SectionField (Binding.extra b f) i s.shndx.val t.sect := by
  obtain ⟨s,key,decoded,same,field,valid⟩ := Binding.read_projected limit read row
  exact ⟨s,key,⟨valid,fit,limit,decoded,by rw [same.info]; exact kind⟩,same,field⟩

/-- Preserve the raw tag and the effective section number. Only the
raw tag decides whether the direct fast path can be used. -/
theorem recovered {r : Request} {j : Job} {l : Layout} {out : ByteArray} {a : Site} {k : Nat} {d : Defn}
    (ok : prepare r = .ok j) (image : Implements j l out) (host : Binding.InMemory r)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k)
    (win : lookup j.source.input k = some d) (raw : Winning.physical d) :
    ∃ x s spelling, Winning.locate r d = some x ∧ Input x s spelling ∧ s.size.val = d.size ∧
      ((s.shndx.val = shnAbs ∧ target l d = s.value.val) ∨
       (∃ sec, Ordinary l x s sec ∧ target l d = base l x sec + s.value.val)) := by
  obtain ⟨ms,idx,b,f,i,t,archive,member,read,hit,row,fit,rfl,kind,range⟩ :=
    Winning.found ok image live named win raw
  have limit := host ms archive b (List.mem_iff_getElem?.mpr ⟨idx,member⟩)
  obtain ⟨s,key,input,same,field⟩ := decode idx limit read row fit kind
  refine ⟨_,s,key,hit,input,same.size,?_⟩
  rcases range with ⟨abs,eq⟩ | ⟨pos,inside,range⟩
  · exact .inl ⟨same.sect.absolute abs,eq.trans same.value.symm⟩
  · refine .inr ⟨t.sect,⟨field,pos,inside,(tables read).2.1,?_⟩,?_⟩
    · rw [same.value,same.size]
      exact range
    · rw [same.value]; rfl

end LinkReference.GlobalValue
