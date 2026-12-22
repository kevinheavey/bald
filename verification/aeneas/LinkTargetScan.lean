import LinkTargetSearch
import LinkTargetIndexed
import LinkTargetBounds

/-! A byte-driven implementation of the retained name trait. Use it
with no changed definitions or imports and no escaping data. -/
open Aeneas Aeneas.Std Result
open LinkLayout LinkObjects Relr.Elf Relr.Elf.Objects LinkPlan LinkResolve
open LinkReference.Extracted
namespace LinkReference.Binding
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def collect (out : ByteArray) (f : FileInfo) (spelling : Bytes) : List Nat → Result (List Sym)
  | [] => ok []
  | i :: rest => do
    let found ← probe out f spelling i
    let more ← collect out f spelling rest
    ok (found.toList ++ more)

/-- As in the production map, a second hit means ambiguous. -/
def lookupFile (out : ByteArray) (spelling : Bytes) : Result (Option Sym) := do
  match readInfoAs 8 2 out with
  | .error _ => fail .arrayOutOfBounds
  | .ok f =>
    let matches' ← collect out f spelling (List.range f.symbols.size)
    match matches' with
    | [g] => ok (some g)
    | _ => ok none

def staticImage (out : ByteArray) (spelling : Bytes) : Query where
  C := Unit
  G := ByteArray
  I := Unit
  F := Unit → Result Bool
  changed := ⟨fun _ _ => ok none⟩
  globals := ⟨lookupFile⟩
  imports := ⟨fun _ _ => ok none,fun _ _ => ok none⟩
  callback := BuiltinFn ..
  context := ⟨(),out,()⟩
  escape := fun _ => ok false
  key := spelling
  bases := Slice.from [] (by simp)

variable {r : Request} {j : Job} {out : ByteArray}

theorem collect_exact (ready : prepare r = .ok j) (file : Executable j out)
    (fits : out.size ≤ Std.Usize.max) (spelling : Bytes)
    {indices : List Nat} (distinct : indices.Nodup)
    (valid : ∀ i ∈ indices, i < (outputTables j).decoded.symbols.size) :
    ∃ rows, collect out (outputTables j).decoded spelling indices = ok rows ∧
      rows.length ≤ 1 ∧ ∀ g, g ∈ rows ↔ ∃ i ∈ indices, Hit j out spelling i g := by
  induction indices with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons i rest ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp distinct
    obtain ⟨bound,inside⟩ := List.forall_mem_cons.mp valid
    obtain ⟨x,read,one⟩ := probe_exact ready file fits bound spelling
    obtain ⟨xs,more,few,later⟩ := ih unique inside
    refine ⟨x.toList ++ xs,by rw [collect,read,bind_ok,more,bind_ok],?_,?_⟩
    · cases x with
      | none => exact few
      | some g =>
        cases xs with
        | nil => simp
        | cons h hs =>
          obtain ⟨k,m,other⟩ := (later h).mp List.mem_cons_self
          have eq := (Hit.unique ready file fits ((one g).mp rfl) other).1
          exact False.elim (absent (eq.symm ▸ m))
    · intro g
      simp only [List.mem_append,Option.mem_toList,one,later,List.mem_cons]
      constructor
      · rintro (here | ⟨k,mem,found⟩)
        · exact ⟨i,.inl rfl,here⟩
        · exact ⟨k,.inr mem,found⟩
      · rintro ⟨k,rfl | mem,hit⟩
        · exact .inl hit
        · exact .inr ⟨k,mem,hit⟩

theorem lookup_file_exact (ready : prepare r = .ok j) (file : Executable j out)
    (fits : out.size ≤ Std.Usize.max) (spelling : Bytes) :
    ∃ answer, lookupFile out spelling = ok answer ∧
      ∀ g, answer = some g ↔ ImageGlobal j out spelling g := by
  obtain ⟨rows,read,few,hits⟩ := collect_exact ready file fits spelling
    (List.nodup_range (n := (outputTables j).decoded.symbols.size)) (by simp)
  have eq (g) : g ∈ rows ↔ ImageGlobal j out spelling g := by
    simp only [hits,List.mem_range,Hit,ImageGlobal]
    exact exists_congr fun _ => ⟨fun h => h.2,fun h => ⟨h.1,h⟩⟩
  simp only [lookupFile,readback ready file,read,bind_ok]
  cases rows with
  | nil => exact ⟨none,rfl,fun g => by simp [← eq]⟩
  | cons g rest =>
    cases rest with
    | nil => exact ⟨some g,rfl,fun h => by simp [← eq,eq_comm]⟩
    | cons => simp at few

theorem unchanged (ready : prepare r = .ok j) (file : Executable j out)
    (fits : out.size ≤ Std.Usize.max) (spelling : Bytes) :
    Unchanged j out (staticImage out spelling) := by
  refine ⟨rfl,rfl,?_,rfl,(within_iff _).mpr (.inr rfl)⟩
  obtain ⟨answer,run,exact'⟩ := lookup_file_exact ready file fits spelling
  refine ⟨answer,run,?_⟩
  cases answer with
  | none =>
    intro g h
    have bad := (exact' g).mpr h
    contradiction
  | some g => exact (exact' g).mp rfl

theorem scan_bytes {a : Site} {k : Nat}
    (ready : prepare r = .ok j) (file : Executable j out) (host : InMemory r)
    (fits : out.size ≤ Std.Usize.max)
    (live : a ∈ sites j.source (oracle j.source.input)) (named : a.key = some k) (ext : external k) :
    ∃ ms p idx b f sec pos s spelling, r.members = .ok ms ∧ p ∈ j.parts ∧
      Origin (r.regular ++ ms) p idx b f sec ∧ Rela b f sec pos ∧
      Reads b f (number b (pos+12) 4) s spelling ∧
      k = key (spelling.val.map UScalar.val) ∧ a.owner = p.block.id ∧
      number b (pos+12) 4 < f.symbols.size ∧
      a.offset = LinkLegacy.destination b f sec pos ∧ kindOf (number b (pos+8) 4) = .ok a.kind ∧
      a.addend = signed64 (number b (pos+16) 8) ∧
      ∀ u : Use, s.shndx ≠ 65521#u32 → s.shndx ≠ 65522#u32 →
        4 ≤ a.kind.form.width → u.operand = operand (layout j) p.size a →
        u.context.pie = false → (u.kind = .size32 → u.context.lld = false) →
        u.buffer.val.length + 8 ≤ Std.Usize.max →
        Stores out (layout j) a (staticImage out spelling) s u := by
  obtain ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,origin,row,read,nm,owner,valid,off,code,add,agree⟩ :=
    indexed_bytes ready file host fits live named ext
  refine ⟨ms,p,idx,b,f,sec,pos,s,spelling,archive,mem,origin,row,read,nm,owner,valid,off,code,add,?_⟩
  intro u ordinary storage
  exact agree (staticImage out spelling) u ordinary storage (unchanged ready file fits spelling)

end LinkReference.Binding
