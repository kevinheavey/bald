import SystemLinkUnwindFile

/-! Join the comparison of a file with the check of its unwind information. -/
namespace SystemLink.Unwinding
open Std Relr.Dynamic.PltX86

/-- The file has the search table at `a`, where its headers say. Each row holds the distances of a
function and of its record from there. -/
def Indexed {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (a : Nat) : Prop :=
  ∃ g ∈ s.view.segments.find? (·.kind == 0x6474e550), g.vaddr = a ∧ ∃ p ∈ s.view.offset b a (12+8*s.table.size),
    s.Quiet a (12+8*s.table.size) ∧ g.filesz = 12+8*s.table.size ∧ Relr.Elf.number b p 4 = 0x3b031b01 ∧
    Relr.Elf.number b (p+8) 4 = s.table.size ∧ ∀ i ∈ List.range s.table.size,
      (fits (s.table[i]!).1 a ∧ Relr.Elf.number b (p+(12+8*i)) 4 = disp (s.table[i]!).1 a) ∧
      fits (s.table[i]!).2 a ∧ Relr.Elf.number b (p+(16+8*i)) 4 = disp (s.table[i]!).2 a

instance {x : Image} {m : Atoms x} {b : ByteArray} (s : Sight m b) (a) : Decidable (Indexed s a) := by
  unfold Indexed fits; infer_instance

/-- A file that compares equal to the plan and in which an unwinder finds what the inputs say. -/
structure Unwound {x : Image} (m : Atoms x) (ds : List (Described m)) {b : ByteArray} {f : Option Compare.Folding}
    (a : Compare.Agreement x b f) where
  sight : Sight m b
  view : sight.view = a.view
  /-- The sections are those that the comparison has found. -/
  placed : ∀ i base, sight.base i = some base → ∃ c ∈ a.report.contents, c.atom = i ∧ c.base = base
  /-- A static program can instead register its records when it starts. -/
  index : (∃ at_, Indexed sight at_) ∨ a.startup.isSome = true
  covers : Covers sight ds
  rows : ∀ row ∈ sight.table.toList, Explained sight ds row

/-- The file as the comparison left it. -/
def sight {x : Image} (m : Atoms x) {b : ByteArray} {f : Option Compare.Folding} (a : Compare.Agreement x b f) :
    Result {s : Sight m b // s.view = a.view ∧ ∀ i base, s.base i = some base → ∃ c ∈ a.report.contents, c.atom = i ∧ c.base = base} := do
  let usual ← CoreLink.need (a.view.machine = .x86) "unwind information needs an x86-64 file"
  let sorted ← CoreLink.need (Unwind.sorted a.table = true) "unsorted search table"
  let index : HashMap Nat Nat := a.report.contents.zipIdx.foldl (fun m (c,i) => m.insert c.atom i) {}
  let base := fun i => ((index[i]?).bind fun n => (a.report.contents[n]?).filter (·.atom == i)).map (·.base)
  return ⟨⟨a.view,a.reads,by rw [View.Usual,usual.down]; rfl,base,a.view.spans b,rfl,a.table,sorted.down⟩,rfl,fun i at_ h => by
    obtain ⟨c,h,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨h,same⟩ := Option.filter_eq_some_iff.mp h
    exact ⟨c,Array.mem_of_getElem? h,by simpa using same,eq⟩⟩

def unwound {x : Image} (m : Atoms x) (ds : List (Described m)) {b : ByteArray} {f : Option Compare.Folding}
    (a : Compare.Agreement x b f) : Result (Unwound m ds a) := do
  let ⟨s,view,placed⟩ ← sight m a
  let at_ := ((s.view.segments.find? (·.kind == 0x6474e550)).map (·.vaddr)).getD 0
  let index : PLift ((∃ at_, Indexed s at_) ∨ a.startup.isSome = true) ← if h : Indexed s at_ then pure ⟨.inl ⟨_,h⟩⟩ else do
    let own ← CoreLink.need _ "unsupported search table"
    pure ⟨.inr own.down⟩
  let all ← covers s ds
  let rows ← explained s ds
  return ⟨s,view,placed,index.down,all.down,rows.down⟩

end SystemLink.Unwinding
