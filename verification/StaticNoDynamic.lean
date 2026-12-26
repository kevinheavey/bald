import SystemLinkMeaning

/-! Stream 124 for fixed-address executables. With no PT_DYNAMIC, startup code
can still apply relocations. The empty range is the case without resolvers. -/
namespace SystemLink.Meaning.StaticNoDynamic
open Case

set_option maxHeartbeats 1000000 in
theorem startup {b : ByteArray} {f : File} {first stop : Nat}
    (opened : File.open b (some (first,stop)) = .ok f) :
    f.view.segments.filter (·.kind == 2) = [] ∧ f.view.tags = [] ∧
    f.view.versions = [] ∧ (first = stop → f.view.entries = []) := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  unfold View.read at read
  obtain ⟨w,parsed,read⟩ := CoreLink.bind_ok.mp read
  split at read
  case isFalse => cases read
  cases read
  dsimp only
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  dsimp only at parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case h_1 => contradiction
  case h_3 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
  rename_i a z absent eq
  cases eq
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case' isFalse =>
    split at parsed
    case h_2 => obtain ⟨_,no,_⟩ := CoreLink.bind_ok.mp parsed; cases no
  all_goals
    obtain ⟨_,pair,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases pair
    obtain ⟨_,packed,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases packed
    split at parsed
    case h_2 => cases parsed
    rename_i sites decoded
    rw [ite_eq_left (by decide),Relr.Elf.payload,Relr.readIncremental] at decoded
    simp [Relr.readWords,Relr.checked] at decoded
    cases decoded
    obtain ⟨_,loop,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases loop
    obtain ⟨_,main,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases main
    obtain ⟨_,jumps,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases jumps
    obtain ⟨_,names,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases names
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases parsed
    refine ⟨absent,rfl,rfl,fun same => ?_⟩
    first | rfl | simp_all

/-- Absence of the segment excludes the loader branch of a successful open.
An empty directory alone would also allow a segment containing DT_NULL. -/
theorem absent {b : ByteArray} {f : File} {range : Option (Nat × Nat)}
    (opened : File.open b range = .ok f) (noneFound : f.view.segments.filter (·.kind == 2) = []) :
    f.view.tags = [] ∧ f.view.versions = [] := by
  match range with
  | some (a,z) => exact ⟨(startup opened).2.1,(startup opened).2.2.1⟩
  | none =>
    unfold File.open at opened
    split at opened
    case h_2 => cases opened
    rename_i v read
    cases opened
    obtain ⟨s,one,_⟩ := View.read_dynamic read
    change v.segments.filter (·.kind == 2) = [] at noneFound
    rw [one] at noneFound
    contradiction

/-- Zero-sized contributions, including priority suffixed sections, take
no space. If both linker symbols exist they must denote the same address. -/
structure EmptyArrays (c : Case) : Prop where
  empty : ∀ t ∈ arrays, ∀ i < c.program.atoms.size,
    outputName c.program.atoms[i]!.data.name = "." ++ t.1 → c.program.atoms[i]!.data.size = 0
  bounds : ∀ t ∈ arrays, ∀ a b, c.places.edge[s!"__{t.1}_start"]? = some a →
    c.places.edge[s!"__{t.1}_end"]? = some b → a = b

theorem constructors {c : Case} (tags : c.view.tags = []) (h : EmptyArrays c) :
    c.startsAndStops = true := by
  rw [startsAndStops,List.all_eq_true]
  rintro ⟨name,start,len⟩ mem
  have partsEmpty : c.parts (fun d => outputName d.name == "." ++ name) = some [] := by
    unfold parts
    have empty : (List.range c.program.atoms.size).filter (fun i =>
        let d := c.program.atoms[i]!.data
        d.size != 0 && outputName d.name == "." ++ name) = [] := by
      rw [List.filter_eq_nil_iff]
      intro i hi
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      exact fun ⟨nz,eq⟩ => nz (h.empty _ mem i (List.mem_range.mp hi) eq)
    rw [empty]
    simp
  dsimp only
  rw [partsEmpty,tags]
  cases left : c.places.edge[s!"__{name}_start"]? <;>
    cases right : c.places.edge[s!"__{name}_end"]? <;> try rfl
  rw [h.bounds _ mem _ _ left right]
  simp [constructed,inTurn,fills]

end SystemLink.Meaning.StaticNoDynamic
