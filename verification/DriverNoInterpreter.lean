import LinkReferenceHeaders
import SystemLinkMeaning

/-! The command decides whether this is a shared object. The program
headers independently decide whether the kernel invokes an interpreter. -/
namespace DriverNoInterpreter
open SystemLink SystemLink.Meaning Relr.Elf

variable {b : ByteArray} {range : Option (Nat × Nat)} {f : File} {c : Case}

/-- The four-byte p_type fields of the ELF64 program header table. -/
def NoInterp (b : ByteArray) : Prop :=
  ∀ i < number b 56 2, number b (number b 32 8 + 56*i) 4 ≠ 3

set_option maxHeartbeats 4000000 in
private theorem fields (opened : File.open b range = .ok f) :
    f.view.kind = number b 16 2 ∧ number b 54 2 = 56 ∧
    f.view.segments.map (·.kind) =
      (List.range (number b 56 2)).map (fun i => number b (number b 32 8 + 56*i) 4) ∧
    f.view.interp = (f.view.segments.find? (·.kind == 3)).map fun s =>
      (List.range (min s.filesz b.size)).map fun i => bytes b (s.offset+i) := by
  unfold File.open at opened
  split at opened
  case h_2 => cases opened
  rename_i v read
  cases opened
  unfold View.read at read
  obtain ⟨_,parsed,read⟩ := CoreLink.bind_ok.mp read
  split at read
  case isFalse => cases read
  cases read
  dsimp only
  obtain ⟨_,head,parsed⟩ := CoreLink.bind_ok.mp parsed
  have stride := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (CoreLink.require_ok.mp head)).2
  dsimp only at parsed
  iterate 2
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  -- The branches for startup relocations and PLT tables all return
  -- the same header projections. Discard the intermediate table results.
  generalize rows : List.map (fun i => Format.readProgram _ b _) _ = rs at parsed
  generalize segs : List.map _ (List.map _ rs) = ss at parsed
  split at parsed
  case h_3 => obtain ⟨_,failed,_⟩ := CoreLink.bind_ok.mp parsed; cases failed
  case h_1 =>
    iterate 2
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    obtain ⟨_,pair,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases pair
    dsimp only at parsed
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_2 => cases parsed
    iterate 2
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_4 => cases parsed
    case' h_3 =>
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      split at parsed
      case h_2 => cases parsed
    all_goals
      iterate 3
        obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
      cases parsed
      refine ⟨rfl,stride,?_,rfl⟩
      rw [← segs,← rows]
      simp only [List.map_map]
      rfl
  obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
  split at parsed
  case' isFalse =>
    split at parsed
    case h_2 => obtain ⟨_,failed,_⟩ := CoreLink.bind_ok.mp parsed; cases failed
  all_goals
    obtain ⟨_,pair,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases pair
    obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    split at parsed
    case h_2 => cases parsed
    iterate 5
      obtain ⟨_,_,parsed⟩ := CoreLink.bind_ok.mp parsed
    cases parsed
    refine ⟨rfl,stride,?_,rfl⟩
    rw [← segs,← rows]
    simp only [List.map_map]
    rfl

/-- Even an empty interpreter payload counts as a present PT_INTERP. -/
theorem noInterp_iff (opened : File.open b range = .ok f) :
    f.view.interp = none ↔ NoInterp b := by
  obtain ⟨_,_,kinds,interp⟩ := fields opened
  rw [interp,Option.map_eq_none_iff,List.find?_eq_none]
  have absent := congrArg (fun ks : List Nat => 3 ∉ ks) kinds
  simpa [List.mem_map,NoInterp] using iff_of_eq absent

/-- The same test on the static writer's header rows. Successful
opening supplies the stride used by LinkReference.readProgram. -/
theorem headers_iff (opened : File.open b range = .ok f) :
    f.view.interp = none ↔ ∀ h ∈ LinkReference.loads b, h.segment.kind ≠ 3 := by
  rw [noInterp_iff opened]
  have stride := (fields opened).2.1
  simp only [NoInterp,LinkReference.loads,List.forall_mem_map,List.mem_range,
    LinkReference.readProgram,stride,Relr.Elf.header,Nat.mul_comm 56]

theorem anchored (kind : c.options.kind ≠ .shared) : c.anchored = true := by
  simp [Case.anchored,Case.shared,kind]

theorem unloaded_iff (kind : c.options.kind ≠ .shared)
    (opened : File.open b range = .ok c.file) : c.loaded = false ↔ NoInterp b := by
  simp [Case.loaded,Case.shared,Case.view,kind,noInterp_iff opened]

/-- Exactly the command and file facts for a fixed static launch.
The startup range and any resolver entries are unrestricted. -/
structure Launch (c : Case) : Prop where
  exec : c.options.kind = .exec
  noLoader : c.options.interp = none
  kind : c.view.kind = 2
  interp : c.view.interp = none
  anchored : c.anchored = true
  unloaded : c.loaded = false

theorem launch (static : c.options.static = true) (opened : File.open b range = .ok c.file)
    (exec : number b 16 2 = 2) (absent : NoInterp b) : Launch c := by
  simp only [Options.static,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at static
  have program : c.options.kind ≠ .shared := by rw [static.1]; decide
  exact ⟨static.1,static.2,(fields opened).1.trans exec,(noInterp_iff opened).mpr absent,
    anchored program,(unloaded_iff program opened).mpr absent⟩

theorem Launch.alone (h : Launch c) : c.options.alone = true := by
  rw [Options.alone,h.exec,h.noLoader]; rfl

theorem Launch.first (h : Launch c) : c.first = true := by
  simp [Case.first,Case.shared,h.exec]

theorem Launch.exports (h : Launch c) : c.exports = true := by
  simp [Case.exports,h.unloaded]

theorem Launch.directory (h : Launch c) (tags : c.view.tags = []) : c.directory = true := by
  simp [Case.directory,Options.fileType,Options.static,h.exec,h.noLoader,h.kind,h.interp,tags]

end DriverNoInterpreter
