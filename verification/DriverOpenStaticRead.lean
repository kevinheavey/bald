import DriverOpenStaticHeaders
import SystemLinkMeaning

/-! Open the writer's bytes with the system claim's own reader. An empty
startup range has two equal endpoints. It need not be mapped. -/
namespace DriverOpenStatic
open Relr Relr.Elf Relr.Mapping LinkReference SystemLink SystemLink.Meaning

variable {b : ByteArray}

private theorem usual : Format.number {} = number := rfl

private theorem Headers.rows (h : Headers b) :
    let f := Machine.x86.format
    let start := (f.programs b).1
    let count := (f.programs b).2
    let rows := (List.range count).map fun i => f.readProgram b (start+f.program*i)
    let row := fun (p : Format.Program) => (⟨p.kind,p.offset,p.addr,p.filesz,p.memsz⟩ : Mapping.Segment)
    (rows.map fun p => (row p,p.flags,p.align)).map (·.1) = segments b := by
  have stride := (of_decide_eq_true h.bounded).2.1
  simp only [Machine.format,Format.programs,Format.header,Format.address,usual,segments,loads,
    List.map_map,Nat.reduceAdd]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply,readProgram,stride,Nat.mul_comm i 56]
  simp only [Format.readProgram,Format.program,usual,header]
  rfl

attribute [local irreducible] number in
private theorem Headers.sectionTable (h : Headers b) :
    let f := Machine.x86.format
    (f.sections b == 0 || f.sections b+f.section_*f.sectionCount b ≤ b.size) = true := by
  simp only [Machine.format,Format.sections,Format.tableField,Format.sectionCount,Format.header,
    Format.section_,Format.address,usual,Nat.reduceMul,Nat.reduceAdd,Nat.reduceSub]
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases zero : number b 40 8 = 0
  · exact .inl zero
  right
  have fit := h.sections.resolve_left zero
  simpa [zero,Nat.add_assoc] using fit

private def Returns (x : Result α) (p : α → Prop) : Prop := ∃ a, x = .ok a ∧ p a

private theorem step {x : Result α} {f : α → Result β} {p : β → Prop} (a : α)
    (ok : x = .ok a) (rest : Returns (f a) p) : Returns (x >>= f) p := by
  rw [ok]
  exact rest

private theorem guardStep {test : Bool} {reason : String} {f : Unit → Result α} {p : α → Prop}
    (ok : test = true) (rest : Returns (f ()) p) : Returns (require test reason >>= f) p :=
  step () (CoreLink.require_ok.mpr ok) rest

private theorem through {x : Result α} {f : α → Result β} {p : β → Prop} (q : α → Prop)
    (first : Returns x q) (rest : ∀ a, q a → Returns (f a) p) : Returns (x >>= f) p := by
  obtain ⟨a,ok,ha⟩ := first
  exact step a ok (rest a ha)

def EmptyView (b : ByteArray) (v : View) : Prop :=
  v.machine = .x86 ∧ v.segments = segments b ∧ v.tags = [] ∧ v.entries = []

theorem Headers.read (h : Headers b) (a : Nat) :
    ∃ v, View.read b .x86 (some (a,a)) = .ok v ∧ EmptyView b v := by
  unfold View.read
  apply through (EmptyView b)
  · have bounds := of_decide_eq_true h.bounded
    apply guardStep
    · simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
      exact ⟨⟨⟨bounds.1,h.ident⟩,h.machine⟩,bounds.2.1⟩
    dsimp only
    apply guardStep
    · exact decide_eq_true bounds.2.2.2.1
    rw [h.rows]
    apply guardStep h.layout
    rw [h.noDynamic]
    apply guardStep
    · simp
    rw [ite_eq_left (show (a == a) = true by simp)]
    -- Empty startup and no tags give no direct or packed table.
    apply step ([],none) rfl
    apply step none rfl
    dsimp only [payload]
    rw [show (if (Machine.x86.format == {}) = true then readIncremental [] else
      some (readWire Machine.x86.word Machine.x86.format.big [])) = some [] from by decide]
    -- No packed entries, main table, jump table or version names.
    apply step [] rfl
    apply step none rfl
    apply step none rfl
    apply step ([],[],[]) rfl
    apply guardStep h.sectionTable
    exact ⟨_,rfl,rfl,rfl,rfl,rfl⟩
  · intro v facts
    obtain ⟨machine,segs,tags,entries⟩ := facts
    have order : Compare.ordered (v.spans b) = true := by
      unfold View.spans View.writes View.eager
      rw [tags,entries]
      simp [Compare.ordered]
    rw [ite_eq_left (by simp [machine,segs,h.layout,order])]
    exact ⟨_,rfl,machine,segs,tags,entries⟩

theorem Headers.opened (h : Headers b) (a : Nat) :
    ∃ f, File.open b (some (a,a)) = .ok f ∧ f.bytes = b ∧ EmptyView b f.view := by
  obtain ⟨v,read,seen⟩ := h.read a
  unfold File.open
  split
  · rename_i w ok
    rw [read] at ok
    cases ok
    exact ⟨_,rfl,rfl,seen⟩
  · rename_i e err
    rw [read] at err
    cases err

end DriverOpenStatic
