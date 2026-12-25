import ImageStage
import LayoutRelro
import RelroNames

/-! Bald protects what the claim about the layout says that only startup changes, and leaves out what changes later. It decides this by names and flags. -/
open Aeneas Aeneas.Std Result
open Relr.Dynamic Relr.Dynamic.Place Relr.Dynamic.Merge NameTests
namespace LayoutUse
open LoadStage RelroNames
open LayoutPlaces (Use)

/-- Data that only the loader and startup code write: the claim names them in `LayoutRooms.change` and `Table.change`. -/
def startup : List Name := [str ".preinit_array",str ".init_array",str ".fini_array",str ".data.rel.ro",str ".jcr",str ".dynamic",str ".got"]
/-- Names that RELRO protects in some links. -/
def reserved : List Name := always ++ plts ++ tables ++ ifuncs ++ others ++ got

theorem kept_startup {n : Name} {flags ty rank : Nat} {now lazy : Bool} (w : flags &&& 1 ≠ 0) (own : ¬(flags &&& 1024 ≠ 0 ∧ ty = 8))
    (settled : now = true ∨ lazy = false) (is : flags &&& 1024 ≠ 0 ∧ n ∉ tables ∨ n ∈ startup ∨ now = true ∧ n = str ".got.plt") :
    kept n flags ty rank now lazy = true := by
  have a : (flags &&& 1 != 0) = true := by simpa using w
  have b : (!(flags &&& 1024 != 0 && ty == 8)) = true := by
    rw [Bool.not_eq_true',Bool.and_eq_false_iff]
    by_cases h : flags &&& 1024 ≠ 0
    · exact .inr (by simpa using fun e => own ⟨h,e⟩)
    · exact .inl (by simpa using h)
  have c : (now || !lazy) = true := by rcases settled with rfl|rfl <;> simp
  have d : named n flags now = true ∧ tables.contains n = false := by
    rcases is with ⟨t,no⟩|m|⟨rfl,rfl⟩
    · exact ⟨by unfold named; simp [t],by simpa using no⟩
    · have : always.contains n = true ∧ tables.contains n = false := by
        revert n
        decide
      exact ⟨by unfold named; rw [this.1]; simp,this.2⟩
    · have : got.contains (str ".got.plt") = true ∧ tables.contains (str ".got.plt") = false := by decide
      exact ⟨by unfold named; rw [this.1]; simp,this.2⟩
  unfold kept
  rw [a,b,c,d.1,d.2]; simp

theorem kept_data {n : Name} {flags ty rank : Nat} {now lazy : Bool} (t : flags &&& 1024 = 0) (no : n ∉ reserved) :
    kept n flags ty rank now lazy = false := by
  simp only [reserved,List.mem_append,not_or] at no
  obtain ⟨⟨⟨⟨⟨a,b⟩,-⟩,d⟩,e⟩,f⟩ := no
  have c {l : List Name} (h : n ∉ l) : l.contains n = false := by simpa using h
  unfold kept named
  rw [c a,c b,c d,c e,c f,t]; simp

/-- What an output section is for, in the words of the claim, and what Bald knows of it. -/
inductive Known (now : Bool) (lazy : Bool) (limit : Nat) (s : Step.Section) : Use → Prop where
  | still {u : Use} : u.change = .never ∨ u.change = .free → Known now lazy limit s u
  /-- The slots of a lazy GOT are bound at the start, or there are none. -/
  | early {u : Use} : u.change = .early → s.flags.val &&& 1 ≠ 0 → now = true ∨ lazy = false →
      s.flags.val &&& 1024 ≠ 0 ∧ bytes s.name ∉ tables ∨ bytes s.name ∈ startup ∨ now = true ∧ bytes s.name = str ".got.plt" → Known now lazy limit s u
  | data {u : Use} : u.change = .always → s.flags.val &&& 1024 = 0 → bytes s.name ∉ reserved → Known now lazy limit s u
  /-- Slots that the program binds at the first call. The words before them are of the loader. -/
  | slots {u : Use} : u.change = .always → now = false → lazy = true → limit ≤ u.head → Known now lazy limit s u

theorem fits {uses : Nat → Use} {rules : DefaultCalls.Rules} {T : Step.Section → bald_layout_builtin_step.plain.Traits} {now lazy : Bool} {k : Nat} {s : Step.Section}
    (tests : bald_layout_builtin_step.relro.in_relro_for s now false = ok (T s).relro ∧ bald_layout_builtin_step.relro.has_lazy_header s = ok (T s).lazy)
    (slots : bald_layout_builtin_step.bald_output_section_bits.HostedInputs.lazy_binding_slots s.inputs = ok lazy) (plain : s.script_command = none)
    (own : LoadPlace.overlay s = false) (known : Known now lazy rules.lazy.val s (uses k)) : LayoutRelro.Fits uses rules T k s := by
  obtain ⟨lazy₁,is₁,b,run,rfl⟩ := kept_exact s now
  obtain rfl : lazy₁ = lazy := by simpa using is₁.symm.trans slots
  obtain ⟨lazy₂,is₂,h,run₂,isH⟩ := header_exact s plain
  obtain rfl : lazy₂ = lazy₁ := by simpa using is₂.symm.trans slots
  have relro : (T s).relro = kept (bytes s.name) s.flags.val s.sh_type.val s.rank.val now lazy₂ := by simpa using tests.1.symm.trans run
  have head : (T s).lazy = (got.contains (bytes s.name) && lazy₂ && s.sh_type.val != 8) := by
    have := tests.2.symm.trans run₂
    rw [← isH]; simpa using this
  have apart : ¬(s.flags.val &&& 1024 ≠ 0 ∧ s.sh_type.val = 8) := fun ⟨t,z⟩ => by
    refine (overlay_bits s).mp own ⟨?_,z⟩
    have e := Nat.and_two_pow s.flags.val 10
    cases x : s.flags.val.testBit 10
    · rw [x] at e; exact absurd e t
    · rfl
  constructor
  · intro c
    cases known with
    | still h => rcases h with h|h <;> rw [h] at c <;> cases c
    | early _ w settled is => rw [relro]; exact kept_startup w apart settled is
    | data h => rw [h] at c; cases c
    | slots h => rw [h] at c; cases c
  · intro c
    cases known with
    | still h => rcases h with h|h <;> rw [h] at c <;> cases c
    | early h => rw [h] at c; cases c
    | data _ t no =>
      refine ⟨by rw [relro]; exact kept_data t no,fun l => ?_⟩
      have : got.contains (bytes s.name) = false := by
        have : bytes s.name ∉ got := fun m => no (List.mem_append_right _ m)
        simpa using this
      rw [head,this] at l; simp at l
    | slots _ n l le =>
      subst n; subst l
      exact ⟨by rw [relro]; unfold kept; simp,fun _ => le⟩

/-- A section made from inputs has no slots. The claim decides by its name and its flags how it can change (`LayoutRooms.change`), and Bald agrees
unless the program has data of its own under a name that is reserved for startup code or the linker. -/
theorem from_inputs {now : Bool} {limit : Nat} {s : Step.Section} {u : Use} {p : SystemLink.Stages.LayoutPart}
    (name_ : bytes s.name = str (SystemLink.outputName p.name)) (writes : p.writes = s.flags.val.testBit 0) (thread : p.thread = s.flags.val.testBit 10)
    (own : SystemLink.outputName p.name ∈ [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"] ∨ str (SystemLink.outputName p.name) ∉ reserved)
    (same : u.change = SystemLink.Stages.LayoutRooms.change p) : Known now false limit s u := by
  have one : s.flags.val &&& 1 = if s.flags.val.testBit 0 then 1 else 0 := by
    have e := Nat.and_two_pow s.flags.val 0
    cases x : s.flags.val.testBit 0 <;> rw [x] at e <;> simpa using e
  have ten : s.flags.val &&& 1024 = if s.flags.val.testBit 10 then 1024 else 0 := by
    have e := Nat.and_two_pow s.flags.val 10
    cases x : s.flags.val.testBit 10 <;> rw [x] at e <;> simpa using e
  have c : SystemLink.Stages.LayoutRooms.change p = if (!p.writes) = true then .never else
      if (p.thread || [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"].contains (SystemLink.outputName p.name)) = true then .early else .always := rfl
  rw [c,writes,thread] at same
  generalize SystemLink.outputName p.name = n at name_ own same
  cases w : s.flags.val.testBit 0 with
  | false => rw [w] at same; exact .still (.inl (by simpa using same))
  | true =>
    have w' : s.flags.val &&& 1 ≠ 0 := by rw [one,w]; decide
    rw [w] at same
    by_cases five : n ∈ [".preinit_array",".init_array",".fini_array",".data.rel.ro",".jcr"]
    · refine .early (by simpa [five] using same) w' (.inr rfl) (.inr (.inl ?_))
      rw [name_]
      simp only [List.mem_cons,List.not_mem_nil,or_false] at five
      rcases five with rfl|rfl|rfl|rfl|rfl <;> decide
    have no := own.resolve_left five
    cases t : s.flags.val.testBit 10 with
    | true =>
      refine .early (by rw [t] at same; simpa using same) w' (.inr rfl) (.inl ⟨by rw [ten,t]; decide,?_⟩)
      rw [name_]
      exact fun m => no (by unfold reserved; simp [m])
    | false => exact .data (by rw [t] at same; simpa [five] using same) (by rw [ten,t]; rfl) (by rw [name_]; exact no)

#print axioms fits
#print axioms from_inputs
end LayoutUse
