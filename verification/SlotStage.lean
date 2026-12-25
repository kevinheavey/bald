import LinkReferenceSystemEquivalence

/-! What the scan of the relocations owes to the later stages, for every kind of x86-64 output. The scan decides which words the GOT
gets, which functions a PLT entry, which names a fixed address in this file, and which words of the inputs the loader fills. `Enough`
says that every relocation of the program then has a way to its target: by a slot, or without one if the linker changes the instruction.
Which instructions it changes is its choice, and more slots than necessary do no harm. It is computed, and [the test](slot_stage.py) runs it on the slots that a file of Bald has. -/
namespace SystemLink.Stages
open Std Relr Meaning LinkReference.TlsLower

/-- What the scan asks for. -/
structure Slots where
  /-- Entries of the GOT. The one for the module of this file has the key 0. -/
  words : HashSet (Slot × Key) := {}
  /-- Functions with a PLT entry. -/
  calls : HashSet Key := {}
  /-- Names of libraries whose address is one in this file: a copy of a variable, or a PLT entry that all modules use. -/
  fixed : HashSet Key := {}
  /-- Words of input sections that get their value when the file is loaded, by section and offset. -/
  filled : HashSet (Section × Nat) := {}
  /-- Functions with a PLT entry that is their address, by the place of the resolver: a name with that entry. A program can compare
  two names of a function, so all of them get the address of this entry. Functions without one have it from the loader only. -/
  stub : HashMap (Section × Nat) Key := {}
  deriving Inhabited

namespace Slots
variable (p : Selection) (s : Slots)

def program : Bool := p.options.kind != .shared

/-- The loader chooses the definition. In a program without a loader, a missing name stays missing. -/
def bound (k : Key) : Bool := p.plan.dynamic k && (p.plan.place k != .missing || !program p || p.options.interp.isSome)

def indirect (k : Key) : Bool := p.plan.kind k == 10 && !bound p k

/-- An optional name without a definition can be zero for good in a program. -/
def absent (k : Key) : Bool := program p && p.plan.place k == .missing

/-- The address of the symbol is known apart from the load address, so an instruction can compute it. -/
def near (k : Key) : Bool := !bound p k && !indirect p k

/-- The PLT entry that is the address of an indirect function. In a program, all names of the function have the same one. In a library, the loader finds
the exported names, and the others use their own entries. -/
def stands (k : Key) : Bool := match p.plan.place k with
  | .inside f n off => if program p then (s.stub[((f,n),off)]?).any fun e => s.calls.contains e && p.plan.place e == p.plan.place k
    else s.calls.contains k
  | _ => s.calls.contains k

/-- Some instruction reaches the function. A name with a fixed address in this file is reached there, also without a PLT entry of its own. -/
def reached (k : Key) : Bool := near p k || absent p k || s.calls.contains k || s.fixed.contains k || indirect p k && stands p s k

/-- Some instruction computes the address that every module sees. -/
def addressed (k : Key) : Bool := near p k || absent p k || (if indirect p k then stands p s k else s.fixed.contains k)

/-- Without the word in the GOT, a linker can change the load, call or test into one that uses the address itself. -/
def changeable (d : Contribution) (r : Reloc) : Bool :=
  let old := fun i => if i ≤ r.offset then Elf.bytes d.data (r.offset-i) else 0
  let load := old 1 % 64/8*8+5 == old 1
  r.addend == -4 && r.offset ≥ 2 && match r.code with
    | 9 => old 2 == 0x8b && load || old 2 == 0xff && [0x15,0x25].contains (old 1)
    | 41 | 42 | 43 => old 2 == 0xff && [0x15,0x25].contains (old 1) || load && (old 2 == 0x8b || old 2 == 0x85 || old 2 % 8 == 3 && old 2 < 0x40)
    | _ => false

/-- The code of a thread-local access has a form that linkers know, so that a program can do without the call or the word. -/
def simpler (d : Contribution) (r : Reloc) : Bool :=
  let old := fun q n => if q+n ≤ d.size then (List.range n).map fun i => Elf.bytes d.data (q+i) else []
  let before := fun n => if n ≤ r.offset then old (r.offset-n) n else []
  let after := old (r.offset+4) (min 15 (d.size-(r.offset+4)))
  match r.code with
  | 19 => ((gdForm (before 4) after).or (gdForm (before 3) after)).isSome
  | 20 => (ldForm (before 3) after).isSome
  | 22 => (ieForm (before 3)).isSome
  | 44 => (apxForm 0x8b (before 4)).isSome
  | 50 => (evexForm (before 6)).isSome
  | 34 => (descForm (before 3)).isSome
  | 45 => (apxForm 0x8d (before 4)).isSome
  | _ => false

/-- A section as the inputs have it. The reference can have changed its code already. -/
def source (a : Atom) : Contribution :=
  let d := p.link.source.files[a.file]!.sections[a.data.index]!
  if a.data.code && d.size == a.data.size && d.name == a.data.name then d else a.data

/-- The relocation at place `n` of a section can reach its target. `changes` says which instructions the linker changes, by section and
number of the relocation. The others need their slot. -/
def serves (changes : Section → Nat → Bool) (a : Atom) (n : Nat) : Bool :=
  let d := source p a
  let r := d.relocs[n]!
  let k := p.link.key a.file r.symbol
  let word := fun t => s.words.contains (t,k)
  let filled := s.filled.contains ((a.file,a.data.index),r.offset)
  let own := !bound p k || absent p k
  let changed := changes (a.file,a.data.index) n
  -- The access before this call can change, and the call goes with it.
  let joined := n > 0 && p.link.name k == "__tls_get_addr" &&
    let q := d.relocs[n-1]!
    changes (a.file,a.data.index) (n-1) && simpler d q && (q.code == 20 && program p || q.code == 19 && (program p || s.words.contains (.threadOffset,p.link.key a.file q.symbol)))
  X86.marker r.code || joined || match X86.rule r.code with
  | none => false
  | some rule => match rule.value with
    | .slotRelative .general => word .general || changed && simpler d r && (program p && own || word .threadOffset)
    | .slotRelative .module => s.words.contains (.module,0) || program p && changed && simpler d r
    | .slotRelative .threadOffset => word .threadOffset || program p && own && changed && simpler d r
    | .slotRelative .descriptor => word .descriptor || changed && word .threadOffset || program p && own && changed && simpler d r
    | .templateOffset => own
    | .threadOffset => filled || program p && own
    | .slotRelative .address => word .address || changed && changeable d r && addressed p s k
    | .slotOffset .address => word .address
    | .address =>
      -- A word that no load address changes needs nobody.
      filled || (if bound p k && !absent p k then !p.options.kind.pic && s.fixed.contains k
        else if indirect p k then !p.options.kind.pic && stands p s k else !p.plan.moves k)
    | .relative | .fromTable => if d.code && r.offset > 0 && r.addend == -4 && [0xe8,0xe9].contains (Elf.bytes d.data (r.offset-1))
        then reached p s k else addressed p s k
    | .branch | .branchFromTable => reached p s k
    | .tableRelative => true
    | .size => filled || !bound p k || absent p k
    | _ => false

/-- The relocations without a way to their targets, by section and number. Only sections in the file count. -/
def lacking (changes : Section → Nat → Bool) (kept : Section → Bool) : List (Atom × Nat) := p.atoms.toList.flatMap fun a =>
  if !kept (a.file,a.data.index) then [] else ((List.range (source p a).relocs.size).filter fun n => !serves p s changes a n).map (a,·)

/-- Every relocation of a kept section has a way to its target. -/
def Enough (changes : Section → Nat → Bool) (kept : Section → Bool) : Prop := ∀ a ∈ p.atoms, kept (a.file,a.data.index) = true → ∀ n < (source p a).relocs.size, serves p s changes a n = true

/-- Two names of an indirect function whose address some instruction computes have the same address in a program. -/
theorem one_stub {p : Selection} {s : Slots} {j k : Key} {f n off : Nat} (prog : program p = true) (at_ : p.plan.place j = .inside f n off)
    (same : p.plan.place k = p.plan.place j) (h : stands p s j = true) : stands p s k = true ∧ ∃ e, s.stub[((f,n),off)]? = some e ∧ s.calls.contains e = true := by
  have both : stands p s k = stands p s j := by unfold stands; rw [same,at_]; simp only [prog,ite_true]
  refine ⟨both.trans h,?_⟩
  unfold stands at h
  simp only [at_,prog,ite_true,Option.any_eq_true,Bool.and_eq_true] at h
  obtain ⟨e,is,has,_⟩ := h
  exact ⟨e,is,has⟩

theorem enough_of_lacking {p : Selection} {s : Slots} {changes : Section → Nat → Bool} {kept : Section → Bool} (none_ : lacking p s changes kept = []) :
    Enough p s changes kept := by
  intro a mem here n small
  unfold lacking at none_
  have := List.flatMap_eq_nil_iff.mp none_ a (Array.mem_toList_iff.mpr mem)
  simp only [here,Bool.not_true,Bool.false_eq_true,ite_false,List.map_eq_nil_iff,List.filter_eq_nil_iff,List.mem_range,Bool.not_eq_true',
    Bool.not_eq_false] at this
  exact this n small

/-- The reference accepts all relocations of the program. -/
def Accepted (p : Selection) : Prop := ∃ q, Plan.scan p.options p.link p.atoms = .ok q

/-- What stream 123 proves about the scan. `kept` has the sections that Bald keeps, and `changes` the instructions that its later stage
changes, which is a function of the same inputs. -/
structure Claim (scan : Selection → (Section → Bool) → Option Slots) (changes : Selection → Section → Nat → Bool) : Prop where
  sound : ∀ p kept s, Accepted p → scan p kept = some s → Enough p s (changes p) kept
  complete : ∀ p kept, Accepted p → (scan p kept).isSome ∨ LinkReference.Equivalence.Excused p

end Slots
end SystemLink.Stages
