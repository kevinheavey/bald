import SystemLinkCompare
import SystemLinkOrigin

/-! In a file that compares equal to the plan, whichever linker made it, the loader only does what the inputs ask
for. Each word that it writes in an input section belongs to a relocation there, and each name that it looks up is
one that the plan asks for as well, with the same library and version. -/
namespace SystemLink.Compare
open Std

/-- The names that the loader has to look up for the plan, by the relocations that ask for them. -/
private def askers (x : Image) (acts : Array Action) : HashMap (List Nat) (List Nat) :=
  acts.zipIdx.foldl (init := {}) fun m (a,i) => match a.symbol with
    | some k => let name := (x.wantedSymbol k).name; m.insert name (i::m.getD name [])
    | none => m

/-- Row `n` of the symbol table has the name that this relocation of the plan asks for. -/
def Requests (x : Image) (v : View) (b : ByteArray) (n : Nat) (a : Action) : Prop :=
  ∃ k ∈ a.symbol, ∃ s ∈ v.symbol b n, s.name = (x.wantedSymbol k).name ∧ s.version = (x.wantedSymbol k).version

instance (x v b n a) : Decidable (Requests x v b n a) := by unfold Requests; infer_instance

/-- Every relocation of the file that names a symbol has a counterpart in the plan. -/
def OnlyAsked (x : Image) (v : View) (b : ByteArray) : Prop :=
  ∀ e ∈ v.entries, e.row = 0 ∨ ∃ a ∈ x.plan.actions++x.plan.jumps, Requests x v b e.row a

def onlyAsked (x : Image) (v : View) (b : ByteArray) : Result (PLift (OnlyAsked x v b)) := do
  let acts : {a : Array Action // a = x.plan.actions++x.plan.jumps} := ⟨_,rfl⟩
  let index := askers x acts.1
  let found ← CoreLink.needAll v.entries (fun e => e.row = 0 ∨ ∃ i ∈ ((v.symbol b e.row).elim [] fun s => index.getD s.name []),
    ∃ a ∈ acts.1[i]?, Requests x v b e.row a) fun e =>
      s!"the loader looks up `{(v.symbol b e.row).elim "" fun s => ofLetters s.name}', which no input asks for"
  return ⟨fun e he => (found.down e he).imp id fun ⟨_,_,a,ha,asks⟩ => ⟨a,acts.2 ▸ Array.mem_of_getElem? ha,asks⟩⟩

variable {x : Image} {b : ByteArray} {v : View}

/-- A relocation of an input is the reason for each name that the loader looks up. -/
theorem OnlyAsked.cause (h : OnlyAsked x v b) (t : x.plan.Traced x.plan) {e : Image.Entry} (mem : e ∈ v.entries) (named : e.row ≠ 0) :
    ∃ a, x.plan.Cause a ∧ Requests x v b e.row a := by
  obtain ⟨a,ha,asks⟩ := (h e mem).resolve_left named
  exact ⟨a,t.cause ha,asks⟩

/-- What the loader writes in an input section is a field of one of its relocations. -/
theorem write_listed (s : Contents x v b) (here : (origin x s.atom).size ≠ 0) (stored : ((origin x s.atom).zero && (origin x s.atom).tls) = false)
    {w : Nat × Nat} (mem : w ∈ writes v b) (meets : w.1 < s.base+(origin x s.atom).size ∧ s.base < w.1+w.2) :
    ∃ r ∈ (origin x s.atom).relocs, w.1 = s.base+r.offset := by
  rcases s.kept with h | h | h
  · exact absurd h here
  · rw [stored] at h; cases h
  · rcases h w mem with h | h | h
    · omega
    · omega
    · rw [whole,anyNear_eq] at h
      obtain ⟨l,_,ok⟩ := Array.any_eq_true'.mp h
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      exact ⟨l.reloc,l.listed,ok.1.symm⟩

end SystemLink.Compare
