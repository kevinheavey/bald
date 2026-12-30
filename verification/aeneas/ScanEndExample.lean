import ScanEnd
open Aeneas Aeneas.Std Result bald_reloc_scan_loop bald_reloc_scan_loop.bald_reloc_scan
/-! The two parts of a large file. Both load the address of global 1, the second also that of global 2, and it calls global 3 through the PLT. -/
namespace ScanEndExample
open ScanRepeats
open bald_got_key (GotEntry GotTarget)
open demands (Demands)
variable {σ : Type} [Foreign σ]

def vec {T : Type} (l : List T) (h : l.length ≤ 16 := by decide) : alloc.vec.Vec T := .from l (by scalar_tac)

variable (f : import_filter.ImportFilter (σ := σ))

def nothing_ : Demands (σ := σ) where
  gnu_hidden_calls := none
  got := vec []
  gnu_relaxed_got := none
  relaxable_got := false
  narrow_got := false
  ifunc_targets := vec []
  canonical_ifuncs := none
  imports := vec []
  absolute := vec []
  has_auth_data := false
  has_pc_relative_imports := false
  notoc_plt := false
  toc_base := false
  relaxed_imports := vec []
  consumed_deferred := none
  filter := f

def one : Demands (σ := σ) := {nothing_ f with got := vec [.Addr (.Global 1#u32)], relaxable_got := true}
def two : Demands (σ := σ) := {nothing_ f with got := vec [.Addr (.Global 1#u32),.Addr (.Global 2#u32)], imports := vec [(3#u32,.PltCall)]}
def both : Demands (σ := σ) := {two f with got := vec [.Addr (.Global 1#u32),.Addr (.Global 1#u32),.Addr (.Global 2#u32)], relaxable_got := true}

theorem half {T : Type} (l : List T) (h : l.length ≤ 16) : Half l := by unfold Half; scalar_tac

/-- The lists have three entries at most. -/
macro "small" : tactic => `(tactic| exact half _ (by simp [one,two,both,nothing_,vec,members]))

theorem parts_joined : AllPaths.Every (Demands.extend (one f) (two f)) (Joined (one f) (two f)) :=
  extended (by constructor <;> small) (by constructor <;> small)

/-- All entries are addresses of the four globals, so their repeats can wait for the table of all files. -/
theorem merge_waits [ForeignCalls σ] : AllPaths.Every (Demands.finish_for_got_merge (both f) 4#usize) (Ended (both f) 4) :=
  finished_for_merge (both f) (by small) 4#usize

#print axioms parts_joined
#print axioms merge_waits
end ScanEndExample
