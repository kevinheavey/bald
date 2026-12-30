import DriverStartupWords
import LoaderRows
import ShortObjectProofs

/-! The table of resolvers in a static program at a fixed address. Its startup code goes through `.rela.iplt`, calls the resolver of each row and stores what it returns. If the table
has only such rows, one behind the other from `__rela_iplt_start` to `__rela_iplt_end`, three conditions of the claim hold: `startup relocations`, `written words` and `resolvers`. -/
namespace StartupTable
open Std SystemLink SystemLink.Meaning SystemLink.Meaning.DriverStartupWords
variable {c : Case} {first p n : Nat} {site resolver : Nat → Nat}

/-- An indirect function of the inputs starts at `r`, for example with its resolver. -/
def Own (c : Case) (r : Nat) : Prop :=
  ∃ f j g n off, f < c.link.source.files.size ∧ j < c.link.source.files[f]!.symbols.size ∧ c.plan.kind (c.link.key f j) = 10 ∧
    c.place (c.link.key f j) = .inside g n off ∧ c.home (g,n) off = some r

/-- `n` rows in the file from `p` on. Each asks for a call of `resolver k`, whose result goes to the eight bytes at `site k`. -/
structure Calls (c : Case) (p n : Nat) (site resolver : Nat → Nat) : Prop where
  places_ : ∀ k < n, Relr.Elf.number c.bytes (p+24*k) 8 = site k
  /-- `R_X86_64_IRELATIVE`, without a symbol. -/
  kind : ∀ k < n, Relr.Elf.number c.bytes (p+24*k+8) 8 = 37
  calls : ∀ k < n, Relr.Elf.number c.bytes (p+24*k+16) 8 = resolver k
  own : ∀ k < n, Own c (resolver k)
  /-- The startup code can write there. -/
  open_ : ∀ k < n, ∃ h ∈ Short.loads c.bytes, h.flags &&& 2 = 2 ∧ h.address ≤ site k ∧ site k+8 ≤ h.address+h.size

theorem owned (each : ∀ e ∈ c.view.entries, Own c e.addend) : c.resolvers = true := by
  unfold Case.resolvers
  refine List.all_eq_true.mpr fun e mem => ?_
  obtain ⟨f,j,g,n,off,lt,lt',kind,at_,home⟩ := each e mem
  simp only [Bool.or_eq_true]
  refine .inr (HashSet.contains_ofList.trans ?_)
  simp only [List.contains_eq_mem,decide_eq_true_eq,List.mem_flatMap,List.mem_filterMap,List.mem_range]
  exact ⟨f,lt,j,lt',by simp [kind,at_,home]⟩

/-- **A table of resolvers is what the claim asks for.** The startup code gets exactly these rows, in this order. -/
theorem delivers (some_ : 0 < n) (range : c.places.startup = some (first,first+24*n)) (opened : File.open c.bytes c.places.startup = .ok c.file)
    (lo : c.places.edge["__rela_iplt_start"]? = some first) (hi : c.places.edge["__rela_iplt_end"]? = some (first+24*n))
    (mapped : Relr.Mapping.mapRange c.view.segments c.bytes.size first (24*n) = some p) (rows : Calls c p n site resolver) :
    c.view.entries = (List.range n).map (fun k => ⟨site k,37,0,resolver k⟩) ∧
      c.applied = true ∧ (c.fillable && c.bindable && c.counted && c.answerable) = true ∧ c.resolvers = true := by
  have width : first+24*n-first = 24*n := by omega
  have many : 24*n/24 = n := by omega
  have segments : c.view.segments = (Short.headers c.bytes).map Short.Header.segment := by
    have read := opened
    unfold File.open at read
    split at read
    · rename_i v ok
      have is := Except.ok.inj read
      have reads := (Short.view_reads (range ▸ ok)).1.segments
      rw [show c.view = v from by rw [Case.view,← is]]
      exact reads
    · cases read
  have raw : DriverStartupWords.Rows c.bytes first (first+24*n) := fun off at_ k lt => by
    rw [width,many] at lt
    rw [width,← segments,mapped] at at_
    obtain rfl := Option.some.inj at_
    refine ⟨(Short.num_eq ..).symm.trans (rows.kind k lt),?_⟩
    rw [← Short.num_eq,rows.places_ k lt]
    exact rows.open_ k lt
  obtain ⟨decoded,_,applied,words⟩ := contents range (by omega) opened lo hi raw
  obtain ⟨off,at_,entries⟩ := decoded.location
  rw [width,mapped] at at_
  obtain rfl := Option.some.inj at_
  have entries : c.view.entries = (List.range n).map (fun k => ⟨site k,37,0,resolver k⟩) := by
    rw [entries,width,many]
    refine List.map_congr_left fun k mem => ?_
    have lt := List.mem_range.mp mem
    simp only [record,← Short.num_eq,rows.places_ k lt,rows.calls k lt]
  refine ⟨entries,applied,words,owned fun e mem => ?_⟩
  rw [entries] at mem
  obtain ⟨k,here,rfl⟩ := List.mem_map.mp mem
  exact rows.own k (List.mem_range.mp here)

#print axioms owned
#print axioms delivers
end StartupTable
