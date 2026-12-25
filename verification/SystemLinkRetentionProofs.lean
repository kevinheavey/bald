import DynMirOutput
import IndexedList
import SystemLinkLibraryProofs

/-! Bald's loop over the libraries takes a use bit and a SONAME for each time
that it sees one. With the use bits of this search, it keeps the same SONAMEs
in the same order. -/
namespace SystemLink.Choosing
open Relr.Dynamic
open CoreLink.Search (Visits)

/-- A look at a library: the state of the search, the library, whether it stays
in any case and what it offers. -/
structure Look where
  state : Choosing
  lib : SharedFile
  always : Bool
  summary : CoreLink.Summary Claim

/-- Whether the link uses the library, wherever else its SONAME occurs. -/
def Look.used (x : Look) : Bool :=
  (x.summary.offers.any fun o => o.claim == .shared .replaces &&
    ((x.state.table.find? o.name).bind (·.chosen)).any (·.claim matches .common _ _ false)) ||
  x.always || x.summary.offers.any fun o => (x.state.table.find? o.name).any fun g =>
    g.missing && (g.strict || !x.state.libraries.any (·.needed.contains x.lib.soname))

def Look.row (x : Look) (i : Nat) : Select.Library := ⟨i,letters x.lib.soname,x.used,[],[],false,false⟩

def rows : Nat → List Look → List Select.Library
  | _, [] => []
  | i, x::xs => x.row i :: rows (i+1) xs

private theorem rows_numbers (i : Nat) (xs : List Look) : (rows i xs).map Select.Library.id = List.range' i xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [rows,ih,Look.row,List.range'_succ]

private theorem wants_shared (x : Look) :
    search.wants x.state (.shared x.lib x.always x.summary) = (!x.state.libraries.any (·.soname == x.lib.soname) && x.used) := by
  change (_ && _ || _ && _) = _
  rw [← Bool.and_or_distrib_left,← Bool.or_assoc]; rfl

/-- The libraries that a search looked at, each with the state at that moment. -/
theorem visits_retained {c d : Choosing} {vs : List (Candidate × Bool)} (h : Visits search c vs d) {kept : List Select.Library}
    (same : kept.map Select.Library.soname = c.sonames.map letters) (i : Nat) :
    ∃ looks : List Look, (looks.map fun x => x.lib) = vs.filterMap (·.1.library?) ∧
      (∀ x ∈ looks, ∃ before, Visits search c before x.state) ∧
      ((rows i looks).foldl Select.keep kept).map Select.Library.soname = d.sonames.map letters := by
  have step : ∀ (c : Choosing) (kept : List Select.Library), kept.map Select.Library.soname = c.sonames.map letters → ∀ (l : SharedFile) (always : Bool) s i,
      (Select.keep kept (Look.row ⟨c,l,always,s⟩ i)).map Select.Library.soname =
        if search.wants c (.shared l always s) = true then (c.sonames ++ [l.soname]).map letters else c.sonames.map letters := by
    intro c kept same l always s i
    have seen : kept.any (fun x => x.soname == letters l.soname) = c.libraries.any (·.soname == l.soname) := by
      have := congrArg (List.any · (· == letters l.soname)) same
      have name : ∀ a : String, (letters a == letters l.soname) = (a == l.soname) := fun a => by
        rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]; exact ⟨letters_injective,congrArg letters⟩
      simpa [sonames,List.any_map,Function.comp_def,← Array.any_toList,name] using this
    have w := wants_shared ⟨c,l,always,s⟩
    simp only at w
    rw [w]
    unfold Select.keep Select.Mir.retain
    simp only [Look.row,seen]
    cases c.libraries.any (·.soname == l.soname) <;> cases (Look.used ⟨c,l,always,s⟩) <;> simp [same]
  induction h generalizing kept i with
  | done => exact ⟨[],rfl,by simp,same⟩
  | @take s t u m vs wanted loaded _ ih =>
    have grow := loads_grow (.more wanted loaded (.none t))
    cases m with
    | object f always sum =>
      have names : t.sonames = s.sonames := by unfold sonames; rw [grow]; simp [Candidate.library?]
      obtain ⟨looks,libs,states,last⟩ := ih (kept := kept) (by rw [names]; exact same) i
      exact ⟨looks,by rw [libs]; rfl,fun x hx => by
        obtain ⟨before,v⟩ := states x hx; exact ⟨_,.take wanted loaded v⟩,last⟩
    | shared l always sum =>
      have names : t.sonames = s.sonames ++ [l.soname] := by unfold sonames; rw [grow]; simp [Candidate.library?]
      have one := step s kept same l always sum i
      have wanted' : search.wants s (.shared l always sum) = true := wanted
      rw [ite_eq_left wanted',← names] at one
      obtain ⟨looks,libs,states,last⟩ := ih one (i+1)
      refine ⟨⟨s,l,always,sum⟩::looks,by rw [List.map_cons,libs]; rfl,fun x hx => ?_,last⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨[],.done _⟩
      · obtain ⟨before,v⟩ := states x hx; exact ⟨_,.take wanted loaded v⟩
  | @skip s u m vs unwanted _ ih =>
    cases m with
    | object f always sum =>
      obtain ⟨looks,libs,states,last⟩ := ih same i
      exact ⟨looks,by rw [libs]; rfl,fun x hx => by
        obtain ⟨before,v⟩ := states x hx; exact ⟨_,.skip unwanted v⟩,last⟩
    | shared l always sum =>
      have one := step s kept same l always sum i
      have no : ¬search.wants s (.shared l always sum) = true := by
        rcases unwanted with no | ⟨closed,no⟩
        · rw [no]; simp
        · have no : (!(s.initializes (.shared l always sum) || s.wants (.shared l always sum))) = true := no
          intro yes
          have yes : (s.initializes (.shared l always sum) || s.wants (.shared l always sum)) = true := yes
          rw [yes] at no; cases no
      rw [ite_eq_right no] at one
      obtain ⟨looks,libs,states,last⟩ := ih one (i+1)
      refine ⟨⟨s,l,always,sum⟩::looks,by rw [List.map_cons,libs]; rfl,fun x hx => ?_,last⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨[],.done _⟩
      · obtain ⟨before,v⟩ := states x hx; exact ⟨_,.skip unwanted v⟩

/-- The translated Rust loop, given each look at a library with its use bit,
returns the positions of the libraries that this link keeps. -/
theorem executed {c d : Choosing} {vs : List (Candidate × Bool)} (h : Visits search c vs d) (start : c.sonames = []) :
    ∃ looks : List Look, (looks.map fun x => x.lib) = vs.filterMap (·.1.library?) ∧
      (∀ x ∈ looks, ∃ before, Visits search c before x.state) ∧
      ∀ {text : String}, looks.length ≤ 2^32 → MirExec.validate text → ∃ ids,
        MirExec.execute text looks.length (MirExec.usage (rows 0 looks)) (MirExec.keys (rows 0 looks)) = some ids ∧
          MirExec.namesAt (rows 0 looks) ids = some (d.sonames.map letters) := by
  obtain ⟨looks,libs,states,last⟩ := visits_retained h (kept := []) (by simp [start]) 0
  refine ⟨looks,libs,states,fun {text} fits valid => ?_⟩
  have numbers := rows_numbers 0 looks
  have size : (rows 0 looks).length = looks.length := by simpa using congrArg List.length numbers
  have index : MirExec.Indexed (rows 0 looks) := by
    rw [MirExec.Indexed,size,numbers,List.range_eq_range']
  have trace := MirExec.retained_direct index (size ▸ fits) valid
  rw [size] at trace
  have sub : (Select.retained (rows 0 looks)).Sublist (rows 0 looks) := by
    simpa [Select.retained] using MirExec.subsequence (rows 0 looks) []
  exact ⟨_,trace,(MirExec.mapped index _ sub).trans (congrArg some last)⟩

end SystemLink.Choosing
