import DynMirRun

namespace Relr.Dynamic.MirExec
open Select

def Indexed (ds : List Library) := ds.map Library.id = List.range ds.length

def usage (ds : List Library) (i : Nat) := ds[i]?.any Library.used

def keys (ds : List Library) :=
  ds.map (fun d => (identity ds d).getD d.id)

theorem computed {src : Rust.Nested.Source} (p : Rust.Nested.Program src) (ds : List Library) :
    ds.map (fun d => (Rust.Nested.table src ds d.soname).getD d.id) = keys ds := by
  rw [Rust.Nested.identities p]
  rfl

theorem indexed {ds : List Library} (h : Indexed ds) {d : Library} (hd : d ∈ ds) :
    ds[d.id]? = some d := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hd
  have lt := (List.getElem?_eq_some.mp hi).1
  have eq := congrArg (fun xs => xs[i]?) h
  dsimp only at eq
  rw [List.getElem?_range lt,List.getElem?_map,hi] at eq
  have id : d.id = i := Option.some.inj eq
  rwa [id]

theorem key {ds : List Library} (h : Indexed ds) {d : Library} (hd : d ∈ ds) :
    (keys ds)[d.id]? = identity ds d := by
  rw [keys,List.getElem?_map,indexed h hd]
  unfold identity
  cases eq : ds.find? (fun a => a.soname == d.soname) with
  | some x => simp [eq]
  | none => exact False.elim (List.find?_eq_none.mp eq d hd (by simp))

theorem seen_iff {ds acc : List Library} (h : Indexed ds) (valid : ∀ x ∈ acc, x ∈ ds)
    {d : Library} (hd : d ∈ ds) :
    seen (keys ds) ((keys ds).getD d.id 0) (acc.map Library.id) =
      acc.any (fun a => a.soname == d.soname) := by
  have nodup : (ds.map Library.id).Nodup := by rw [h]; exact List.nodup_range _
  have get : some ((keys ds).getD d.id 0) = identity ds d := by
    simp only [List.getD,List.get?_eq_getElem?,keys,List.getElem?_map,indexed h hd]
    have eq := key h hd
    rw [keys,List.getElem?_map,indexed h hd] at eq
    exact eq
  apply Bool.eq_iff_iff.mpr
  simp only [seen,List.any_eq_true,List.mem_map,beq_iff_eq,get]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,eq⟩
    rw [key h (valid a ha)] at eq
    exact ⟨a,ha,(same_identity nodup (valid a ha) hd).mp eq⟩
  · rintro ⟨a,ha,eq⟩
    exact ⟨a.id,⟨a,ha,rfl⟩,(key h (valid a ha)).trans
      ((same_identity nodup (valid a ha) hd).mpr eq)⟩

theorem step_eq {ds acc : List Library} (h : Indexed ds) (valid : ∀ x ∈ acc, x ∈ ds)
    {d : Library} (hd : d ∈ ds) :
    step (keys ds) (usage ds) (acc.map Library.id) d.id = (keep acc d).map Library.id := by
  rw [step,seen_iff h valid hd,usage,indexed h hd]
  cases u : d.used <;> cases e : acc.any (fun a => a.soname == d.soname) <;>
    simp [keep,Select.Mir.retain,u,e]

theorem correspondence {ds : List Library} (h : Indexed ds) :
    (List.range ds.length).foldl (step (keys ds) (usage ds)) [] = (retained ds).map Library.id := by
  have walk (xs acc : List Library) (rest : ∀ a ∈ xs, a ∈ ds) (valid : ∀ a ∈ acc, a ∈ ds) :
      (xs.map Library.id).foldl (step (keys ds) (usage ds)) (acc.map Library.id) =
        (xs.foldl keep acc).map Library.id := by
    induction xs generalizing acc with
    | nil => rfl
    | cons d xs ih =>
      obtain ⟨hd,tail⟩ := List.forall_mem_cons.mp rest
      rw [List.map_cons,List.foldl_cons,List.foldl_cons,step_eq h valid hd]
      apply ih _ tail
      unfold keep
      split
      · intro a ha
        rcases List.mem_append.mp ha with ha|ha
        · exact valid a ha
        · simp at ha; rwa [ha]
      · exact valid
  rw [← h]
  exact walk ds [] (fun _ a => a) (by simp)

theorem retained_direct {ds : List Library} (h : Indexed ds) (fits : ds.length ≤ 2^32)
    {src : String} (ok : validate src) :
    execute src ds.length (usage ds) (keys ds) = some ((retained ds).map Library.id) := by
  rw [exact_text ok _ _ _ fits,correspondence h,if_pos (by simp [keys])]

end Relr.Dynamic.MirExec
