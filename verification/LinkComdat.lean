import LinkComdatMir
import LinkBindingRepair

/-!
Ordinary COMDAT after archive extraction. The hash table is modeled by
membership, the work order by stable streams for each signature shard.
Only selected inputs contribute groups. No legacy linkonce or dependent
link-order section is represented in the static certificate.
-/
namespace LinkComdat
open LinkResolve LinkPlan

def scan (key : Nat → Mir.Key) : List Mir.Key → List Group → List Nat
  | _, [] => []
  | seen, g::gs =>
    let k := key g.signature
    match Mir.action true (seen.any (fun prev => Mir.hit prev k)) with
    | .skip => scan key seen gs
    | .insert => scan key (k::seen) gs
    | .lose => g.sections ++ scan key seen gs

theorem hit_exact (a b : Mir.Key) : Mir.hit a b ↔ a = b := by
  cases a
  cases b
  simp [Mir.hit]

/-- Equality of the routed confirmation and length has to distinguish
only the signatures actually present in this link. -/
def Distinct (key : Nat → Mir.Key) (names : List Nat) : Prop :=
  ∀ a ∈ names, ∀ b ∈ names, key a = key b → a = b

theorem scan_exact (key : Nat → Mir.Key) (seen : List Nat) (gs : List Group)
    (distinct : Distinct key (seen ++ gs.map Group.signature)) :
    scan key (seen.map key) gs = losers seen gs := by
  induction gs generalizing seen with
  | nil => rfl
  | cons g gs ih =>
    have found : (seen.map key).any (fun prev => Mir.hit prev (key g.signature)) = true ↔
        g.signature ∈ seen := by
      simp only [List.any_eq_true,List.mem_map,hit_exact]
      constructor
      · rintro ⟨_,⟨a,mem,rfl⟩,eq⟩
        rw [← distinct a (by simp [mem]) g.signature (by simp) eq]
        exact mem
      · exact fun mem => ⟨_,⟨_,mem,rfl⟩,rfl⟩
    have smaller (prior : List Nat)
        (subset : ∀ x ∈ prior, x ∈ seen ∨ x = g.signature) :
        Distinct key (prior ++ gs.map Group.signature) := by
      have sub : ∀ x ∈ prior ++ gs.map Group.signature,
          x ∈ seen ++ (g::gs).map Group.signature := by
        simp only [List.map_cons,List.mem_append,List.mem_cons]
        intro x h
        rcases h with m|m
        · exact (subset x m).elim Or.inl (fun e => .inr (.inl e))
        · exact .inr (.inr m)
      exact fun a ha b hb => distinct a (sub _ ha) b (sub _ hb)
    rw [scan, losers]
    by_cases h : g.signature ∈ seen
    · rw [ite_eq_left h, found.mpr h]
      exact congrArg (g.sections ++ ·) (ih seen (smaller _ (fun _ m => .inl m)))
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr (mt found.mp h)]
      exact ih (g.signature::seen) (smaller _ (by simp [or_comm]))

/-- The union of independent shard masks equals a serial mask. A stable
partition can change the order of losing rows but not membership. -/
theorem shard_union (route : Nat → Nat) (seen : List Nat) (gs : List Group) (s : Nat) :
    s ∈ losers seen gs ↔ ∃ sh, s ∈ losers (seen.filter (fun k => route k == sh))
      (gs.filter (fun g => route g.signature == sh)) := by
  induction gs generalizing seen with
  | nil => simp [losers]
  | cons g gs ih =>
    by_cases mem : g.signature ∈ seen
    · rw [losers, ite_eq_left mem, List.mem_append, ih]
      constructor
      · rintro (m|⟨sh,m⟩)
        · exact ⟨route g.signature, by simp [losers,mem,m]⟩
        · refine ⟨sh,?_⟩
          by_cases h : route g.signature = sh <;> simp [losers,h,mem,m]
      · rintro ⟨sh,m⟩
        by_cases h : route g.signature = sh
        · simp [losers,h,mem] at m
          exact m.imp_right (fun h => ⟨sh,h⟩)
        · exact .inr ⟨sh, by simpa [h] using m⟩
    · rw [losers, ite_eq_right mem, ih]
      apply exists_congr
      intro sh
      by_cases h : route g.signature = sh <;> simp [losers,h,mem]

/-- Project a single bit of one file's boolean vector. The list contains
the losing members for that file from all shards. -/
def paint (size s : Nat) : List Nat → Option Bool
  | [] => some Mir.initial
  | m::ms => do
    let bit ← Mir.mark m size
    let rest ← paint size s ms
    return if m = s then bit else rest

theorem paint_exact (size s : Nat) (members : List Nat) :
    paint size s members =
      if ∀ m ∈ members, m < size then some (decide (s ∈ members)) else none := by
  induction members with
  | nil => simp [paint, Mir.initial]
  | cons m ms ih =>
    by_cases bound : m < size
    · by_cases tail : ∀ x ∈ ms, x < size
      · by_cases h : m = s
        · subst s
          simp [paint, Mir.mark, ih, bound, Nat.not_le_of_lt bound]
          rw [ite_eq_left tail, ite_eq_left tail]
          rfl
        · simp [paint, Mir.mark, ih, bound, Nat.not_le_of_lt bound, h, Ne.symm h]
      · simp [paint, Mir.mark, ih, tail, bound, Nat.not_le_of_lt bound]
    · simp [paint, Mir.mark, ih, bound, Nat.le_of_not_gt bound]

/-- Same file-qualified indexing as LinkObjects.unitFile. Each file's
mask is indexed by local section number. -/
def membersAt (file : Nat) (xs : List Nat) :=
  (xs.filter (fun x => x / LinkIndex.stride == file)).map (fun x => x % LinkIndex.stride)

theorem member_local (xs : List Nat) (s : Nat) :
    s % LinkIndex.stride ∈ membersAt (s / LinkIndex.stride) xs ↔ s ∈ xs := by
  simp only [membersAt, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨x,⟨mem,quot⟩,rem⟩
    have eq : x = s := by unfold LinkIndex.stride at quot rem; omega
    exact eq ▸ mem
  · intro mem
    exact ⟨s,⟨mem,rfl⟩,rfl⟩

def stream (key : Nat → Mir.Key) (gs : List Group) (sh : Nat) :=
  gs.filter fun g => (key g.signature).shard == sh

def losing (key : Nat → Mir.Key) (gs : List Group) (sh : Nat) :=
  scan key [] (stream key gs sh)

theorem losing_union (key : Nat → Mir.Key) (gs : List Group)
    (distinct : Distinct key (gs.map Group.signature)) (s : Nat) :
    (∃ sh, s ∈ losing key gs sh) ↔ Masked [] gs s := by
  rw [← losers_exact,shard_union (fun k => (key k).shard)]
  apply exists_congr
  intro sh
  have sub (a : Nat) (m : a ∈ (stream key gs sh).map Group.signature) :
      a ∈ gs.map Group.signature := by
    obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_map_of_mem (List.mem_filter.mp h).1
  have e := scan_exact key [] (stream key gs sh)
    (fun a ha b hb => distinct a (sub _ ha) b (sub _ hb))
  unfold losing
  rw [show scan key [] (stream key gs sh) = _ from e]
  rfl

/-- The member stream fed to one file's mask. Each shard may reorder its
losing rows, for example by sorting them on file index. -/
def fileMask (count : Nat) (sizes : Nat → Nat) (shards : Nat → List Nat) (s : Nat) :=
  paint (sizes (s / LinkIndex.stride)) (s % LinkIndex.stride)
    (membersAt (s / LinkIndex.stride) ((List.range count).flatMap shards))

theorem mask_exact (key : Nat → Mir.Key) (gs : List Group)
    (distinct : Distinct key (gs.map Group.signature))
    (count : Nat) (route : ∀ g ∈ gs, (key g.signature).shard < count)
    (sizes : Nat → Nat) (bounds : ∀ m, Masked [] gs m → m % LinkIndex.stride < sizes (m / LinkIndex.stride))
    (shards : Nat → List Nat) (order : ∀ sh, (shards sh).Perm (losing key gs sh)) (s : Nat) :
    fileMask count sizes shards s = some (decide (s ∈ losers [] gs)) := by
  have all (m : Nat) : m ∈ (List.range count).flatMap shards ↔ m ∈ losers [] gs := by
    rw [List.mem_flatMap, losers_exact, ← losing_union key gs distinct]
    constructor
    · rintro ⟨sh,_,mem⟩
      exact ⟨sh,(order sh).mem_iff.mp mem⟩
    · rintro ⟨sh,mem⟩
      refine ⟨sh,List.mem_range.mpr ?_,(order sh).mem_iff.mpr mem⟩
      cases eq : stream key gs sh with
      | nil => simp [losing,eq,scan] at mem
      | cons g tail =>
        have hit : g ∈ stream key gs sh := by simp [eq]
        obtain ⟨hgs, routed⟩ := List.mem_filter.mp hit
        rw [← beq_iff_eq.mp routed]
        exact route g hgs
  have ok : ∀ x ∈ membersAt (s / LinkIndex.stride) ((List.range count).flatMap shards), x < sizes (s / LinkIndex.stride) := by
    intro x hx
    obtain ⟨m,mem,rfl⟩ := List.mem_map.mp hx
    obtain ⟨msh,localId⟩ := List.mem_filter.mp mem
    rw [← beq_iff_eq.mp localId]
    exact bounds m ((losers_exact [] gs m).mp ((all m).mp msh))
  rw [fileMask, paint_exact, ite_eq_left ok]
  simp only [member_local,all]

-- A canonical representation of interned signatures for executable
-- replay. scan_exact permits any non-aliasing actual key assignment.
def intern (k : Nat) : Mir.Key := ⟨k % 16,k,0⟩

def discardedMir (i : Input) := scan intern [] ((select i).flatMap Object.groups)

theorem discarded_eq (i : Input) : discardedMir i = discarded i := by
  exact scan_exact intern [] _ (fun _ _ _ _ h => congrArg Mir.Key.confirm h)

/-- The executable's discard predicate agrees with the sharded Rust
mask under the routing, sort and index contracts. -/
theorem discarded_mask (i : Input) (key : Nat → Mir.Key)
    (distinct : Distinct key (((select i).flatMap Object.groups).map Group.signature))
    (count : Nat) (route : ∀ g ∈ (select i).flatMap Object.groups, (key g.signature).shard < count)
    (sizes : Nat → Nat) (bounds : ∀ m, Masked [] ((select i).flatMap Object.groups) m →
      m % LinkIndex.stride < sizes (m / LinkIndex.stride))
    (shards : Nat → List Nat)
    (order : ∀ sh, (shards sh).Perm (losing key ((select i).flatMap Object.groups) sh)) (s : Nat) :
    fileMask count sizes shards s = some ((discardedMir i).contains s) := by
  rw [mask_exact key _ distinct count route sizes bounds shards order, discarded_eq]
  simp [discarded]

def survivors (i : Input) := normalizeDefs <| ((select i).flatMap Object.defs).filter fun d =>
  !(discardedMir i).contains d.sectionId

def rows (i : Input) (k : Nat) := (survivors i).filter fun d => d.key == k

theorem rows_eq (i : Input) (k : Nat) : rows i k = candidates i k := by
  simp only [rows, survivors, discarded_eq, candidates, surviving, unmasked]

def resolveMir (i : Input) (k : Nat) :=
  (LinkBinding.run LinkBindingRepair.policy (rows i k)).bind LinkBinding.State.winner

theorem winner_exact (i : Input) : resolveMir i = lookup i := by
  funext k
  rw [resolveMir, rows_eq]
  exact congrFun (LinkBinding.winners LinkBindingRepair.policy i) k

def accepted (i : Input) : Bool :=
  (survivors i).all (fun d =>
    (LinkBinding.run LinkBindingRepair.policy (rows i d.key)).any fun s => !s.collision) &&
  ((select i).flatMap Object.required).all (fun r => r.weak || (resolveMir i r.key).isSome)

theorem accepted_eq (i : Input) : accepted i = LinkBinding.accepted LinkBindingRepair.policy i := by
  simp only [accepted, LinkBinding.accepted, LinkBinding.winners, winner_exact, rows_eq,
    survivors, surviving, unmasked, discarded_eq]

def cachedMir (i : Input) (c : Cache) (k : Nat) :=
  match c.find? (usable i k) with
  | some r => r.result
  | none => resolveMir i k

theorem cached_eq (i : Input) (c : Cache) : cachedMir i c = LinkBindingRepair.cachedMir i c := by
  funext k
  simp only [cachedMir, LinkBindingRepair.cachedMir, winner_exact, LinkBinding.winners]
  rfl

def updateMir (s : Source) (c : Cache) : Cache :=
  ((sites s (cachedMir s.input c)).filterMap Site.key).eraseDups.map fun k =>
    ⟨k,rows s.input k,resolveMir s.input k⟩

theorem update_eq (s : Source) (c : Cache) : updateMir s c = LinkBindingRepair.updateMir s c := by
  simp only [updateMir, LinkBindingRepair.updateMir, cached_eq, rows_eq, winner_exact, LinkBinding.winners]

def patchMir (st : State) (j : Revision) :=
  LinkBindingRepair.construct j.source j.proposed j.size st.out.image
    (cachedMir j.source.input (j.external ++ st.cache))

def stepMir (st : State) (j : Revision) : Route × State :=
  if accepted j.source.input then
    let next := updateMir j.source (j.external ++ st.cache)
    match (if j.reuse then patchMir st j else none) with
    | some out => (.patch, ⟨out,next⟩)
    | none =>
      match LinkBindingRepair.construct j.source j.fallback j.fullSize LinkBindingRepair.blank
          (resolveMir j.source.input) with
      | some out => (.full, ⟨out,next⟩)
      | none => (.refused,st)
  else (.refused,st)

theorem step_eq (st : State) (j : Revision) : stepMir st j = step st j := by
  rw [← LinkBindingRepair.step_eq]
  simp only [stepMir, LinkBindingRepair.stepMir, accepted_eq, LinkBindingRepair.rebuildMir,
    winner_exact, LinkBinding.winners, patchMir, LinkBindingRepair.patchMir, cached_eq, update_eq]
  rfl

end LinkComdat
