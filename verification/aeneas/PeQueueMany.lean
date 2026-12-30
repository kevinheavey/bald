import PeLevelTurns

/-! In the model, what many files do to the names first and what else each does after, in order, is what they do one after another. -/
namespace PeQueue
open PeLevel (Names Raw Before Taken Act)

namespace State

/-- With this known of the names. -/
def told (g : Names) (s : State) : State := {s with defined := g.defined, needed := g.needed, settled := g.settled}

def put (s : State) (js : List Job) : State := {s with queue := s.queue ++ js}

/-- What a file does beside its names. -/
def rest (r : Reads) (s : State) : State := r.fallbacks.foldl declare (r.bans.foldl ban (r.libraries.foldl ask s))

theorem told_ask (g : Names) (s : State) (l : Nat) : (s.ask l).told g = (s.told g).ask l := by
  unfold ask told
  dsimp only
  split <;> rfl

theorem told_declare (g : Names) (s : State) (p : Nat × Nat) : (s.declare p).told g = (s.told g).declare p := by
  unfold declare told
  dsimp only
  split <;> rfl

theorem told_fold {α : Type} {f : State → α → State} (g : Names) (one : ∀ s a, (f s a).told g = f (s.told g) a) (xs : List α) :
    ∀ s : State, (xs.foldl f s).told g = xs.foldl f (s.told g) := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => intro s; rw [List.foldl_cons,ih,one,List.foldl_cons]

theorem told_rest (g : Names) (r : Reads) (s : State) : (s.rest r).told g = (s.told g).rest r := by
  unfold rest
  rw [told_fold g (told_declare g),told_fold g (fun _ _ => rfl),told_fold g (told_ask g)]

theorem fold_same {α β : Type} {f : State → α → State} (h : State → β) (one : ∀ s a, h (f s a) = h s) (xs : List α) : ∀ s : State, h (xs.foldl f s) = h s := by
  induction xs with
  | nil => exact fun _ => rfl
  | cons x xs ih => intro s; rw [List.foldl_cons,ih,one]

theorem rest_same {β : Type} (h : State → β) (a : ∀ s l, h (ask s l) = h s) (b : ∀ s l, h (ban s l) = h s) (c : ∀ s p, h (declare s p) = h s) (r : Reads) (s : State) :
    h (s.rest r) = h s := by
  unfold rest
  rw [fold_same h c,fold_same h b,fold_same h a]

theorem rest_known (r : Reads) (s : State) : PeLevel.known (s.rest r) = PeLevel.known s ∧ (s.rest r).provider = s.provider := by
  constructor <;> refine rest_same _ ?_ ?_ ?_ r s
  all_goals first | exact fun _ _ => rfl | (intro s x; unfold ask; split <;> rfl) | (intro s x; unfold declare; split <;> rfl)

end State

/-- What a file does to the names. -/
def Reads.raws (r : Reads) : List Raw := r.defines.map (fun id => (id,Act.define)) ++ r.needs.map fun id => (id,Act.refer)

/-- The work for some names to fetch. -/
def works (fs : List (Nat × Member)) : List Job := fs.map fun f => .member f.2 f.1

theorem take_is (s : State) (r : Reads) : s.take r = (((s.told ((PeLevel.known s).does s.provider r.raws)).put (works ((PeLevel.known s).gets s.provider r.raws)))).rest r := by
  have acts := PeLevel.acts_are (r.raws.map fun x => ⟨(0,0),x.1,x.2⟩) s
  have : (r.raws.map fun x : Raw => (⟨(0,0),x.1,x.2⟩ : PeLevel.Event)).foldl PeLevel.act s = r.needs.foldl State.refer (r.defines.foldl State.define s) := by
    simp only [Reads.raws,List.map_append,List.map_map,List.foldl_append,List.foldl_map]
    rfl
  rw [this] at acts
  show State.rest r (r.needs.foldl State.refer (r.defines.foldl State.define s)) = _
  rw [acts]
  unfold PeLevel.with_ State.told State.put works Names.does Names.gets
  simp only [List.map_map]
  rfl

theorem take_known (s : State) (r : Reads) : PeLevel.known (s.take r) = (PeLevel.known s).does s.provider r.raws ∧ (s.take r).provider = s.provider := by
  rw [take_is]
  obtain ⟨a,b⟩ := State.rest_known r ((s.told ((PeLevel.known s).does s.provider r.raws)).put (works ((PeLevel.known s).gets s.provider r.raws)))
  exact ⟨a,b⟩

/-- With all names as they are in the end, a file adds what it fetches and what it does beside. -/
theorem told_take (g : Names) (s : State) (r : Reads) : (s.take r).told g = ((s.told g).put (works ((PeLevel.known s).gets s.provider r.raws))).rest r := by
  rw [take_is,State.told_rest]
  rfl

theorem rest_none {r : Reads} (a : r.libraries = []) (b : r.bans = []) (c : r.fallbacks = []) (s : State) : s.rest r = s := by
  unfold State.rest; rw [a,b,c]; rfl

theorem put_put (s : State) (a b : List Job) : (s.put a).put b = s.put (a ++ b) := by unfold State.put; simp

end PeQueue
