import PeScan

/-! The loop of Bald's walk over the libraries for GNU ld, in plain Lean: names that were asked for wait in a queue for the next file
that has them, and the files of the command line are read when their turn comes. It loads the members that `Passes` says. -/
namespace PeScan
open CoreLink

/-- A library's place on the command, and the member's offset in it. -/
abbrev Member := Nat × Nat

/-- The place of an entry of the queue: the visit of the library, the sweep over it, the library and the member's offset. -/
structure Key where
  event : Nat
  pass : Nat
  slot : Nat
  offset : Nat
  deriving DecidableEq

def Key.member (k : Key) : Member := (k.slot,k.offset)

/-- A file of the command line, with the visit in which it is read. -/
structure Named where
  event : Nat
  look : Look
  defines : List Nat
  needs : List Nat

/-- The files of a link. What a member defines and asks for may depend on those loaded before. -/
structure World where
  look : Key → Look
  /-- The members that each look is at. -/
  spot : Look → Member → Prop
  named : List Named
  lists : Nat → Member → Prop
  defines : List Member → Member → List Nat
  needs : List Member → Member → List Nat

/-- The names with a definition, the names asked for, the members loaded and the number of files of the command line that were read. -/
structure Now where
  defined : Nat → Bool
  asked : Nat → Bool
  loaded : List Member
  read : Nat

def Now.open_ (s : Now) (n : Nat) : Prop := s.asked n = true ∧ s.defined n = false

def Now.take (s : Now) (defines needs : List Nat) : Now :=
  {s with defined := fun n => s.defined n || decide (n ∈ defines), asked := fun n => s.asked n || decide (n ∈ needs)}

/-- A member, or a file of the command line. -/
abbrev File := Member ⊕ Nat

variable (w : World)

def Now.member (s : Now) (m : Member) : Now := {s.take (w.defines s.loaded m) (w.needs s.loaded m) with loaded := s.loaded ++ [m]}
def Now.file (s : Now) (f : Named) : Now := {s.take f.defines f.needs with read := s.read+1}

/-- A name that is asked for, or a file of the command line, which nobody has to ask for. -/
abbrev Wish := Nat ⊕ Nat

def Opens (s : Now) : Wish → Prop
  | .inl n => s.open_ n
  | .inr i => s.read ≤ i ∧ i < w.named.length

def Gives (s : Now) : Wish → File → Prop
  | .inl n, .inl m => w.lists n m ∧ m ∉ s.loaded
  | .inr i, .inr j => i = j ∧ s.read ≤ i
  | _, _ => False

open Classical in
noncomputable def search : Search Now File where
  wants s m := decide (∃ n, Opens w s n ∧ Gives w s n m)
  load s
    | .inl m => .ok (s.member w m)
    | .inr i => match w.named[i]? with
      | some f => if s.read = i then .ok (s.file f) else .error "out of order"
      | none => .error "no such file"

def World.at_ (t : Look) : File → Prop
  | .inl m => w.spot t m
  | .inr i => ∃ f, w.named[i]? = some f ∧ f.look = t

theorem names : Names (search w) (Opens w) (Gives w) where
  wants s m := by simp [search]
  less s u m m' n ok h := by
    unfold search at ok
    cases m with
    | inl m =>
      cases ok
      cases n <;> cases m' <;> simp only [Gives,Now.member,Now.take,List.mem_append,not_or] at h ⊢
      · exact ⟨h.1,h.2.1⟩
      · exact h
    | inr i =>
      dsimp only at ok
      split at ok
      · split at ok
        · cases ok; cases n <;> cases m' <;> simp_all [Gives,Now.file,Now.take]; omega
        · cases ok
      · cases ok
  once s u m n ok h := by
    unfold search at ok
    cases m with
    | inl m => cases ok; cases n <;> simp_all [Gives,Now.member,Now.take]
    | inr i =>
      dsimp only at ok
      split at ok
      · split at ok
        · cases ok; cases n <;> simp_all [Gives,Now.file,Now.take]; omega
        · cases ok
      · cases ok

/-- The queue of the loop. -/
abbrev Queue := List (Key × Nat)

/-- The files of the command line stand in the order of their visits, each at its own place. -/
structure World.Fine : Prop where
  one : ∀ t m n, w.spot t m → w.spot t n → m = n
  /-- No file of the command line is where a library is. -/
  apart : ∀ f ∈ w.named, ∀ m, ¬w.spot f.look m
  row : w.named.Pairwise fun a b => a.look.Lt b.look
  /-- A place in the queue comes after the files that are read in an earlier visit or in the same one, and before the others. -/
  after : ∀ f ∈ w.named, ∀ k, f.event ≤ k.event → f.look.Lt (w.look k)
  before : ∀ f ∈ w.named, ∀ k, k.event < f.event → (w.look k).Lt f.look
  up : ∀ a b : Key, (a.event < b.event ∨ (a.event = b.event ∧ (a.pass < b.pass ∨ (a.pass = b.pass ∧ (a.slot < b.slot ∨ (a.slot = b.slot ∧ a.offset ≤ b.offset)))))) →
    ¬(w.look b).Lt (w.look a)
  /-- Only this member is at the place of a key. -/
  here : ∀ k m, w.spot (w.look k) m → m = k.member

/-- `k` is where the scan comes next to a file that has the name, after `t`. -/
structure Next (loaded : List Member) (t : Look) (n : Nat) (k : Option Key) : Prop where
  later : ∀ x, k = some x → t.Lt (w.look x)
  first : ∀ t' m, t.Lt t' → w.spot t' m → w.lists n m → m ∉ loaded → ∃ x, k = some x ∧ ¬t'.Lt (w.look x)
  has : ∀ x, k = some x → w.lists n x.member ∧ w.spot (w.look x) x.member

/-- The files of the command line that are left, as entries. -/
def left (read : Nat) : List (Look × Wish) := ((w.named.zipIdx).drop read).map fun p => (p.1.look,.inr p.2)
def entries (q : Queue) : List (Look × Wish) := q.map fun e => (w.look e.1,.inl e.2)

variable {w}

theorem left_cons {i : Nat} {f : Named} (h : w.named[i]? = some f) : left w i = (f.look,.inr i) :: left w (i+1) := by
  unfold left
  obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons (by simpa using lt)]
  simp [e]

theorem mem_left {i : Nat} {e : Look × Wish} (h : e ∈ left w i) : ∃ (j : Nat) (f : Named), i ≤ j ∧ w.named[j]? = some f ∧ e = (f.look,.inr j) := by
  obtain ⟨p,mp,rfl⟩ := List.mem_map.mp h
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp mp
  rw [List.getElem?_drop] at hk
  have := List.mem_iff_getElem?.mpr ⟨_,hk⟩
  obtain ⟨p1,p2⟩ := p
  have := List.getElem?_zipIdx (l := w.named) (i := 0) (j := i+k)
  rw [hk] at this
  cases there : w.named[i+k]? with
  | none => simp [there] at this
  | some f => simp [there] at this; obtain ⟨rfl,rfl⟩ := this; exact ⟨_,_,by omega,there,rfl⟩

private theorem step_file {s : Now} {i : Nat} {f : Named} (h : w.named[i]? = some f) (e : s.read = i) : (search w).load s (.inr i) = .ok (s.file f) := by
  simp [search,h,e]

/-- Nothing is lost by looking at files that are loaded already. -/
theorem Next.less {t : Look} {n : Nat} {k : Option Key} (h : Next w [] t n k) (loaded : List Member) : Next w loaded t n k :=
  ⟨h.later,fun t' m a b c _ => h.first t' m a b c (by simp),h.has⟩

variable (w)

/-- When each name is asked for first, on the way of the scan. -/
def Firsts (s0 : Now) (when_ : Nat → Look) : Prop :=
  ∀ ms s last t m u, Scans (search w) w.at_ s0 ms s last → Step (search w) w.at_ s last t m u → ∀ n, s.asked n = false → u.asked n = true → when_ n = t

/-- An entry for an open name is at a file that has the name, and the files between the first reference and that place are all loaded. -/
structure Past (when_ : Nat → Look) (loaded : List Member) (n : Nat) (k : Key) : Prop where
  since : (when_ n).Lt (w.look k)
  has : w.lists n k.member
  spot : w.spot (w.look k) k.member
  before : ∀ t m, (when_ n).Lt t → t.Lt (w.look k) → w.spot t m → w.lists n m → m ∈ loaded

/-- The loop is on the way of the scan from `s0`, and its queue knows the rest. -/
structure Held (s0 : Now) (when_ : Nat → Look) (s : Now) (last : Option Look) (q : Queue) : Prop where
  scans : ∃ ms, Scans (search w) w.at_ s0 ms s last ∧ s.loaded = s0.loaded ++ ms.filterMap Sum.getLeft?
  waits : Waits (Opens w) (Gives w) w.at_ last s (entries w q ++ left w s.read)
  inside : s.read ≤ w.named.length
  asked : ∀ e ∈ q, s.asked e.2 = true
  past : ∀ e ∈ q, s.open_ e.2 → Past w when_ s.loaded e.2 e.1

variable {w} {s0 s : Now} {when_ : Nat → Look} {last : Option Look}

theorem World.Fine.single (fine : w.Fine) (t : Look) (m n : File) (a : w.at_ t m) (b : w.at_ t n) : m = n := by
  cases m with
  | inl m => cases n with
    | inl n => rw [fine.one t m n a b]
    | inr j => obtain ⟨f,hf,rfl⟩ := b; exact absurd a (fine.apart f (List.mem_iff_getElem?.mpr ⟨_,hf⟩) m)
  | inr i => cases n with
    | inl n => obtain ⟨f,hf,rfl⟩ := a; exact absurd b (fine.apart f (List.mem_iff_getElem?.mpr ⟨_,hf⟩) n)
    | inr j =>
      obtain ⟨f,hf,rfl⟩ := a
      obtain ⟨g,hg,same⟩ := b
      obtain ⟨a,ef⟩ := List.getElem?_eq_some_iff.mp hf
      obtain ⟨b,eg⟩ := List.getElem?_eq_some_iff.mp hg
      have pair := List.pairwise_iff_getElem.mp fine.row
      rcases Nat.lt_trichotomy i j with lt | rfl | lt
      · have := pair i j a b lt
        rw [ef,eg,same] at this; simp only [Look.Lt] at this; omega
      · rfl
      · have := pair j i b a lt
        rw [ef,eg,same] at this; simp only [Look.Lt] at this; omega

theorem World.Fine.later (fine : w.Fine) {i j : Nat} {f g : Named} (hf : w.named[i]? = some f) (hg : w.named[j]? = some g) (lt : i < j) : f.look.Lt g.look := by
  obtain ⟨a,ef⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨b,eg⟩ := List.getElem?_eq_some_iff.mp hg
  have := List.pairwise_iff_getElem.mp fine.row i j a b lt
  rwa [ef,eg] at this

/-- An entry for a member comes before all files that are left. -/
theorem World.Fine.ahead (fine : w.Fine) {read : Nat} {k : Key} (files : ∀ f, w.named[read]? = some f → k.event < f.event) (e) (h : e ∈ left w read) : ¬e.1.Lt (w.look k) := by
  obtain ⟨j,g,le,hg,rfl⟩ := mem_left h
  have lt : read < w.named.length := by have := (List.getElem?_eq_some_iff.mp hg).1; omega
  have hf := List.getElem?_eq_getElem lt
  have one := fine.before _ (List.getElem_mem lt) k (files _ hf)
  by_cases e : read = j
  · subst e; rw [hf] at hg; cases hg
    simp only [Look.Lt] at *; omega
  · have := fine.later hf hg (by omega)
    simp only [Look.Lt] at *; omega

/-- **At the start**, nothing is asked for. -/
theorem Held.start (read : s0.read = 0) (none_ : ∀ n, ¬s0.open_ n) : Held w s0 when_ s0 none [] := by
  refine ⟨⟨[],.start,by simp⟩,⟨fun n t m _ a o g => ?_,fun _ _ => .inl nofun⟩,by omega,by simp,by simp⟩
  cases n with
  | inl n => exact absurd o (none_ n)
  | inr i => cases m with
    | inl => cases g
    | inr j =>
      obtain ⟨rfl,_⟩ := g
      obtain ⟨f,hf,rfl⟩ := a
      refine ⟨(f.look,.inr i),?_,rfl,by simp only [Look.Lt]; omega⟩
      simp only [entries,List.map_nil,List.nil_append,left,read,List.drop_zero]
      exact List.mem_map.mpr ⟨(f,i),List.mem_iff_getElem?.mpr ⟨i,by simp [List.getElem?_zipIdx,hf]⟩,rfl⟩

theorem Held.same {q r : Queue} (h : Held w s0 when_ s last q) (same : ∀ e, e ∈ q ↔ e ∈ r) : Held w s0 when_ s last r := by
  refine ⟨h.scans,h.waits.same fun e => ?_,h.inside,fun e m => h.asked e ((same e).mpr m),fun e m => h.past e ((same e).mpr m)⟩
  simp only [entries,List.mem_append,List.mem_map,same]

theorem Held.drop {k : Key} {n : Nat} {q : Queue} (h : Held w s0 when_ s last ((k,n)::q)) (gone : ¬s.open_ n) : Held w s0 when_ s last q :=
  ⟨h.scans,h.waits.drop gone,h.inside,fun e m => h.asked e (by simp [m]),fun e m => h.past e (by simp [m])⟩

theorem Past.more {loaded : List Member} {n : Nat} {k : Key} (h : Past w when_ loaded n k) (m : Member) : Past w when_ (loaded ++ [m]) n k :=
  ⟨h.since,h.has,h.spot,fun t m a b c d => by simp [h.before t m a b c d]⟩

/-- The first place for a name that was just asked for. -/
theorem Next.past {loaded : List Member} {n : Nat} {k : Key} (h : Next w [] (when_ n) n (some k)) : Past w when_ loaded n k := by
  refine ⟨h.later k rfl,(h.has k rfl).1,(h.has k rfl).2,fun t m a b c d => ?_⟩
  obtain ⟨x,e,no⟩ := h.first t m a c d (by simp)
  cases e; exact absurd b no

/-- The next one, from a place where the file is loaded. -/
theorem Past.next (fine : w.Fine) {loaded : List Member} {n : Nat} {k x : Key} (h : Past w when_ loaded n k) (old : k.member ∈ loaded)
    (next : Next w loaded (w.look k) n (some x)) : Past w when_ loaded n x := by
  have lt := next.later x rfl
  have since := h.since
  refine ⟨by simp only [Look.Lt] at *; omega,(next.has x rfl).1,(next.has x rfl).2,fun t m a b c d => ?_⟩
  by_cases before_ : t.Lt (w.look k)
  · exact h.before t m a before_ c d
  · by_cases behind : (w.look k).Lt t
    · refine Classical.byContradiction fun new => ?_
      obtain ⟨y,e,no⟩ := next.first t m behind c d new
      cases e; exact absurd b no
    · rw [Look.eq before_ behind] at c
      rw [fine.here k m c]; exact old

/-- The next file of the command line has its turn, if nothing waits for an earlier visit. -/
theorem Held.turn (fine : w.Fine) {q : Queue} {f : Named} (h : Held w s0 when_ s last q) (next : w.named[s.read]? = some f) (first : ∀ e ∈ q, f.event ≤ e.1.event) :
    Waits (Opens w) (Gives w) w.at_ last s ((f.look,.inr s.read) :: (entries w q ++ left w (s.read+1))) ∧ (∀ g ∈ entries w q ++ left w (s.read+1), ¬g.1.Lt f.look) ∧
      Step (search w) w.at_ s last f.look (.inr s.read) (s.file f) := by
  have lt := (List.getElem?_eq_some_iff.mp next).1
  have mf := List.mem_iff_getElem?.mpr ⟨_,next⟩
  have waits := h.waits
  rw [left_cons next] at waits
  have waits := waits.same (r := (f.look,.inr s.read) :: (entries w q ++ left w (s.read+1))) fun e => List.perm_middle.mem_iff
  have before_ : ∀ g ∈ entries w q ++ left w (s.read+1), ¬g.1.Lt f.look := by
    intro g mg
    rcases List.mem_append.mp mg with m | m
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m
      have := fine.after f mf e.1 (first e me)
      simp only [Look.Lt] at *; omega
    · obtain ⟨j,g,le,hg,rfl⟩ := mem_left m
      have := fine.later next hg (by omega)
      simp only [Look.Lt] at *; omega
  have look : w.at_ f.look (.inr s.read) := ⟨f,next,rfl⟩
  have step : Step (search w) w.at_ s last f.look (.inr s.read) (s.file f) :=
    waits.step (names w) before_ look (show Opens w s (.inr s.read) from ⟨Nat.le_refl _,lt⟩) (show Gives w s (.inr s.read) (.inr s.read) from ⟨rfl,Nat.le_refl _⟩) (step_file next rfl)
  exact ⟨waits,before_,step⟩

/-- So each name that it asks for and that nothing asked for before is asked for now. -/
theorem Held.now_ (fine : w.Fine) (firsts : Firsts w s0 when_) {q : Queue} {f : Named} (h : Held w s0 when_ s last q) (next : w.named[s.read]? = some f)
    (first : ∀ e ∈ q, f.event ≤ e.1.event) (n : Nat) (m : n ∈ f.needs) (no : s.asked n = false) : when_ n = f.look := by
  obtain ⟨_,scans,_⟩ := h.scans
  exact firsts _ _ _ _ _ _ scans (h.turn fine next first).2.2 n no (by simp [Now.file,Now.take,m])

/-- **The next file of the command line is read**, if nothing waits for an earlier visit. -/
theorem Held.file (fine : w.Fine) (firsts : Firsts w s0 when_) {q : Queue} {f : Named} (h : Held w s0 when_ s last q) (next : w.named[s.read]? = some f)
    (first : ∀ e ∈ q, f.event ≤ e.1.event) (more : Queue) (place : Nat → Option Key)
    (places : ∀ n ∈ f.needs, s.asked n = false → when_ n = f.look → Next w [] f.look n (place n))
    (all : ∀ n ∈ f.needs, s.asked n = false → ∀ k, place n = some k → (k,n) ∈ more)
    (just : ∀ e ∈ more, e.2 ∈ f.needs ∧ s.asked e.2 = false ∧ place e.2 = some e.1) : Held w s0 when_ (s.file f) (some f.look) (more ++ q) := by
  have lt := (List.getElem?_eq_some_iff.mp next).1
  obtain ⟨waits,before_,step⟩ := h.turn fine next first
  obtain ⟨ms,scans,loaded⟩ := h.scans
  have when_new := h.now_ fine firsts next first
  refine ⟨⟨_,.step scans step,by simpa [Now.file,Now.take,List.filterMap_cons] using loaded⟩,?_,lt,fun e me => ?_,fun e me o => ?_⟩
  · refine (waits.load (names w) fine.single (entries w more) before_ step (fun n t m lt' look o g same => ?_) fun g mg => ?_).same fun e => ?_
    · cases n with
      | inr i => cases m with
        | inl => cases g
        | inr j => cases same ⟨by have := g.2; simp only [Now.file,Now.take] at this; omega,o.2⟩; have := g.2; simp only [Now.file,Now.take] at this; omega
      | inl n => cases m with
        | inr => cases g
        | inl m =>
          have old : ¬s.open_ n := fun h => by cases same h
          have o' : (s.asked n = true ∨ n ∈ f.needs) ∧ s.defined n = false ∧ n ∉ f.defines := by
            simpa [Opens,Now.open_,Now.file,Now.take] using o
          have none_ : s.asked n = false := Bool.eq_false_iff.mpr fun h => old ⟨h,o'.2.1⟩
          have mem := o'.1.resolve_left (by simp [none_])
          obtain ⟨x,is,le⟩ := (places n mem none_ (when_new n mem none_)).first t m lt' look g.1 (by simp)
          exact ⟨_,List.mem_map.mpr ⟨_,all n mem none_ x is,rfl⟩,rfl,le⟩
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp mg
      obtain ⟨a,b,c⟩ := just e me
      exact (places _ a b (when_new _ a b)).later _ c
    · simp only [entries,List.map_append,List.append_assoc,Now.file]
  · rcases List.mem_append.mp me with m | m
    · simp [Now.file,Now.take,(just e m).1]
    · simp [Now.file,Now.take,h.asked e m]
  · rcases List.mem_append.mp me with m | m
    · obtain ⟨a,b,c⟩ := just e m
      have := places _ a b (when_new _ a b)
      rw [c,← when_new _ a b] at this
      exact this.past
    · have o' : (s.asked e.2 = true ∨ e.2 ∈ f.needs) ∧ s.defined e.2 = false ∧ e.2 ∉ f.defines := by
        simpa [Now.open_,Now.file,Now.take] using o
      exact h.past e m ⟨h.asked e m,o'.2.1⟩

/-- **An entry moves on** if its file is loaded and the name is still open. -/
theorem Held.again (fine : w.Fine) {k : Key} {n : Nat} {q : Queue} (h : Held w s0 when_ s last ((k,n)::q)) (open_ : s.open_ n) (old : k.member ∈ s.loaded)
    (o : Option Key) (next : Past w when_ s.loaded n k → Next w s.loaded (w.look k) n o) : Held w s0 when_ s last (o.toList.map (·,n) ++ q) := by
  have past := h.past (k,n) (by simp) open_
  have next := next past
  refine ⟨h.scans,(h.waits.move (o.toList.map fun x => (w.look x,.inl n)) (fun m a g => ?_) (fun t m lt a g => ?_) (fun g mg => ?_)).same fun e => ?_,h.inside,fun e me => ?_,fun e me o' => ?_⟩
  · cases m with
    | inr => cases g
    | inl m => cases fine.here k m a; exact g.2 old
  · cases m with
    | inr => cases g
    | inl m =>
      obtain ⟨x,rfl,le⟩ := next.first t m lt a g.1 g.2
      exact ⟨(w.look x,.inl n),by simp,rfl,le⟩
  · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mg
    exact next.later x (by simpa [eq_comm] using mx)
  · simp only [entries,List.map_append,List.map_map,List.append_assoc]; exact .rfl
  · rcases List.mem_append.mp me with m | m
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m; exact open_.1
    · exact h.asked e (by simp [m])
  · rcases List.mem_append.mp me with m | m
    · obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
      obtain rfl : o = some x := by simpa [eq_comm] using mx
      exact past.next fine old next
    · exact h.past e (by simp [m]) o'

/-- The first entry's file has its turn, and what it asks for and nothing asked for before is asked for now. -/
theorem Held.turn_load (fine : w.Fine) (firsts : Firsts w s0 when_) {k : Key} {n : Nat} {q : Queue} (h : Held w s0 when_ s last ((k,n)::q)) (open_ : s.open_ n) (new : k.member ∉ s.loaded)
    (first : ∀ e ∈ q, ¬(w.look e.1).Lt (w.look k)) (files : ∀ f, w.named[s.read]? = some f → k.event < f.event) :
    (∀ g ∈ entries w q ++ left w s.read, ¬g.1.Lt (w.look k)) ∧ Step (search w) w.at_ s last (w.look k) (.inl k.member) (s.member w k.member) ∧
      ∀ n ∈ w.needs s.loaded k.member, s.asked n = false → when_ n = w.look k := by
  have past := h.past (k,n) (by simp) open_
  have before_ : ∀ g ∈ entries w q ++ left w s.read, ¬g.1.Lt (w.look k) := by
    intro g mg
    rcases List.mem_append.mp mg with m | m
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp m; exact first e me
    · exact fine.ahead files g m
  have look : w.at_ (w.look k) (.inl k.member) := past.spot
  have step : Step (search w) w.at_ s last (w.look k) (.inl k.member) (s.member w k.member) :=
    h.waits.step (names w) before_ look (show Opens w s (.inl n) from open_) (show Gives w s (.inl n) (.inl k.member) from ⟨past.has,new⟩) rfl
  obtain ⟨_,scans,_⟩ := h.scans
  exact ⟨before_,step,fun n m no => firsts _ _ _ _ _ _ scans step n no (by simp [Now.member,Now.take,m])⟩

/-- **The first entry's file is loaded.** `place` finds the first place for a name that was not asked for before, and `more_` the next one for `n`. -/
theorem Held.load (fine : w.Fine) (firsts : Firsts w s0 when_) {k : Key} {n : Nat} {q : Queue} (h : Held w s0 when_ s last ((k,n)::q)) (open_ : s.open_ n) (new : k.member ∉ s.loaded)
    (first : ∀ e ∈ q, ¬(w.look e.1).Lt (w.look k)) (files : ∀ f, w.named[s.read]? = some f → k.event < f.event) (more : Queue) (place : Nat → Option Key) (o : Option Key)
    (places : ∀ n ∈ w.needs s.loaded k.member, s.asked n = false → (s.member w k.member).open_ n → when_ n = w.look k → Next w [] (w.look k) n (place n))
    (next : (s.member w k.member).open_ n → Past w when_ (s.member w k.member).loaded n k → Next w (s.member w k.member).loaded (w.look k) n o)
    (all : ∀ n ∈ w.needs s.loaded k.member, s.asked n = false → (s.member w k.member).open_ n → ∀ x, place n = some x → (x,n) ∈ more)
    (still : (s.member w k.member).open_ n → ∀ x, o = some x → (x,n) ∈ more)
    (just : ∀ e ∈ more, (e.2 ∈ w.needs s.loaded k.member ∧ s.asked e.2 = false ∧ (s.member w k.member).open_ e.2 ∧ place e.2 = some e.1) ∨ (e.2 = n ∧ (s.member w k.member).open_ n ∧ o = some e.1)) :
    Held w s0 when_ (s.member w k.member) (some (w.look k)) (more ++ q) := by
  have past := h.past (k,n) (by simp) open_
  obtain ⟨before_,step,when_new⟩ := h.turn_load fine firsts open_ new first files
  obtain ⟨ms,scans,loaded⟩ := h.scans
  have past' := past.more k.member
  have next (o') := next o' past'
  have split (n') (o' : (s.member w k.member).open_ n') : s.asked n' = false ∧ n' ∈ w.needs s.loaded k.member ∨ s.open_ n' := by
    have o' : (s.asked n' = true ∨ n' ∈ w.needs s.loaded k.member) ∧ s.defined n' = false ∧ n' ∉ w.defines s.loaded k.member := by
      simpa [Now.open_,Now.member,Now.take] using o'
    cases a : s.asked n' with
    | true => exact .inr ⟨a,o'.2.1⟩
    | false => exact .inl ⟨rfl,o'.1.resolve_left (by simp [a])⟩
  refine ⟨⟨_,.step scans step,by simp [Now.member,Now.take,loaded]⟩,?_,h.inside,fun e me => ?_,fun e me o' => ?_⟩
  · refine (h.waits.load (names w) fine.single (entries w more) before_ step (fun n' t m lt' look o' g same => ?_) fun g mg => ?_).same fun e => ?_
    · cases n' with
      | inr i => cases m with
        | inl => cases g
        | inr j => cases same ⟨by have := g.2; simpa [Now.member,Now.take] using this,o'.2⟩
      | inl n' => cases m with
        | inr => cases g
        | inl m =>
          by_cases old : s.open_ n'
          · cases same old
            obtain ⟨x,is,le⟩ := (next o').first t m lt' look g.1 g.2
            exact ⟨_,List.mem_map.mpr ⟨_,still o' x is,rfl⟩,rfl,le⟩
          · obtain ⟨no,mem⟩ := (split n' o').resolve_right old
            obtain ⟨x,is,le⟩ := (places n' mem no o' (when_new n' mem no)).first t m lt' look g.1 (by simp)
            exact ⟨_,List.mem_map.mpr ⟨_,all n' mem no o' x is,rfl⟩,rfl,le⟩
    · obtain ⟨e,me,rfl⟩ := List.mem_map.mp mg
      rcases just e me with ⟨a,b,o,c⟩ | ⟨_,b,c⟩
      · exact (places _ a b o (when_new _ a b)).later _ c
      · exact (next b).later _ c
    · simp only [entries,List.map_append,List.append_assoc]; exact .rfl
  · rcases List.mem_append.mp me with m | m
    · rcases just e m with ⟨a,_⟩ | ⟨a,_⟩
      · simp [Now.member,Now.take,a]
      · simp [Now.member,Now.take,a,open_.1]
    · simp [Now.member,Now.take,h.asked e (by simp [m])]
  · rcases List.mem_append.mp me with m | m
    · rcases just e m with ⟨a,b,o,c⟩ | ⟨a,b,c⟩
      · have := places _ a b o (when_new _ a b)
        rw [c,← when_new _ a b] at this
        exact this.past
      · rw [c] at next
        rw [a]
        exact past'.next fine (by simp) (next b)
    · rcases split _ o' with ⟨no,_⟩ | old
      · rw [h.asked e (by simp [m])] at no; cases no
      · exact (h.past e (by simp [m]) old).more _

/-- **When the queue is empty and all files are read, the scan is done.** -/
theorem Held.done (h : Held w s0 when_ s last []) (all : s.read = w.named.length) :
    ∃ ms, Passes (search w) w.at_ (fun _ => True) s0 ms s ∧ s.loaded = s0.loaded ++ ms.filterMap Sum.getLeft? := by
  obtain ⟨ms,scans,loaded⟩ := h.scans
  have none_ : entries w [] ++ left w s.read = [] := by simp [entries,left,all]
  have waits := h.waits
  rw [none_] at waits
  exact ⟨ms,scans.passes (waits.quiet (names w)),loaded⟩

end PeScan
