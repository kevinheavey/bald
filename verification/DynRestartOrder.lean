import DynRestartReset
import DynLinkInput

/-! In the ordered LLD retry, each lazy load has a live, unresolved
trigger at the exact step where the file joins the population. -/
namespace Relr.Dynamic.Restart
open Link

def Cause (roots : List NameBytes) (a : Schedule) (n : NameBytes) : Prop :=
  n ∈ roots ∨ ∃ x ∈ a, Sum.inr n ∈ demands x.2

theorem causeSymbol (f : Archive.File) (n : NameBytes) :
    Sum.inr n ∈ demands f ↔ (n,Archive.Kind.strongRef) ∈ f.syms := by
  simp [demands,List.mem_filterMap]
  constructor
  · rintro ⟨s,kind,h,rfl,rfl⟩
    assumption
  · intro h
    exact ⟨_,_,h,rfl,rfl⟩

variable {r p : List NameBytes} {a : Schedule} {es : List Link.Event} {n : NameBytes}

theorem Cause.grow (t : Nat) (f : Archive.File) (h : Cause r a n) : Cause r ((t,f)::a) n := by
  rcases h with he|⟨x,hx,h⟩
  · exact .inl he
  · exact .inr ⟨x,.tail _ hx,h⟩

def Absent (a : Schedule) (n : NameBytes) := ∀ x ∈ a, ¬provides x.2 n

inductive Justified (roots : List NameBytes) : Schedule → Prop where
  | start : Justified roots []
  | load {t f a} : Justified roots a →
      (f.eager ∨ ∃ n, Cause roots a n ∧ Absent a n ∧ provides f n) →
      Justified roots ((t,f)::a)

def Wanted (r : List NameBytes) (a : Schedule) (p : List NameBytes) :=
  ∀ n ∈ p, Cause r a n ∧ Absent a n

def Queued (r : List NameBytes) (a : Schedule) (es : List Link.Event) :=
  ∀ n, Sum.inr n ∈ es → Cause r a n

theorem removed (t : Nat) (f : Archive.File) (h : Wanted r a p) :
    Wanted r ((t,f)::a) (p.filter (fun k => !(provides f k))) := by
  intro k hk
  obtain ⟨hp,neg⟩ := List.mem_filter.mp hk
  refine ⟨(h k hp).1.grow t f,?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h'
  · simpa using neg
  · exact (h k hp).2 x h'

theorem queue (t : Nat) (f : Archive.File) (h : Queued r a es) :
    Queued r ((t,f)::a) (demands f ++ es) := by
  intro k hk
  rcases List.mem_append.mp hk with fresh|old
  · exact .inr ⟨(t,f),.head _,fresh⟩
  · exact (h k old).grow t f

theorem walk (fuel time : Nat) (pool : List Archive.File)
    (valid : Justified r a) (pending : Wanted r a p) (ev : Queued r a es) :
    Justified r (visit fuel time pool p a es).reverse := by
  induction fuel generalizing time pool p a es with
  | zero => simpa [visit]
  | succ k ih =>
    cases es with
    | nil => simpa [visit]
    | cons x es =>
      have tail : Queued r a es := fun k h => ev k (.tail _ h)
      cases x with
      | inl f =>
        rw [visit]
        split
        · rename_i yes
          refine ih _ _ (.load valid ?_) (removed _ _ pending) (queue _ _ tail)
          rcases (Bool.or_eq_true _ _).mp yes with eager|wants
          · exact .inl eager
          · obtain ⟨k,hk,h⟩ := List.any_eq_true.mp wants
            exact .inr ⟨k,(pending k hk).1,(pending k hk).2,h⟩
        · exact ih _ _ valid pending tail
      | inr k =>
        rw [visit]
        split
        · exact ih _ _ valid pending tail
        · rename_i no
          have absent : Absent a k := fun x hx h => no (List.any_eq_true.mpr ⟨x,hx,h⟩)
          have reason := ev k (.head _)
          split
          · refine ih _ _ valid ?_ tail
            intro i hi
            rcases List.mem_cons.mp hi with rfl|h
            · exact ⟨reason,absent⟩
            · exact pending i h
          · rename_i f found
            exact ih _ _ (.load valid (.inr ⟨k,reason,absent,(List.find?_eq_some_iff_append.mp found).1⟩))
              (removed _ _ pending) (queue _ _ tail)

theorem ordered (c : Cmd) (x : Input) : Justified c.forced (schedule c x).reverse := by
  refine walk _ _ _ .start ?_ ?_
  · exact fun _ h => ⟨.inl h,by simp [Absent]⟩
  · simp [Queued]

def lld (c : Cmd) (x : Input) (_ : Mode) (s : State nSlots) : State nSlots :=
  let ids := (schedule c x).map (fun f => f.2.id)
  {s with picks := ids, live := ids}

theorem depth (c : Cmd) (x : Input)
    (s : State nSlots) (writes : List (Cell nSlots)) (before after eager : List Nat)
    (sched : writes.Perm (resetOrder nSlots)) (report : s.reports = before ++ after)
    (contest sorted : Bool) :
    let out := rerun .watched true contest sorted s writes before.length eager (lld c x)
    Justified c.forced (schedule c x).reverse ∧ out.picks = (schedule c x).map (fun f => f.2.id) ∧
    out.reports = before := by
  have go : replay .watched true contest sorted = some .depth := rfl
  simp only [rerun,go,restored s writes before after eager sched report]
  exact ⟨ordered c x,rfl,rfl⟩

/-- A deferred member is lazy and cannot answer a pending demand. -/
def Dormant (p : List NameBytes) (pool : List Archive.File) :=
  ∀ f ∈ pool, ¬f.eager ∧ ∀ n ∈ p, ¬provides f n

def Covered (r : List NameBytes) (a : Schedule) (p : List NameBytes) (es : List Link.Event) :=
  ∀ n, Cause r a n → Absent a n → n ∈ p ∨ Sum.inr n ∈ es

theorem Covered.extend (t : Nat) (f : Archive.File) (h : Covered r a p es) :
    Covered r ((t,f)::a) (p.filter fun k => !(provides f k)) (demands f ++ es) := by
  intro k reason absent
  have why : Cause r a k ∨ Sum.inr k ∈ demands f := by
    rcases reason with root|⟨x,hx,dem⟩
    · exact .inl (.inl root)
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact .inr dem
      · exact .inl (.inr ⟨x,hx,dem⟩)
  rcases why with prev|seen
  case inr => exact .inr (List.mem_append.mpr (.inl seen))
  rcases h k prev (fun x hx => absent x (.tail _ hx)) with hp|he
  · exact .inl (List.mem_filter.mpr ⟨hp,by simpa using absent (t,f) (.head _)⟩)
  · exact .inr (List.mem_append.mpr (.inr he))

def incoming (es : List Link.Event) := es.filterMap fun e =>
  match e with
  | .inl f => some f
  | .inr _ => none

theorem freshRefs (f : Archive.File) (es : List Link.Event) :
    incoming (demands f ++ es) = incoming es := by
  have none : incoming (demands f) = [] := by
    simp [incoming,demands,List.filterMap_filterMap]
  unfold incoming at *
  rw [List.filterMap_append,none,List.nil_append]

def weight (fs : List Archive.File) := (fs.flatMap Archive.File.syms).length

theorem sameWeight {fs gs : List Archive.File} (h : fs.Perm gs) : weight fs = weight gs := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [weight] at *; omega
  | swap => simp [weight]; omega
  | trans _ _ a b => exact a.trans b

def Closed (r : List NameBytes) (a : Schedule) (rest : List Archive.File) :=
  ∀ f ∈ rest, ¬f.eager ∧ ∀ k, Cause r a k → Absent a k → ¬provides f k

def Final (r : List NameBytes) (files : List Archive.File) (result : Schedule) :=
  ∃ rest, files.Perm (rest ++ result.map Prod.snd) ∧ Closed r result.reverse rest

theorem Final.change {fs gs : List Archive.File} (h : fs.Perm gs) (done : Final r gs a) :
    Final r fs a := by
  obtain ⟨rest,all,closed⟩ := done
  exact ⟨rest,h.trans all,closed⟩

theorem idle (pool : List Archive.File) (d : Dormant p pool) (c : Covered r a p []) :
    Final r (pool ++ a.map Prod.snd) a.reverse := by
  refine ⟨pool,?_,?_⟩
  · rw [List.map_reverse]
    exact (List.reverse_perm _).symm.append_left _
  · rw [List.reverse_reverse]
    intro f hf
    refine ⟨(d f hf).1,?_⟩
    intro k reason absent
    have h := c k reason absent
    exact (d f hf).2 k (by simpa using h)

theorem drain (fuel time : Nat) (pool : List Archive.File)
    (d : Dormant p pool) (c : Covered r a p es)
    (le : es.length + weight (incoming es) + weight pool ≤ fuel) :
    Final r (incoming es ++ (pool ++ a.map Prod.snd)) (visit fuel time pool p a es) := by
  induction fuel generalizing time pool p a es with
  | zero =>
    have nil : es = [] := List.length_eq_zero_iff.mp (by omega)
    subst es
    exact idle pool d c
  | succ fuel ih =>
    cases es with
    | nil => exact idle pool d c
    | cons e es =>
      cases e with
      | inl f =>
        have w : incoming (.inl f::es) = f :: incoming es := rfl
        rw [w,visit]
        rw [w,List.length_cons] at le
        have step : weight (f::incoming es) = f.syms.length + weight (incoming es) := by simp [weight]
        have tail : Covered r a p es := by
          intro k a b
          simpa using c k a b
        split
        · have bound : (demands f).length ≤ f.syms.length := List.length_filterMap_le _ _
          have h := ih f.id pool (p := p.filter fun n => !(provides f n))
            (fun g hg => ⟨(d g hg).1,fun n hn => (d g hg).2 n (List.mem_filter.mp hn).1⟩)
            (tail.extend f.id f) (by rw [freshRefs,List.length_append]; omega)
          rw [freshRefs,List.map_cons] at h
          exact Final.change (List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)) h
        · rename_i no
          have stay : Dormant p (pool ++ [f]) := by
            intro g hg
            rcases List.mem_append.mp hg with old|new
            · exact d g old
            · have same : g = f := by simpa using new
              subst g
              simpa [List.any_eq_true] using no
          have h := ih f.id _ stay tail (by
            have w' : weight (pool ++ [f]) = weight pool + f.syms.length := by simp [weight]
            omega)
          rw [List.append_assoc pool,List.singleton_append] at h
          exact Final.change (List.perm_middle.symm.trans (List.Perm.append_left _ List.perm_middle.symm)) h
      | inr k =>
        have w : incoming (.inr k::es) = incoming es := rfl
        rw [w,visit]
        rw [w,List.length_cons] at le
        split
        · rename_i yes
          refine ih time pool d ?_ (by omega)
          intro n reason absent
          have ne : k ≠ n := by
            rintro rfl
            obtain ⟨x,hx,t⟩ := List.any_eq_true.mp yes
            exact absent x hx t
          simpa [Ne.symm ne] using c n reason absent
        · split
          · rename_i missing
            refine ih time pool ?_ ?_ (by omega)
            · intro f hf
              refine ⟨(d f hf).1,?_⟩
              intro n hn
              rcases List.mem_cons.mp hn with rfl|old
              · exact List.find?_eq_none.mp missing f hf
              · exact (d f hf).2 n old
            · intro n reason absent
              simpa [or_assoc,or_left_comm] using c n reason absent
          · rename_i f found
            have perm := List.perm_cons_erase (List.mem_of_find?_eq_some found)
            have tail : Covered r ((time,f)::a) (p.filter fun n => !(provides f n)) (demands f ++ es) := by
              intro n reason absent
              have ne : n ≠ k := by
                rintro rfl
                exact absent (time,f) (.head _) (List.find?_eq_some_iff_append.mp found).1
              simpa [ne] using c.extend time f n reason absent
            have stay : Dormant (p.filter fun n => !(provides f n)) (pool.erase f) := by
              intro g hg
              have old := d g (List.mem_of_mem_erase hg)
              exact ⟨old.1,fun n hn => old.2 n (List.mem_filter.mp hn).1⟩
            have h := ih time _ stay tail (by
              have wn : weight pool = f.syms.length + weight (pool.erase f) := by
                rw [sameWeight perm]
                simp [weight]
              have bound : (demands f).length ≤ f.syms.length := List.length_filterMap_le _ _
              rw [freshRefs,List.length_append]
              omega)
            rw [freshRefs,List.map_cons] at h
            exact Final.change (List.Perm.append_left _ ((perm.append_right _).trans List.perm_middle.symm)) h

theorem finished (c : Cmd) (x : Input) : Final c.forced x.candidates (schedule c x) := by
  have eq : ∀ (fs : List Archive.File) (i : Nat),
      fs.foldl (fun k f => k + f.syms.length) i = i + weight fs := by
    intro fs
    induction fs with
    | nil => simp [weight]
    | cons f fs ih => intro i; rw [List.foldl_cons,ih]; simp [weight,Nat.add_assoc]
  have initial : ∀ fs : List Archive.File, incoming (fs.map .inl) = fs := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f fs ih => exact congrArg (List.cons f) ih
  have cov : Covered c.forced [] c.forced (x.candidates.map .inl) := by simp [Covered,Cause]; exact fun _ h _ => h
  unfold schedule
  have done := drain (x.candidates.length + x.candidates.foldl (fun k f => k+f.syms.length) 0)
    0 [] (by simp [Dormant]) cov (by simp [eq,initial,weight])
  simpa [initial] using done

end Relr.Dynamic.Restart
