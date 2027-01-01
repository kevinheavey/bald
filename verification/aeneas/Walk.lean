import GcEdges
import Straight
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Dedup

/-! The worklist of a graph walk visits exactly the sections that its roots reach. -/
open Aeneas Aeneas.Std Result
open bald_gc_edges.walk
namespace Walk
variable {N S M E F : Type} [DecidableEq N]

/-- `b` is reached from `a` along edges. -/
def Reach (targets : N → List N) : N → N → Prop := Relation.ReflTransGen fun a b => b ∈ targets a

/-- `reach` on each target in turn. -/
def reachAll (copies : core.marker.Copy N) (stack : Stack S N) (mark : core.ops.function.FnMut M N Bool) :
    Work S M → List N → Result (Work S M)
  | w, [] => ok w
  | w, t :: ts => do
    let w ← Work.reach copies stack mark w t
    reachAll copies stack mark w ts

/-- `stack` takes back the item it was given last, `mark` says whether its section is new and keeps it, and `edges`
reaches the targets of a section that it can read. It keeps a record of its calls. -/
structure Contract (copies : core.marker.Copy N) (stack : Stack S N) (mark : core.ops.function.FnMut M N Bool)
    (edges : Edges E N (Work S M) F) (items : S → List N) (held : M → Finset N) (calls : E → List N) (reads : N → Bool)
    (targets : N → List N) : Prop where
  push : ∀ s n, (items s).length < Std.Usize.max → ∃ s', stack.push s n = ok s' ∧ items s' = items s ++ [n]
  pop : ∀ s, ∃ s', stack.pop s = ok ((items s).getLast?,s') ∧ items s' = (items s).dropLast
  marks : ∀ m n, ∃ m', mark.call_mut m n = ok (decide (n ∉ held m),m') ∧ held m' = insert n (held m)
  follow : ∀ e n w, reads n → ∃ e', calls e' = calls e ++ [n] ∧
    edges.follow e n w = (do let w' ← reachAll copies stack mark w (targets n); ok (.Ok (),e',w'))
  refuse : ∀ e n w, reads n = false → ∃ x w' e', edges.follow e n w = ok (.Err x,e',w')

variable {copies : core.marker.Copy N} {stack : Stack S N} {mark : core.ops.function.FnMut M N Bool}
  {edges : Edges E N (Work S M) F} {items : S → List N} {held : M → Finset N} {calls : E → List N} {reads : N → Bool}
  {targets : N → List N}

/-- The queue holds distinct marked sections of the graph `all`. -/
structure Ready (items : S → List N) (held : M → Finset N) (all : Finset N) (w : Work S M) : Prop where
  distinct : (items w.pending).Nodup
  marked : ∀ n ∈ items w.pending, n ∈ held w.mark
  inside : held w.mark ⊆ all

private theorem room {all : Finset N} (small : all.card ≤ Std.Usize.max) {xs : List N} (d : xs.Nodup)
    (h : ∀ n ∈ xs, n ∈ all) : xs.length ≤ Std.Usize.max := by
  rw [← List.toFinset_card_of_nodup d]
  exact (Finset.card_le_card fun n hn => h n (List.mem_toFinset.mp hn)).trans small

/-- A target is queued exactly if it was not marked before. -/
private theorem reach_exact (c : Contract copies stack mark edges items held calls reads targets) {all : Finset N}
    (small : all.card ≤ Std.Usize.max) (w : Work S M) (t : N) (ht : t ∈ all) (h : Ready items held all w) :
    ∃ w', Work.reach copies stack mark w t = ok w' ∧ Ready items held all w' ∧ held w'.mark = insert t (held w.mark) ∧
      items w'.pending = items w.pending ++ (if t ∈ held w.mark then [] else [t]) := by
  obtain ⟨m',run,now⟩ := c.marks w.mark t
  by_cases old : t ∈ held w.mark
  · refine ⟨⟨w.pending,m'⟩,by simp [Work.reach,run,old],⟨h.distinct,fun n hn => ?_,?_⟩,now,by simp [old]⟩
    · change n ∈ held m'
      rw [now]; exact Finset.mem_insert_of_mem (h.marked n hn)
    · change held m' ⊆ all
      rw [now,Finset.insert_eq_of_mem old]; exact h.inside
  · have fresh : (items w.pending ++ [t]).Nodup :=
      List.nodup_append.mpr ⟨h.distinct,by simp,fun a ha b hb => by
        rintro rfl; rw [List.mem_singleton] at hb; exact old (hb ▸ h.marked a ha)⟩
    have fits := room small fresh fun n hn => by
      rcases List.mem_append.mp hn with hn | hn
      · exact h.inside (h.marked n hn)
      · rw [List.mem_singleton.mp hn]; exact ht
    obtain ⟨q,push,is⟩ := c.push w.pending t (by simp at fits; omega)
    refine ⟨⟨q,m'⟩,by simp [Work.reach,run,old,push],⟨by change (items q).Nodup; rw [is]; exact fresh,fun n hn => ?_,?_⟩,
      now,by simp [old,is]⟩
    · change n ∈ held m'
      change n ∈ items q at hn
      rw [now]
      rw [is] at hn
      rcases List.mem_append.mp hn with hn | hn
      · exact Finset.mem_insert_of_mem (h.marked n hn)
      · rw [List.mem_singleton.mp hn]; exact Finset.mem_insert_self _ _
    · change held m' ⊆ all
      rw [now]; exact Finset.insert_subset ht h.inside

/-- Following a section's edges marks its targets and queues the new ones once. -/
private theorem all_reached (c : Contract copies stack mark edges items held calls reads targets) {all : Finset N}
    (small : all.card ≤ Std.Usize.max) :
    ∀ (ts : List N) (w : Work S M), (∀ t ∈ ts, t ∈ all) → Ready items held all w →
      ∃ w' new, reachAll copies stack mark w ts = ok w' ∧ Ready items held all w' ∧ items w'.pending = items w.pending ++ new ∧
        held w'.mark = held w.mark ∪ ts.toFinset ∧ new.Nodup ∧ ∀ n, n ∈ new ↔ n ∈ held w'.mark ∧ n ∉ held w.mark
  | [], w, _, h => ⟨w,[],rfl,h,by simp,by simp,by simp,by simp⟩
  | t :: ts, w, inside, h => by
    obtain ⟨w1,run,h1,marks1,queue1⟩ := reach_exact c small w t (inside t (by simp)) h
    obtain ⟨w2,new,rest,h2,queue2,marks2,nodup,exact_⟩ :=
      all_reached c small ts w1 (fun t ht => inside t (by simp [ht])) h1
    refine ⟨w2,(if t ∈ held w.mark then [] else [t]) ++ new,by simp [reachAll,run,rest],h2,
      by rw [queue2,queue1,List.append_assoc],by rw [marks2,marks1]; ext n; simp,?_,fun n => ?_⟩
    · split
      · simpa using nodup
      · rw [List.singleton_append,List.nodup_cons]
        exact ⟨fun hn => ((exact_ t).mp hn).2 (marks1 ▸ Finset.mem_insert_self _ _),nodup⟩
    · have here : t ∈ held w2.mark := by rw [marks2,marks1]; simp
      rw [List.mem_append,exact_,marks1,Finset.mem_insert]
      by_cases e : n = t
      · subst e
        by_cases old : n ∈ held w.mark <;> simp [old,here]
      · by_cases old : t ∈ held w.mark <;> simp [old,e]


private theorem fewer {all old now : Finset N} (inside : now ⊆ all) (grows : old ⊆ now) {new : List N}
    (nodup : new.Nodup) (exact_ : ∀ n, n ∈ new ↔ n ∈ now ∧ n ∉ old) : new.length + (all \ now).card ≤ (all \ old).card := by
  rw [← List.toFinset_card_of_nodup nodup,← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card fun m hm => ?_
    rw [Finset.mem_union,List.mem_toFinset,exact_,Finset.mem_sdiff] at hm
    rw [Finset.mem_sdiff]
    rcases hm with hm | hm
    · exact ⟨inside hm.1,hm.2⟩
    · exact ⟨hm.1,fun h => hm.2 (grows h)⟩
  · rw [Finset.disjoint_left]
    intro m hm hm'
    rw [List.mem_toFinset,exact_] at hm
    exact (Finset.mem_sdiff.mp hm').2 hm.1

private theorem listed {seen rest last first old now start new : Prop} (o : seen ∨ rest ∨ last ↔ first ∨ (old ∧ ¬start))
    (e : new ↔ now ∧ ¬old) (g : old → now) (h : start → old) : (seen ∨ last) ∨ rest ∨ new ↔ first ∨ (now ∧ ¬start) := by
  by_cases old <;> by_cases start <;> by_cases now <;> simp_all <;> tauto

/-- What holds between two expansions. `start` was marked and `first` was queued when the walk began. -/
private structure Between (items : S → List N) (held : M → Finset N) (calls : E → List N) (targets : N → List N)
    (all start : Finset N) (first before : List N) (w : Work S M) (e : E) (seen : List N) : Prop where
  ready : Ready items held all w
  grows : start ⊆ held w.mark
  reached : ∀ n ∈ held w.mark, ∃ a ∈ start, Reach targets a n
  followed : ∀ n ∈ held w.mark, n ∈ items w.pending ∨ ∀ t ∈ targets n, t ∈ held w.mark
  log : calls e = before ++ seen
  once : (seen ++ items w.pending).Nodup
  whole : ∀ n, n ∈ seen ++ items w.pending ↔ n ∈ first ∨ (n ∈ held w.mark ∧ n ∉ start)

/-- What `expand` leaves in the marks and the record of `edges` if it reads every section. -/
structure Closed (held : M → Finset N) (calls : E → List N) (targets : N → List N) (start : Finset N) (first before : List N)
    (w : Work S M) (e : E) : Prop where
  marks : ∀ n, n ∈ held w.mark ↔ ∃ a ∈ start, Reach targets a n
  once : ∃ seen, calls e = before ++ seen ∧ seen.Nodup ∧ ∀ n, n ∈ seen ↔ n ∈ first ∨ (n ∈ held w.mark ∧ n ∉ start)

private theorem walk (c : Contract copies stack mark edges items held calls reads targets) {all : Finset N}
    (small : all.card ≤ Std.Usize.max) (closed : ∀ n ∈ all, ∀ t ∈ targets n, t ∈ all) (w : Work S M) (e : E)
    (ready : Ready items held all w) (queued : ∀ n ∈ held w.mark, n ∈ items w.pending ∨ ∀ t ∈ targets n, t ∈ held w.mark) :
    expand stack edges w e ⦃ r => match r.1 with
      | .Ok _ => Closed held calls targets (held w.mark) (items w.pending) (calls e) r.2.1 r.2.2
      | .Err _ => ∃ a ∈ held w.mark, ∃ n, Reach targets a n ∧ reads n = false ⦄ := by
  unfold expand expand_loop
  apply loop.spec_decr_nat (fun p => 2 * (all \ held p.1.mark).card + (items p.1.pending).length)
    (fun p => ∃ seen, Between items held calls targets all (held w.mark) (items w.pending) (calls e) p.1 p.2 seen)
  · rintro ⟨u,x⟩ ⟨seen,b⟩
    obtain ⟨s',pop,left⟩ := c.pop u.pending
    dsimp only at b ⊢
    unfold expand_loop.body
    rcases List.eq_nil_or_concat (items u.pending) with none_ | ⟨rest,n,is⟩
    · rw [none_] at pop
      simp only [pop,List.getLast?_nil,bind_ok,uncurry,WP.spec_ok]
      have b1 := b.followed; have b2 := b.whole; have b3 := b.once
      rw [none_] at b1 b2 b3
      refine ⟨fun n => ⟨b.reached n,?_⟩,seen,b.log,by simpa using b3,by simpa using b2⟩
      rintro ⟨a,ha,path⟩
      induction path with
      | refl => exact b.grows ha
      | tail _ step ih => exact (b1 _ ih).resolve_left (by simp) _ step
    · rw [List.concat_eq_append] at is
      rw [is] at pop left
      rw [List.dropLast_concat] at left
      simp only [List.getLast?_append,List.getLast?_singleton,Option.some_or] at pop
      have hn : n ∈ held u.mark := b.ready.marked n (by rw [is]; simp)
      obtain ⟨a,ha,path⟩ := b.reached n hn
      cases ok_ : reads n with
      | false =>
        obtain ⟨y,u',x',run⟩ := c.refuse x n ⟨s',u.mark⟩ ok_
        simp only [pop,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from,bind_tc_ok,uncurry,WP.spec_ok]
        exact ⟨a,ha,n,path,ok_⟩
      | true =>
        have d := b.ready.distinct
        rw [is,List.nodup_append] at d
        have ready' : Ready items held all (⟨s',u.mark⟩ : Work S M) :=
          ⟨by change (items s').Nodup; rw [left]; exact d.1,
            fun m hm => b.ready.marked m (by change m ∈ items s' at hm; rw [is,← left]; simp [hm]),b.ready.inside⟩
        obtain ⟨u',new,run,ready2,queue,marks,nodup,exact_⟩ :=
          all_reached c small (targets n) ⟨s',u.mark⟩ (closed n (b.ready.inside hn)) ready'
        dsimp only at queue marks exact_
        rw [left] at queue
        obtain ⟨x',log,follow⟩ := c.follow x n ⟨s',u.mark⟩ ok_
        simp only [pop,follow,run,bind_ok,core.result.Result.Insts.CoreOpsTry.branch,uncurry,WP.spec_ok]
        have grows : held u.mark ⊆ held u'.mark := by rw [marks]; exact Finset.subset_union_left
        refine ⟨⟨seen ++ [n],ready2,b.grows.trans grows,fun m hm => ?_,fun m hm => ?_,by rw [log,b.log,List.append_assoc],?_,fun m => ?_⟩,?_⟩
        · rw [marks,Finset.mem_union,List.mem_toFinset] at hm
          rcases hm with hm | hm
          · exact b.reached m hm
          · exact ⟨a,ha,path.tail hm⟩
        · rw [queue]
          by_cases old : m ∈ held u.mark
          · rcases b.followed m old with wait | done
            · rw [is,List.mem_append,List.mem_singleton] at wait
              rcases wait with wait | rfl
              · exact .inl (List.mem_append_left _ wait)
              · refine .inr fun t ht => ?_
                rw [marks]; simp [ht]
            · exact .inr fun t ht => grows (done t ht)
          · exact .inl (List.mem_append_right _ ((exact_ m).mpr ⟨hm,old⟩))
        · have o := b.once
          rw [is] at o
          rw [queue,show seen ++ [n] ++ (rest ++ new) = (seen ++ [n] ++ rest) ++ new by simp]
          refine List.nodup_append.mpr ⟨?_,nodup,fun p hp q hq e => ((exact_ q).mp hq).2 ?_⟩
          · refine (List.Perm.nodup_iff ?_).mp o
            rw [List.append_assoc]
            exact List.Perm.append_left _ List.perm_append_comm
          · subst e
            have : p ∈ seen ++ items u.pending := by rw [is]; simp at hp ⊢; tauto
            rcases (b.whole p).mp this with old | old
            · have : p ∈ held w.mark := ready.marked p old
              exact b.grows this
            · exact old.1
        · have o := b.whole m
          rw [is] at o
          rw [queue]
          simp only [List.mem_append,List.mem_singleton] at o ⊢
          exact listed o (exact_ m) (fun h => grows h) (fun h => b.grows h)
        · rw [queue,is]
          have count := fewer ready2.inside grows nodup exact_
          simp only [List.length_append,List.length_singleton]
          omega
  · exact ⟨[],ready,fun _ h => h,fun n hn => ⟨n,hn,.refl⟩,queued,by simp,by simpa using ready.distinct,by simp⟩

/-- If every section that the marked ones reach can be read, a walk returns and marks exactly those sections. It
expands each queued one and each new one once. `all` is any finite part of the graph that no edge leaves. -/
theorem closure (c : Contract copies stack mark edges items held calls reads targets) {all : Finset N}
    (small : all.card ≤ Std.Usize.max) (closed : ∀ n ∈ all, ∀ t ∈ targets n, t ∈ all) (w : Work S M) (e : E)
    (ready : Ready items held all w) (queued : ∀ n ∈ held w.mark, n ∈ items w.pending ∨ ∀ t ∈ targets n, t ∈ held w.mark)
    (readable : ∀ a ∈ held w.mark, ∀ n, Reach targets a n → reads n) :
    ∃ w' e', expand stack edges w e = ok (.Ok (),w',e') ∧
      Closed held calls targets (held w.mark) (items w.pending) (calls e) w' e' := by
  obtain ⟨⟨r,w',e'⟩,run,post⟩ := Straight.result (walk c small closed w e ready queued)
  cases r with
  | Ok => exact ⟨w',e',run,post⟩
  | Err =>
    obtain ⟨a,ha,n,path,bad⟩ := post
    simp [readable a ha n path] at bad

/-- A walk fails only at a section that it reached and could not read. -/
theorem refused (c : Contract copies stack mark edges items held calls reads targets) {all : Finset N}
    (small : all.card ≤ Std.Usize.max) (closed : ∀ n ∈ all, ∀ t ∈ targets n, t ∈ all) (w w' : Work S M) (e e' : E) (x : F)
    (ready : Ready items held all w) (queued : ∀ n ∈ held w.mark, n ∈ items w.pending ∨ ∀ t ∈ targets n, t ∈ held w.mark)
    (failed : expand stack edges w e = ok (.Err x,w',e')) :
    ∃ a ∈ held w.mark, ∃ n, Reach targets a n ∧ reads n = false := by
  have := walk c small closed w e ready queued
  rwa [failed,WP.spec_ok] at this

#print axioms closure
#print axioms refused
end Walk
