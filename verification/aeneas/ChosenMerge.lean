import ChosenFate
import PartialLoop

/-! **Bald exports what LLD's rules leave**: `merge_requests` keeps, for each name, the request that `mergeWindows` of the claim keeps. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export_merge
open bald_pe_export_merge.bald_pe_export_request (ExportRequest)
open std.collections.hash.map (HashMap)
open PeParts (spelled)
open PartialLoop (bound returns pushed)
open ParseRun (same branched)
open ChosenRequest ChosenMaps ChosenFate PeLink.Link
namespace ChosenMerge
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable local instance : DecidableEq (ExportRequest × Bool) := Classical.decEq _

/-- The elements that a loop has not taken yet. -/
def left {T : Type} (it : alloc.vec.into_iter.IntoIter T) : List T := alloc.vec.Vec.val (α := T) it

/-- The next element of a vector that a loop takes apart. -/
theorem next_ok {T : Type} {it it' : alloc.vec.into_iter.IntoIter T} {o} (ran : alloc.vec.into_iter.IteratorIntoIter.next it = ok (o,it')) :
    (o = none ∧ left it = []) ∨ ∃ x, o = some x ∧ left it = x :: left it' := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next at ran
  split at ran
  · rename_i is
    cases same ran
    exact .inl ⟨rfl,is⟩
  · rename_i x l is
    cases same ran
    exact .inr ⟨x,rfl,by simp only [left,is,alloc.vec.Vec.from_val]⟩

/-! ## Repeats of objects -/

/-- The requests from the one with number `i` on, each with whether an object made it. -/
def flagged (n : Nat) (i : Nat) : List ExportRequest → List (ExportRequest × Bool)
  | [] => []
  | r :: l => (r,decide (i < n)) :: flagged n (i+1) l

/-- `distinct` for a list that also has requests of the command. -/
noncomputable def skim (seen : List (ExportRequest × Bool)) : List (ExportRequest × Bool) → List (ExportRequest × Bool)
  | [] => []
  | a :: l => if a.2 = true then if a ∈ seen then skim seen l else a :: skim (a :: seen) l else a :: skim seen l

theorem flagged_eq (n : Nat) (l : List ExportRequest) : ∀ i, flagged n i l =
    (l.take (n-i)).map (·,true) ++ (l.drop (n-i)).map (·,false) := by
  induction l with
  | nil => simp [flagged]
  | cons r l ih =>
    intro i
    unfold flagged
    by_cases lt : i < n
    · have : n-i = (n-(i+1))+1 := by omega
      rw [ih,this]
      simp [lt]
    · have : n-i = 0 := by omega
      have : n-(i+1) = 0 := by omega
      rw [ih]
      simp [*]

theorem skim_eq (d o : List ExportRequest) : ∀ seen, skim seen (d.map (·,true) ++ o.map (·,false)) = distinct seen (d.map (·,true)) ++ o.map (·,false) := by
  have rest : ∀ seen, skim seen (o.map (·,false)) = o.map (·,false) := by
    intro seen
    induction o with
    | nil => rfl
    | cons r o ih => simp [skim,ih]
  induction d with
  | nil => intro seen; simpa [distinct] using rest seen
  | cons r d ih =>
    intro seen
    simp only [List.map_cons,List.cons_append,skim,distinct,ite_true]
    split
    · exact ih _
    · rw [ih]; rfl

private theorem insert_seen (seen : std.collections.hash.set.HashSet ExportRequest) (r : ExportRequest) : ∃ b seen',
    std.collections.hash.set.HashSet.insert bald_pe_export_request.ExportRequest.Insts.CoreCmpEq seen r = ok (b,seen') ∧
      (r ∈ seen.keys → b = false ∧ seen' = seen) ∧ (r ∉ seen.keys → b = true ∧ seen'.keys = r :: seen.keys) := by
  have search : ∀ l : List ExportRequest, ∃ b, std.collections.hash.set.search (core.borrow.Borrow.Blanket ExportRequest)
      bald_pe_export_request.ExportRequest.Insts.CoreCmpEq r l = ok b ∧ (b = true ↔ r ∈ l) := by
    intro l
    induction l with
    | nil => exact ⟨false,rfl,by simp⟩
    | cons a l ih =>
      obtain ⟨b,run,is⟩ := ih
      obtain ⟨one,eq,tells⟩ := request_eq a r
      have borrow : core.borrow.Borrow.Blanket.borrow a = ok a := rfl
      cases one with
      | true => exact ⟨true,by simp [std.collections.hash.set.search,borrow,eq],by simp [tells.mp rfl]⟩
      | false =>
        have : r ≠ a := fun h => by simpa using tells.mpr h.symm
        exact ⟨b,by simp [std.collections.hash.set.search,borrow,eq,run],by simp [this,is]⟩
  obtain ⟨b,run,is⟩ := search seen.keys
  unfold std.collections.hash.set.HashSet.insert
  rw [run,bind_tc_ok]
  cases b with
  | true => exact ⟨false,seen,rfl,fun _ => ⟨rfl,rfl⟩,fun no => absurd (is.mp rfl) no⟩
  | false => exact ⟨true,_,rfl,fun yes => by simpa using is.mpr yes,fun _ => ⟨rfl,rfl⟩⟩

theorem without_repeats_ok {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {out}
    (ran : without_repeats requests n = ok out) : out.val = distinct [] ((requests.val.take n.val).map (·,true)) ++ (requests.val.drop n.val).map (·,false) := by
  have goal : out.val = skim [] (flagged n.val 0 requests.val) := by
    unfold without_repeats at ran
    obtain ⟨seen,e,ran⟩ := bound ran
    cases same e
    obtain ⟨it,e,ran⟩ := bound ran
    cases same e
    obtain ⟨en,e,ran⟩ := bound ran
    cases same e
    unfold without_repeats_loop at ran
    refine returns (fun s => s.2.2.val ++ skim (s.2.1.keys.map (·,true)) (flagged n.val s.1.count.val (left s.1.iter)) = skim [] (flagged n.val 0 requests.val))
      (fun out => out.val = skim [] (flagged n.val 0 requests.val)) ?_ ?_ ran
    · rintro ⟨it,seen,done_⟩ r inv ran
      dsimp only at inv ran
      unfold without_repeats_loop.body at ran
      obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next at took
      obtain ⟨⟨x,rest⟩,next,took⟩ := bound took
      rcases next_ok next with ⟨rfl,nil⟩ | ⟨x,rfl,cons⟩
      · cases same took
        cases same ran
        simpa [nil,flagged,skim] using inv
      · obtain ⟨count,more,took⟩ := bound took
        cases same took
        have plus : count.val = it.count.val+1 := by simpa using ParseRun.plus more
        rw [cons,flagged,← plus,skim] at inv
        by_cases lt : it.count.val < n.val
        · rw [ite_eq_left (by simpa using lt)] at inv
          change (if _ then _ else _) = _ at ran
          rw [ite_eq_left (show it.count < n from lt)] at ran
          obtain ⟨copy,e,ran⟩ := bound ran
          rw [request_clone] at e
          cases same e
          obtain ⟨b,seen',e,old,new⟩ := insert_seen seen x
          obtain ⟨⟨_,_⟩,e',ran⟩ := bound ran
          rw [e] at e'
          cases same e'
          by_cases mem : x ∈ seen.keys
          · obtain ⟨no,still⟩ := old mem
            rw [no,still] at ran
            rw [ite_eq_left (by simpa [lt] using mem)] at inv
            change (if false = true then _ else _) = _ at ran
            rw [ite_eq_right (by decide)] at ran
            cases same ran
            exact inv
          · obtain ⟨yes,keys⟩ := new mem
            rw [yes] at ran
            rw [ite_eq_right (by simpa [lt] using mem)] at inv
            change (if true = true then _ else _) = _ at ran
            rw [ite_eq_left rfl] at ran
            obtain ⟨done',push,ran⟩ := bound ran
            cases same ran
            dsimp only
            rw [pushed _ push,keys]
            simpa [lt] using inv
        · rw [ite_eq_right (by simpa using lt)] at inv
          change (if _ then _ else _) = _ at ran
          rw [ite_eq_right (show ¬it.count < n from lt)] at ran
          obtain ⟨done',push,ran⟩ := bound ran
          cases same ran
          dsimp only
          rw [pushed _ push]
          simpa [lt] using inv
    · rfl
  rw [goal,flagged_eq,skim_eq]
  simp

/-! ## The loop that merges -/

variable (marks : ExportRequest → List String)

/-- What the requests of `l` leave for a name. -/
def leaves (k : List Std.U8) (l : List (ExportRequest × Bool)) : Option (ExportRequest × Bool) :=
  (l.filter fun a => decide (listed a.1 = k)).foldl (settle (wish marks)) none

theorem settle_mem {l : List (ExportRequest × Bool)} : ∀ {s a}, l.foldl (settle (wish marks)) s = some a → s = some a ∨ a ∈ l := by
  induction l with
  | nil => exact fun h => .inl h
  | cons b l ih =>
    intro s a h
    rcases ih h with here | later
    · unfold settle at here
      cases s with
      | none => exact .inr (by simp at here; simp [here])
      | some c =>
        dsimp only at here
        split at here
        · exact .inr (by simp at here; simp [here])
        · exact .inl here
    · exact .inr (List.mem_cons_of_mem _ later)

theorem leaves_mem {k} {l : List (ExportRequest × Bool)} {a} (h : leaves marks k l = some a) : a ∈ l := by
  rcases settle_mem marks h with no | mem
  · cases no
  · exact (List.mem_filter.mp mem).1

theorem leaves_more (k : List Std.U8) (l : List (ExportRequest × Bool)) (a : ExportRequest × Bool) :
    leaves marks k (l ++ [a]) = if k = listed a.1 then settle (wish marks) (leaves marks k l) a else leaves marks k l := by
  unfold leaves
  rw [List.filter_append,List.foldl_append]
  by_cases eq : k = listed a.1
  · simp [eq]
  · have : ¬listed a.1 = k := fun h => eq h.symm
    simp [eq,this]

theorem copied (s : bstr.bstr.BStr) : bstr.bstr.BStr.Insts.CoreOpsDerefDerefSliceU8.deref s = ok s ∧
    SliceU8.Insts.BstrExt_sliceByteSlice.as_bytes s = ok s ∧
    ∃ n : Name, bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from s = ok n ∧ n.bytes.val = s.val := by
  obtain ⟨v,run,e⟩ := Straight.result (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  subst e
  refine ⟨rfl,rfl,⟨⟨s⟩⟩,?_,rfl⟩
  simp [bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from,alloc.slice.Slice.to_vec,run,bstr.bstring.BString.new,
    bstr.bstring.BString.Insts.CoreConvertFromVecU8.from]

theorem merge_loop {all : List ExportRequest} (tells : Faithful marks all) {it w d w' d' m'}
    (within : ∀ a ∈ left it, a.1 ∈ all) (ran : merge_requests_loop0 it w d ⟨[]⟩ = ok (w',d',m')) :
    Once m' ∧ ∀ k, held m' k = leaves marks k (left it) := by
  unfold merge_requests_loop0 at ran
  refine returns (fun s => ∃ pre, pre ++ left s.1 = left it ∧ Once s.2.2.2 ∧ ∀ k, held s.2.2.2 k = leaves marks k pre)
    (fun r => Once r.2.2 ∧ ∀ k, held r.2.2 k = leaves marks k (left it)) ?_ ?_ ran
  case refine_2 => exact ⟨[],rfl,List.Pairwise.nil,fun _ => rfl⟩
  rintro ⟨jt,w,d,m⟩ r ⟨pre,parts,once,holds⟩ ran
  dsimp only at parts once holds
  unfold merge_requests_loop0.body at ran
  obtain ⟨⟨o,jt'⟩,took,ran⟩ := bound ran
  rcases next_ok took with ⟨rfl,nil⟩ | ⟨⟨a,dir⟩,rfl,cons⟩
  · cases same ran
    rw [nil,List.append_nil] at parts
    exact ⟨once,parts ▸ holds⟩
  -- The state after any of the branches.
  have next (m' : HashMap Name (ExportRequest × Bool)) (once' : Once m')
      (h : ∀ k, held m' k = if k = listed a then settle (wish marks) (held m (listed a)) (a,dir) else held m k) :
      ∃ pre, pre ++ left jt' = left it ∧ Once m' ∧ ∀ k, held m' k = leaves marks k pre := by
    refine ⟨pre ++ [(a,dir)],by rw [← parts,cons]; simp,once',fun k => ?_⟩
    rw [h,leaves_more]
    by_cases eq : k = listed a
    · simp [eq,holds]
    · simp [eq,holds]
  obtain ⟨text,named,is⟩ := table_name a
  obtain ⟨_,e,ran⟩ := bound ran
  rw [named] at e
  cases same e
  obtain ⟨back,looked,_,none_,put,keep⟩ := get_mut_ok (eq := bstr.bstring.BString.Insts.CoreCmpEq)
    (hash := bstr.bstring.BString.Insts.CoreHashHash) (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher)
    (hash' := bstr.bstr.BStr.Insts.CoreHashHash) (borrow := bstr.bstring.BString.Insts.CoreBorrowBorrowBStr)
    (eq' := bstr.bstr.BStr.Insts.CoreCmpEq) m text (listed a) (fun e => (by_text text e).trans (by rw [is]))
  obtain ⟨⟨_,_⟩,e,ran⟩ := bound ran
  rw [looked] at e
  cases same e
  cases there : held m (listed a) with
  | none =>
    simp only [there] at ran
    obtain ⟨one,two,key,copy,text'⟩ := copied text
    obtain ⟨_,e,ran⟩ := bound ran
    cases same (one.symm.trans e)
    obtain ⟨_,e,ran⟩ := bound ran
    cases same (two.symm.trans e)
    obtain ⟨_,e,ran⟩ := bound ran
    cases same (copy.symm.trans e)
    obtain ⟨old,m2,stored,has,kept⟩ := insert_ok (hash := bstr.bstring.BString.Insts.CoreHashHash)
      (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) (back none) key (a,dir)
    obtain ⟨⟨_,_⟩,e,ran⟩ := bound ran
    rw [stored] at e
    cases same e
    cases same ran
    rw [none_ there] at has kept
    refine next _ (kept once) fun k => ?_
    rw [has,text',is,there]
    rfl
  | some kept =>
    obtain ⟨p,pd⟩ := kept
    simp only [there] at ran put none_
    obtain ⟨f,fated,ran⟩ := bound ran
    have mp : p ∈ all := within _ (by rw [← parts]; exact List.mem_append_left _ (leaves_mem marks ((holds _).symm.trans there)))
    have mr : a ∈ all := within (a,dir) (by rw [← parts,cons]; simp)
    have wins := fate_ok tells mp mr fated
    -- Nothing changes if the kept request stays.
    have stays (no : f ≠ .Counts) : ∀ k, held (back (some (p,pd))) k = if k = listed a then settle (wish marks) (held m (listed a)) (a,dir) else held m k := by
      intro k
      rw [put _ (by simp),there]
      have : ¬(wish marks (a,dir)).beats (wish marks (p,pd)) = true := fun h => no (wins.mpr h)
      simp [settle,this]
    cases f with
    | Counts =>
      cases same ran
      refine next _ (keep once _) fun k => ?_
      rw [put _ (by simp),there]
      simp [settle,wins.mp rfl]
    | Ignored =>
      cases same ran
      exact next _ (keep once _) (stays (by simp))
    | Dropped =>
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      cases same ran
      exact next _ (keep once _) (stays (by simp))
    | Warned =>
      obtain ⟨_,_,ran⟩ := bound ran
      obtain ⟨_,_,ran⟩ := bound ran
      cases same ran
      exact next _ (keep once _) (stays (by simp))

/-! ## The map that Bald goes on with -/

private theorem once_perm {V : Type} {l l' : List (Name × V)} (p : l'.Perm l) (h : Once ⟨l⟩) : Once ⟨l'⟩ :=
  (p.pairwise_iff fun h => h.symm).mpr h

theorem copy_ok {m : HashMap Name (ExportRequest × Bool)} (once : Once m) {n : HashMap Name ExportRequest}
    (ran : merge_requests_loop1 (core.slice.Slice.ties m.entries).val ⟨[]⟩ = ok n) : Once n ∧ ∀ k, held n k = (held m k).map (·.1) := by
  have whole : Once ⟨(core.slice.Slice.ties m.entries).val⟩ := once_perm (core.slice.Slice.ties m.entries).property once
  have same_ : ∀ k v, held ⟨(core.slice.Slice.ties m.entries).val⟩ k = some v ↔ held m k = some v := by
    intro k v
    rw [held_iff whole,held_iff once]
    simp only [(core.slice.Slice.ties m.entries).property.mem_iff]
  generalize (core.slice.Slice.ties m.entries).val = es at ran whole same_
  have copied : Once n ∧ ∀ k, held n k = (held ⟨es⟩ k).map (·.1) := by
    unfold merge_requests_loop1 at ran
    refine returns (fun s => ∃ pre, pre ++ s.1 = es ∧ Once s.2 ∧ ∀ k, held s.2 k = (held ⟨pre⟩ k).map (·.1))
      (fun n => Once n ∧ ∀ k, held n k = (held ⟨es⟩ k).map (·.1)) ?_ ?_ ran
    case refine_2 => exact ⟨[],rfl,List.Pairwise.nil,fun _ => rfl⟩
    rintro ⟨it,n⟩ r ⟨pre,parts,once,holds⟩ ran
    dsimp only at parts once holds
    unfold merge_requests_loop1.body at ran
    obtain ⟨⟨o,it'⟩,took,ran⟩ := bound ran
    cases same took
    cases it with
    | nil =>
      cases same ran
      rw [List.append_nil] at parts
      exact ⟨once,parts ▸ holds⟩
    | cons e it =>
      obtain ⟨key,q,dir⟩ := e
      obtain ⟨old,n',stored,has,kept⟩ := insert_ok (hash := bstr.bstring.BString.Insts.CoreHashHash)
        (build := rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher) n key q
      obtain ⟨⟨_,_⟩,e,ran⟩ := bound ran
      cases same (stored.symm.trans e)
      cases same ran
      refine ⟨pre ++ [(key,q,dir)],by rw [← parts]; simp,kept once,fun k => ?_⟩
      have fresh : held ⟨pre⟩ key.bytes.val = none := by
        rw [← parts] at whole
        have apart := (List.pairwise_append.mp whole).2.2
        simp only [held,Option.map_eq_none_iff,List.find?_eq_none,decide_eq_true_eq]
        exact fun e mem => apart e mem (key,q,dir) (by simp)
      rw [has]
      have later : held ⟨pre ++ [(key,q,dir)]⟩ k = (held ⟨pre⟩ k).or (if key.bytes.val = k then some (q,dir) else none) := by
        simp only [held,List.find?_append]
        by_cases eq : key.bytes.val = k
        · cases pre.find? fun e => decide (e.1.bytes.val = k) <;> simp [eq]
        · cases pre.find? fun e => decide (e.1.bytes.val = k) <;> simp [eq]
      by_cases eq : k = key.bytes.val
      · rw [later,eq,fresh]
        simp
      · have : ¬key.bytes.val = k := fun h => eq h.symm
        rw [later,holds]
        simp [eq,this]
  refine ⟨copied.1,fun k => ?_⟩
  rw [copied.2]
  congr 1
  exact Option.ext fun v => same_ k v

/-- The requests of a link: those of objects are the first `n`. -/
def told (requests : List ExportRequest) (n : Nat) : List (ExportRequest × Bool) := (requests.take n).map (·,true) ++ (requests.drop n).map (·,false)

/-- What the claim leaves of them. -/
def left_over (requests : List ExportRequest) (n : Nat) : List (ExportRequest × Bool) :=
  (mergeWindows (wish marks) (fun a => (a.1,false)) (told requests n)).chosen

private theorem leaves_eq (requests : List ExportRequest) (n : Nat) (k : List Std.U8) :
    (leaves marks k (distinct [] ((requests.take n).map (·,true)) ++ (requests.drop n).map (·,false))).map (·.1) =
      (standing (wish marks) (spelled k) (left_over marks requests n)).map (·.1) := by
  have objects : (told requests n).partition (fun a => (wish marks a).directive) =
      ((requests.take n).map (·,true),(requests.drop n).map (·,false)) := by
    unfold told
    generalize requests.take n = d
    generalize requests.drop n = o
    rw [List.partition_eq_filter_filter]
    simp [List.filter_append,List.filter_map,Function.comp_def,wish]
  have called : (fun a : ExportRequest × Bool => (wish marks a).name == spelled k) = fun a => decide (listed a.1 = k) := by
    funext a
    exact Bool.eq_iff_iff.mpr (by simpa [wish] using ⟨SpelledOrder.spelled_inj,congrArg spelled⟩)
  rw [left_over,(windows_standing (wish marks) (fun a => (a.1,false)) (told requests n) (fun _ => rfl)).2,objects,called]
  have : leaves marks k (distinct [] ((requests.take n).map (·,true)) ++ (requests.drop n).map (·,false)) =
      (((requests.take n).map (·,true) ++ (requests.drop n).map (·,false)).filter fun a => decide (listed a.1 = k)).foldl (settle (wish marks)) none := by
    unfold leaves
    rw [List.filter_append,List.foldl_append,List.filter_append,List.foldl_append,distinct_filter]
    congr 1
    refine distinct_settles _ (fun d mem => ?_) _ _ (by simp) (by simp)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp mem).1
    rfl
  rw [this,Option.map_map]
  congr 1
  funext a
  simp only [Function.comp]
  split <;> rfl

/-- **Bald keeps the requests that the claim keeps**, each under the name that the table shows. -/
theorem windows_merged {requests : alloc.vec.Vec ExportRequest} {n : Std.Usize} {w d w' d' m} (tells : Faithful marks requests.val)
    (ran : merge_requests requests n w d = ok (.Ok m,w',d')) : Once m ∧ ∀ (k : List Std.U8) (r : ExportRequest),
      held m k = some r ↔ listed r = k ∧ ∃ a ∈ left_over marks requests.val n.val, a.1 = r := by
  unfold merge_requests at ran
  obtain ⟨flat,first,ran⟩ := bound ran
  obtain ⟨r,refused,ran⟩ := bound ran
  obtain ⟨cf,go,ran⟩ := bound ran
  obtain ⟨_,rfl,rfl⟩ | ⟨e,rfl,rfl⟩ := branched.mp go
  case inr =>
    obtain ⟨r1,back,ran⟩ := bound ran
    cases same ran
    exact (ParseRun.residual back).elim
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨⟨w1,d1,m1⟩,looped,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,_,ran⟩ := bound ran
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨_,e,ran⟩ := bound ran
  cases same e
  obtain ⟨m2,copied,ran⟩ := bound ran
  cases same ran
  have flat_ := without_repeats_ok first
  have within : ∀ a ∈ left (T := ExportRequest × Bool) flat, a.1 ∈ requests.val := by
    intro a mem
    have mem : a ∈ flat.val := mem
    rw [flat_] at mem
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨r,there,rfl⟩ := List.mem_map.mp (distinct_mem mem)
      exact List.mem_of_mem_take there
    · obtain ⟨r,there,rfl⟩ := List.mem_map.mp mem
      exact List.mem_of_mem_drop there
  obtain ⟨once,holds⟩ := merge_loop marks tells within looped
  obtain ⟨once',holds'⟩ := copy_ok once copied
  refine ⟨once',fun k r => ?_⟩
  rw [holds',holds]
  change (leaves marks k flat.val).map (·.1) = _ ↔ _
  rw [flat_,leaves_eq]
  have single := (windows_standing (wish marks) (fun a => (a.1,false)) (told requests.val n.val) (fun _ => rfl)).1
  constructor
  · intro found
    obtain ⟨a,stands,rfl⟩ := Option.map_eq_some_iff.mp found
    obtain ⟨mem,called⟩ := (standing_iff _ single).mp stands
    exact ⟨SpelledOrder.spelled_inj called,a,mem,rfl⟩
  · rintro ⟨rfl,a,mem,rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨a,(standing_iff _ single).mpr ⟨mem,rfl⟩,rfl⟩

#print axioms without_repeats_ok
#print axioms merge_loop
#print axioms copy_ok
#print axioms windows_merged
end ChosenMerge
