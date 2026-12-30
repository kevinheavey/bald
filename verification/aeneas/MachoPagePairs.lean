import MachoPageHash
import IteratorStream
import LoopInverse

/-! The page hashes that Bald takes in pairs are the ones that it would take one by one. -/
open Aeneas Aeneas.Std Result bald_macho_sign
open MachoLink.Tables (pageCount pageHashes)
open CoreLink.Sha (sha256)
open MachoSeal (digest)
open MachoPageHash (Agrees bytes page_hash)
open IteratorStream (Reads)
open LoopInverse (step got rounds indexed)
namespace MachoPagePairs
-- The overflow mode decides which form of a step applies.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ]

/-- Bald's SHA-256 of two messages is that of each. -/
def Twice : Prop := ∀ (a b : Slice Std.U8) r, bald_sha256.sha256_pair (Array.make 2#usize [a,b]) = ok r →
  ∃ x y, r.val = [x,y] ∧ digest x = sha256 (bytes a) ∧ digest y = sha256 (bytes b)

theorem updated {α} {s t : Slice α} {i : Std.Usize} {x : α} (run : Slice.update s i x = ok t) : i.val < s.val.length ∧ t.val = s.val.set i.val x := by
  unfold Slice.update at run
  change (match s.val[i.val]? with | none => fail .arrayOutOfBounds | some _ => ok _) = _ at run
  cases h : s.val[i.val]? with
  | none => rw [h] at run; simp at run
  | some y => rw [h] at run; exact ⟨(List.getElem?_eq_some_iff.mp h).1,by rw [← got run]; exact Slice.from_val _ _⟩

theorem picked {α} {n : Std.Usize} {v : Array α n} {i : Std.Usize} {x : α} (run : Array.index_usize v i = ok x) : v.val[i.val]? = some x := by
  unfold Array.index_usize at run
  change (match v.val[i.val]? with | none => fail .arrayOutOfBounds | some x => ok x) = _ at run
  cases h : v.val[i.val]? with
  | none => rw [h] at run; simp at run
  | some y => rw [h] at run; rw [got run]

theorem sum {x y z : Std.Usize} (run : x + y = ok z ∨ lift (Std.Usize.wrapping_add x y) = ok z) (room : x.val + y.val ≤ Std.Usize.max) : z.val = x.val + y.val := by
  obtain ⟨w,checked,wrapped,value⟩ := Straight.plusSize x y room
  rcases run with run | run
  · rw [checked] at run; rw [← got run]; exact value
  · rw [wrapped] at run; rw [← got run]; exact value

abbrev Hash := Array Std.U8 32#usize

def Right (h : Hash) (page : Slice Std.U8) : Prop := digest h = sha256 (bytes page)

/-- Page `j` has its hash. -/
def Done (hashes : List Hash) (pages : List (Slice Std.U8)) (j : Nat) : Prop := ∃ h p, hashes[j]? = some h ∧ pages[j]? = some p ∧ Right h p

theorem Done.set {hashes : List Hash} {pages : List (Slice Std.U8)} {j i : Nat} {h : Hash} (d : Done hashes pages j) (other : i ≠ j) : Done (hashes.set i h) pages j := by
  obtain ⟨x,p,x_,p_,r⟩ := d
  exact ⟨x,p,by rw [List.getElem?_set_ne other]; exact x_,p_,r⟩

theorem Done.here {hashes : List Hash} {pages : List (Slice Std.U8)} {i : Nat} {h : Hash} {p : Slice Std.U8} (less : i < hashes.length) (p_ : pages[i]? = some p) (r : Right h p) :
    Done (hashes.set i h) pages i := ⟨h,p,by rw [List.getElem?_set_self less],p_,r⟩

/-- `code_page_hashes` gives each page its hash, as far as there are pages and room. -/
theorem pairs_are (agrees : Agrees) (twice : Twice) {T I : Type} {inst : core.iter.traits.collect.IntoIterator T (Slice Std.U8) I} {hashes out : Slice Hash} {t : T} {i : I}
    {pages : List (Slice Std.U8)} (into : inst.into_iter t = ok i) (reads : Reads inst.iteratorInst.next i pages) (run : code_page_hashes inst hashes t = ok out) :
    out.val.length = hashes.val.length ∧ ∀ j < hashes.val.length, j < pages.length → Done out.val pages j := by
  unfold code_page_hashes at run
  rw [into] at run
  simp only [Std.bind_ok] at run
  obtain ⟨⟨h1,waiting⟩,walk,run⟩ := step run
  have after : h1.val.length = hashes.val.length ∧ (∀ o p, waiting = some (o,p) → o.val < hashes.val.length ∧ pages[o.val]? = some p) ∧
      ∀ j < hashes.val.length, j < pages.length → (∃ o p, waiting = some (o,p) ∧ o.val = j) ∨ Done h1.val pages j := by
    unfold code_page_hashes_loop at walk
    refine rounds (left := fun x => pages.length - x.2.2.2.val)
      (keeps := fun x : I × Slice Hash × Option (Std.Usize × Slice Std.U8) × Std.Usize => Reads inst.iteratorInst.next x.1 (pages.drop x.2.2.2.val) ∧ x.2.1.val.length = hashes.val.length ∧
        (∀ o p, x.2.2.1 = some (o,p) → o.val < x.2.2.2.val ∧ o.val < hashes.val.length ∧ pages[o.val]? = some p) ∧
        ∀ j < x.2.2.2.val, (∃ o p, x.2.2.1 = some (o,p) ∧ o.val = j) ∨ Done x.2.1.val pages j)
      (post := fun r => r.1.val.length = hashes.val.length ∧ (∀ o p, r.2 = some (o,p) → o.val < hashes.val.length ∧ pages[o.val]? = some p) ∧
        ∀ j < hashes.val.length, j < pages.length → (∃ o p, r.2 = some (o,p) ∧ o.val = j) ∨ Done r.1.val pages j) ?_ ?_ _ _ ?_ walk
    · rintro ⟨it,hs,waiting',index⟩ ⟨it',hs',w',index'⟩ ⟨reads,long,waits,done⟩ body
      dsimp only at reads long waits done body ⊢
      unfold code_page_hashes_loop.body at body
      cases e : pages.drop index.val with
      | nil =>
        rw [e] at reads
        cases reads with
        | nil stop => rw [stop] at body; simp at body
      | cons page rest =>
        rw [e] at reads
        have less : index.val < pages.length := by
          by_contra no
          rw [List.drop_eq_nil_of_le (by omega)] at e; cases e
        have at_ : pages[index.val]? = some page := by
          have := congrArg (·[0]?) e
          simpa using this
        have rest_ : pages.drop (index.val+1) = rest := by rw [← List.drop_drop,e]; rfl
        cases reads with
        | @cons _ later _ _ next more =>
        rw [next] at body
        simp only [Std.bind_ok] at body
        split at body
        · simp at body
        rename_i room
        have room : index.val < hashes.val.length := by
          have : ¬ (Slice.len hs).val ≤ index.val := room
          have size : (Slice.len hs).val = hs.val.length := by simp
          omega
        obtain ⟨b,_,body⟩ := step body
        obtain ⟨⟨hs2,w2,i2⟩,middle,body⟩ := step body
        obtain ⟨n,sum,body⟩ := step body
        obtain ⟨rfl,rfl,rfl,rfl⟩ : i2 = it' ∧ hs2 = hs' ∧ w2 = w' ∧ n = index' := by simpa using body
        have next_ : n.val = index.val+1 := by
          exact MachoPagePairs.sum (y := 1#usize) (by first | exact .inl sum | exact .inr sum) (by have := hashes.property; show _ + 1 ≤ _; scalar_tac)
        rw [next_,rest_]
        -- One of three things happened to this page.
        suffices h : later = i2 ∧ hs2.val.length = hashes.val.length ∧ (∀ o p, w2 = some (o,p) → o.val < index.val+1 ∧ o.val < hashes.val.length ∧ pages[o.val]? = some p) ∧
            ∀ j < index.val+1, (∃ o p, w2 = some (o,p) ∧ o.val = j) ∨ Done hs2.val pages j from
          ⟨⟨h.1 ▸ more,h.2⟩,by have := next_; omega⟩
        have now {q : Nat} (q_ : q < index.val+1) : q < index.val ∨ q = index.val := by omega
        cases b with
        | true =>
          simp only [ite_true] at middle
          obtain ⟨a,hashed,middle⟩ := step middle
          obtain ⟨s,put,middle⟩ := step middle
          obtain ⟨rfl,rfl,last⟩ : s = hs2 ∧ waiting' = w2 ∧ later = i2 := by simpa using middle
          obtain ⟨_,is⟩ := updated put
          obtain ⟨r,again,right⟩ := page_hash agrees page
          rw [hashed] at again
          obtain rfl := got again
          refine ⟨last,by rw [is,List.length_set,long],fun o p w => ⟨by have := (waits o p w).1; omega,(waits o p w).2⟩,fun j less' => ?_⟩
          rcases now less' with j_ | rfl
          · refine (done j j_).imp_right fun d => ?_
            rw [is]; exact d.set (by omega)
          · right; rw [is]; exact .here (by omega) at_ right
        | false =>
          simp only [Bool.false_eq_true,ite_false] at middle
          obtain ⟨⟨s,o1⟩,middle1,middle⟩ := step middle
          obtain ⟨rfl,rfl,last⟩ : s = hs2 ∧ o1 = w2 ∧ later = i2 := by simpa using middle
          cases waiting' with
          | none =>
            obtain ⟨rfl,rfl⟩ : hs = s ∧ some (index,page) = o1 := by simpa using middle1
            refine ⟨last,long,fun o p w => ?_,fun j less' => ?_⟩
            · obtain ⟨rfl,rfl⟩ : index = o ∧ page = p := by simpa using w
              exact ⟨by omega,room,at_⟩
            · rcases now less' with j_ | rfl
              · exact .inr ((done j j_).resolve_left (by rintro ⟨_,_,no,_⟩; cases no))
              · exact .inl ⟨_,_,rfl,rfl⟩
          | some w =>
            obtain ⟨other,first⟩ := w
            obtain ⟨early,_,first_⟩ := waits other first rfl
            dsimp only at middle1
            obtain ⟨pair,hashed,middle1⟩ := step middle1
            obtain ⟨x,y,both,x_,y_⟩ := twice _ _ _ hashed
            obtain ⟨a,a_,middle1⟩ := step middle1
            obtain ⟨u,put,middle1⟩ := step middle1
            obtain ⟨a1,a1_,middle1⟩ := step middle1
            obtain ⟨v,put2,middle1⟩ := step middle1
            obtain ⟨rfl,rfl⟩ : v = s ∧ none = o1 := by simpa using middle1
            obtain rfl : x = a := by have := picked a_; rw [both] at this; simpa using this
            obtain rfl : y = a1 := by have := picked a1_; rw [both] at this; simpa using this
            obtain ⟨_,is⟩ := updated put
            obtain ⟨_,is2⟩ := updated put2
            refine ⟨last,by rw [is2,is,List.length_set,List.length_set,long],by simp,fun j less' => .inr ?_⟩
            rw [is2]
            rcases now less' with j_ | rfl
            · refine Done.set ?_ (by omega)
              rw [is]
              by_cases mine : j = other.val
              · subst mine; exact .here (by omega) first_ x_
              · refine ((done j j_).resolve_left ?_).set (fun e => mine e.symm)
                rintro ⟨o,p,e,rfl⟩
                obtain ⟨rfl,rfl⟩ : other = o ∧ first = p := by simpa using e
                exact mine rfl
            · exact .here (by rw [is,List.length_set]; omega) at_ y_
    · rintro ⟨it,hs,waiting',index⟩ ⟨hs',w'⟩ ⟨reads,long,waits,done⟩ body
      dsimp only at reads long waits done body ⊢
      have ends : hs = hs' ∧ waiting' = w' ∧ (pages.length ≤ index.val ∨ hashes.val.length ≤ index.val) := by
        unfold code_page_hashes_loop.body at body
        cases e : pages.drop index.val with
        | nil =>
          rw [e] at reads
          cases reads with
          | nil stop =>
            rw [stop] at body
            obtain ⟨a,b⟩ : hs = hs' ∧ waiting' = w' := by simpa using body
            exact ⟨a,b,.inl (List.drop_eq_nil_iff.mp e)⟩
        | cons page rest =>
          rw [e] at reads
          cases reads with
          | cons next more =>
          rw [next] at body
          simp only [Std.bind_ok] at body
          split at body
          · rename_i full
            obtain ⟨a,b⟩ : hs = hs' ∧ waiting' = w' := by simpa using body
            refine ⟨a,b,.inr ?_⟩
            have : (Slice.len hs).val ≤ index.val := full
            have size : (Slice.len hs).val = hs.val.length := by simp
            omega
          · obtain ⟨_,_,body⟩ := step body
            obtain ⟨⟨_,_,_⟩,_,body⟩ := step body
            obtain ⟨_,_,body⟩ := step body
            simp at body
      obtain ⟨rfl,rfl,ends⟩ := ends
      exact ⟨long,fun o p w => (waits o p w).2,fun j a b => done j (by omega)⟩
    · refine ⟨by simpa using reads,rfl,?_,fun j less => absurd less (Nat.not_lt_zero _)⟩
      intro o p w
      simp at w
  obtain ⟨long,waits,done⟩ := after
  cases waiting with
  | none =>
    obtain rfl := got run
    exact ⟨long,fun j a b => (done j a b).resolve_left (by rintro ⟨_,_,no,_⟩; cases no)⟩
  | some w =>
    obtain ⟨other,page⟩ := w
    obtain ⟨room,page_⟩ := waits other page rfl
    obtain ⟨a,hashed,run⟩ := step run
    obtain ⟨r,again,right⟩ := agrees page
    rw [hashed] at again
    obtain rfl := got again
    obtain ⟨_,is⟩ := updated run
    refine ⟨by rw [is,List.length_set,long],fun j x y => ?_⟩
    rw [is]
    by_cases mine : j = other.val
    · subst mine; exact .here (by omega) page_ right
    · refine ((done j x y).resolve_left ?_).set (fun e => mine e.symm)
      rintro ⟨o,p,e,rfl⟩
      obtain ⟨rfl,rfl⟩ : other = o ∧ page = p := by simpa using e
      exact mine rfl

/-! ## The pieces of pieces -/

/-- A list in pieces of `n` items. The last can be shorter. -/
def cut {α} (n : Nat) (l : List α) : List (List α) := (List.range ((l.length+n-1)/n)).map fun i => (l.drop (i*n)).take n

theorem cut_nil {α} {n : Nat} (pos : 0 < n) : cut n ([] : List α) = [] := by
  unfold cut
  rw [List.length_nil,Nat.zero_add,Nat.div_eq_of_lt (by omega)]; rfl

theorem cut_cons {α} {n : Nat} (pos : 0 < n) {l : List α} (some_ : l ≠ []) : cut n l = l.take n :: cut n (l.drop n) := by
  have long : 0 < l.length := List.length_pos_iff.mpr some_
  have count : (l.length+n-1)/n = ((l.drop n).length+n-1)/n+1 := by
    rw [List.length_drop,← Nat.add_div_right _ pos]
    by_cases h : n ≤ l.length
    · congr 1; omega
    · have a : (l.length+n-1)/n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have b : (l.length-n+n-1+n)/n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [a,b]
  unfold cut
  rw [count,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp,List.drop_drop]
    congr 2
    rw [Nat.succ_mul]; omega

theorem cut_split {α} {n : Nat} (pos : 0 < n) : ∀ (k : Nat) (l : List α), cut n (l.take (k*n)) ++ cut n (l.drop (k*n)) = cut n l
  | 0, l => by simp [cut_nil pos]
  | k+1, l => by
    by_cases h : l = []
    · subst h; simp [cut_nil pos]
    · have some_ : l.take ((k+1)*n) ≠ [] := by
        have := List.length_pos_iff.mpr h
        rw [← List.length_pos_iff,List.length_take]
        have : 0 < (k+1)*n := Nat.mul_pos (by omega) pos
        omega
      have first : (l.take ((k+1)*n)).take n = l.take n := by
        rw [List.take_take]; congr 1; rw [Nat.succ_mul]; omega
      have rest : (l.take ((k+1)*n)).drop n = (l.drop n).take (k*n) := by
        rw [List.drop_take]; congr 1; rw [Nat.succ_mul]; omega
      have back : l.drop ((k+1)*n) = (l.drop n).drop (k*n) := by
        rw [List.drop_drop]; congr 1; rw [Nat.succ_mul]; omega
      rw [cut_cons pos some_,first,rest,back,List.cons_append,cut_split pos k (l.drop n),← cut_cons pos h]

/-- Pieces of `k` times the size, each cut again, are the small pieces. -/
theorem cut_twice {α} {n k : Nat} (pos : 0 < n) (more : 0 < k) (l : List α) : (cut (k*n) l).flatMap (cut n) = cut n l := by
  induction m : l.length using Nat.strongRecOn generalizing l with
  | _ m ih =>
    have big : 0 < k*n := Nat.mul_pos more pos
    by_cases h : l = []
    · subst h; simp [cut_nil pos,cut_nil big]
    · have long := List.length_pos_iff.mpr h
      rw [cut_cons big h,List.flatMap_cons,ih _ (by rw [List.length_drop]; omega) (l.drop (k*n)) rfl,cut_split pos]

theorem cut_pieces {α} (n : Nat) (s : Slice α) : (bald_par.pieces n s).map (·.val) = cut n s.val := by
  unfold bald_par.pieces cut
  rw [List.map_map]
  exact List.map_congr_left fun i _ => Slice.from_val _ _

/-- `chunks` gives the pieces one after another. -/
theorem chunks_reads {α} : ∀ (it : core.slice.iter.Chunks α), ∃ pages, Reads core.slice.iter.IteratorChunks.next it pages ∧ pages.map (·.val) = cut it.width.val it.rest.val := by
  intro it
  induction m : it.rest.val.length using Nat.strongRecOn generalizing it with
  | _ m ih =>
    by_cases h : it.rest.val = []
    · refine ⟨[],.nil (j := it) ?_,by rw [h,cut_nil it.positive]; rfl⟩
      simp [core.slice.iter.IteratorChunks.next,h]
    · have long := List.length_pos_iff.mpr h
      have pos := it.positive
      let hd : Slice α := .from (it.rest.val.take it.width.val) (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) it.rest.property)
      let tl : Slice α := .from (it.rest.val.drop it.width.val) (by rw [List.length_drop]; exact le_trans (Nat.sub_le _ _) it.rest.property)
      have tl_ : tl.val = it.rest.val.drop it.width.val := Slice.from_val _ _
      obtain ⟨pages,reads,are⟩ := ih tl.val.length (by rw [tl_,List.length_drop]; omega) {it with rest := tl} rfl
      refine ⟨hd :: pages,.cons (j := {it with rest := tl}) ?_ reads,?_⟩
      · simp [core.slice.iter.IteratorChunks.next,h,hd,tl]
      · rw [List.map_cons,are,cut_cons pos h,← tl_]
        congr 1
        exact Slice.from_val _ _

/-! ## All pages, in parallel -/

/-- The hash of a page, from its bytes. -/
def pageHash (l : List Std.U8) : ByteArray := sha256 ⟨(MachoBytes.raw l).toArray⟩

theorem each_calls {α β} {f : α → Result β} : ∀ {xs : List α} {ys : List β}, bald_par.each f xs = ok ys → List.Forall₂ (fun x y => f x = ok y) xs ys
  | [], ys, h => by
    obtain rfl : [] = ys := by simpa [bald_par.each] using h
    exact .nil
  | x :: xs, ys, h => by
    simp only [bald_par.each] at h
    obtain ⟨y,one,h⟩ := step h
    obtain ⟨r,rest,h⟩ := step h
    obtain rfl : y :: r = ys := by simpa using h
    exact .cons one (each_calls rest)

/-- One thread's pages. -/
theorem run_are (agrees : Agrees) (twice : Twice) {page : Std.Usize} (size : page.val = 4096) {hashes out : Slice Hash} {pages : Slice Std.U8}
    (room : hashes.val.length = (cut 4096 pages.val).length)
    (run : paired_page_hashes.closure.Insts.CoreOpsFunctionFnTuplePairMut2SliceArrayU832Shared3SliceU8Tuple.call page (hashes,pages) = ok out) :
    out.val.map digest = (cut 4096 pages.val).map pageHash := by
  unfold paired_page_hashes.closure.Insts.CoreOpsFunctionFnTuplePairMut2SliceArrayU832Shared3SliceU8Tuple.call at run
  obtain ⟨it,made,run⟩ := step run
  unfold core.slice.Slice.chunks at made
  rw [dite_eq_left (by omega)] at made
  obtain rfl := got made
  obtain ⟨ps,reads,are⟩ := chunks_reads ⟨pages,page,by omega⟩
  dsimp only at are
  rw [size] at are
  obtain ⟨long,done⟩ := pairs_are agrees twice (inst := core.iter.traits.collect.IntoIterator.Blanket (core.iter.traits.iterator.IteratorChunks Std.U8)) rfl reads run
  have count : ps.length = hashes.val.length := by rw [room,← are,List.length_map]
  rw [← are]
  apply List.ext_getElem
  · simp [long,count]
  · intro j h1 h2
    have j_ : j < hashes.val.length := by simpa [long] using h1
    obtain ⟨h,p,h_,p_,right⟩ := done j j_ (by omega)
    have a := (List.getElem?_eq_some_iff.mp h_).2
    have b := (List.getElem?_eq_some_iff.mp p_).2
    simp only [List.getElem_map,a,b]
    exact right

/-- **The hashes that a link takes are those of the file's pages** (`MachoSealAccepted`), however Rayon divides them. -/
theorem paired_are (agrees : Agrees) (twice : Twice) {par : bald_par.Par} {file : Slice Std.U8} {out : alloc.vec.Vec Hash}
    (run : paired_page_hashes par file = ok out) : (out.val.map digest).toArray = pageHashes (bytes file) file.val.length 4096 := by
  unfold paired_page_hashes at run
  obtain ⟨p,shift,wshift,is⟩ := MachoPageHash.page_size
  obtain ⟨page,page_,run⟩ := step run
  have size : page.val = 4096 := by
    have : p = page := by first | (rw [shift] at page_; exact got page_) | (rw [← wshift]; exact got page_)
    rw [← this]; exact is
  obtain ⟨n,n_,run⟩ := step run
  obtain ⟨n',again,low,high⟩ := Straight.result (core.num.Usize.div_ceil.spec_bounds (Slice.len file) page (by omega))
  rw [n_] at again
  obtain rfl := got again
  have len : (Slice.len file).val = file.val.length := by simp
  rw [len,size] at low high
  obtain ⟨hashes,made,run⟩ := step run
  have blank : hashes.val.length = n.val := by
    obtain ⟨v,run,are,_⟩ := Straight.result (alloc.vec.from_elem_global_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) (Array.repeat 32#usize 0#u8) n (by
      obtain ⟨v,run,is⟩ := Straight.result (core.array.CloneArray.clone_spec core.clone.CloneU8 (Array.repeat 32#usize 0#u8) (fun _ _ => rfl))
      show core.array.CloneArray.clone _ _ = _
      rw [run,← is]))
    rw [made] at run
    rw [got run,are]; simp
  obtain ⟨⟨s,back⟩,lent,run⟩ := step run
  have run16 : HASH_RUN.val = 16 := by unfold HASH_RUN; rfl
  obtain ⟨cm,cm_,run⟩ := step run
  rw [ParLaws.chunks_mut_ok par s (by omega)] at cm_
  obtain rfl := got cm_
  obtain ⟨wide,wide_,run⟩ := step run
  have wide_ : wide.val = 16*4096 := by
    obtain ⟨w,checked,wrapped,value⟩ := Straight.timesSize HASH_RUN page (by rw [run16,size]; scalar_tac)
    have : w = wide := by first | (rw [checked] at wide_; exact got wide_) | (rw [wrapped] at wide_; exact got wide_)
    rw [← this,value,run16,size]
  obtain ⟨files,files_,run⟩ := step run
  rw [ParLaws.chunks_ok par file (by omega)] at files_
  obtain rfl := got files_
  obtain ⟨zipped,zipped_,run⟩ := step run
  have joined := ParLaws.zip_parallel (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Hash)
    (into := rayon.slice.chunks.Chunks.Insts.RayonIterParallelIteratorSharedDataSlice Std.U8) (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8)
    (⟨par,file,wide⟩ : rayon.slice.chunks.Chunks Std.U8) (ParLaws.gives_chunks_mut par s HASH_RUN)
  obtain rfl := got (zipped_.symm.trans joined)
  obtain ⟨after,went,run⟩ := step run
  obtain ⟨items,drive,all⟩ := ParLaws.gives_zip (left := rayon.slice.chunks.ChunksMut.Insts.RayonIterIndexedParallelIteratorMutSlice Hash)
    (right := rayon.slice.chunks.Chunks.Insts.RayonIterIndexedParallelIteratorSharedSlice Std.U8) (ParLaws.gives_chunks_mut par s HASH_RUN) (ParLaws.gives_chunks par file wide)
  obtain ⟨items',again,went⟩ := step (show (_ >>= _) = ok after from went)
  rw [drive] at again
  obtain rfl := got again
  obtain ⟨blocks,calls,went⟩ := step went
  rw [all] at calls
  obtain ⟨cm',put,went⟩ := step (show (_ >>= _) = ok after from went)
  obtain rfl := got went
  obtain rfl := got run
  -- Each thread left as many hashes as it got.
  obtain ⟨lens,flat⟩ : blocks.map (·.val.length) = (bald_par.pieces HASH_RUN.val s).map (·.val.length) ∧ cm'.slice.val = (blocks.map (·.val)).flatten := by
    change (if h : _ then ok _ else fail .panic) = ok cm' at put
    split at put
    · rename_i h
      obtain rfl := got put
      exact ⟨h.1,Slice.from_val _ _⟩
    · simp at put
  have lent := got lent
  obtain rfl : hashes.slice = s := congrArg Prod.fst lent
  obtain rfl : (fun t => (⟨t⟩ : alloc.vec.Vec Hash)) = back := congrArg Prod.snd lent
  have blank : hashes.slice.val.length = n.val := blank
  have calls := each_calls calls
  have width : blocks.length = (bald_par.pieces HASH_RUN.val hashes.slice).length := by simpa using congrArg List.length lens
  have hs : (bald_par.pieces HASH_RUN.val hashes.slice).length = (n.val+16-1)/16 := by rw [ParLaws.pieces_length,run16,blank]
  have fs : (bald_par.pieces wide.val file).length = (file.val.length+16*4096-1)/(16*4096) := by rw [ParLaws.pieces_length,wide_]
  have same : blocks.length = (bald_par.pieces wide.val file).length := by omega
  have each_ : blocks.map (·.val.map digest) = (bald_par.pieces wide.val file).map fun f => (cut 4096 f.val).map pageHash := by
    apply List.ext_getElem (by simpa using same)
    intro k h1 h2
    have k1 : k < blocks.length := by simpa using h1
    have k2 : k < (bald_par.pieces wide.val file).length := by omega
    have k3 : k < (bald_par.pieces HASH_RUN.val hashes.slice).length := by omega
    have call := (List.forall₂_iff_get.mp calls).2 k (by simp only [List.length_zip]; exact Nat.lt_min.mpr ⟨k3,k2⟩) k1
    simp only [List.get_eq_getElem,List.getElem_zip] at call
    rw [List.getElem_map,List.getElem_map]
    refine run_are agrees twice size ?_ call
    rw [ParLaws.pieces_get,ParLaws.pieces_get]
    unfold cut
    simp only [List.length_map,List.length_range,List.length_take,List.length_drop,run16,wide_,blank]
    omega
  show ((cm'.slice.val.map digest).toArray : _root_.Array ByteArray) = _
  have all_ : cm'.slice.val.map digest = (cut 4096 file.val).map pageHash := by
    rw [flat,List.map_flatten,List.map_map]
    refine (congrArg List.flatten each_).trans ?_
    rw [← cut_twice (n := 4096) (k := 16) (by decide) (by decide) file.val,← wide_,← cut_pieces,List.flatMap_map,List.map_flatMap]
    rfl
  rw [all_]
  apply Array.toList_inj.mp
  unfold pageHashes
  apply List.ext_getElem
  · simp [cut,pageCount]
  · intro i h _
    simp only [List.getElem_map,Array.toList_map,Array.toList_range,List.getElem_range,cut]
    have := MachoPageHash.extracted file (.from ((file.val.drop (i*4096)).take 4096) (by
      have := file.property; simp only [List.length_take,List.length_drop]; omega)) (i*4096) (min file.val.length ((i+1)*4096)) (by
        rw [Slice.from_val]
        simp only [List.slice]
        rw [show min file.val.length ((i+1)*4096) - i*4096 = min 4096 (file.val.drop (i*4096)).length by
          rw [List.length_drop]; omega,← List.take_take,List.take_length])
    rw [← this]
    unfold pageHash MachoPageHash.bytes
    rw [Slice.from_val]

#print axioms pairs_are
#print axioms paired_are
end MachoPagePairs
