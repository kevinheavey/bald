import ResourceNested
import ResourceRead

/-! Bald's merge gives Windows the resources of all inputs, as the claim about a whole link asks (`Link.Stocks`). -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_resource_values
open ResourceStore ResourceSteps ResourceDirs ResourceTypes ResourceFill ResourceKeys ResourceStrings ResourceKept ResourceNested ResourceRead
open PeLink
open PeLink.Meaning (Link Stocked)
namespace ResourceMerge
set_option linter.unusedSimpArgs false

/-! ## Which pieces count -/

/-- A manifest that has a language, which takes the place of a default one. -/
structure Localized (p : merge.Piece) : Prop where
  typ : p.typ = .Id 24#u32
  titled : p.name = .Id 1#u32
  language : p.language ≠ 0#u32

private theorem localized_loop (pieces : Slice merge.Piece) (source : Option Std.Usize) (n : Nat) : ∀ (i m : Std.Usize), m.val = pieces.val.length → pieces.val.length-i.val ≤ n →
    merge.localized_loop ⟨i,m⟩ pieces source = ok true → ∃ (j : Nat) (p : merge.Piece), pieces.val[j]? = some p ∧ Localized p := by
  induction n with
  | zero =>
    intro i m mv left h
    unfold merge.localized_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [merge.localized_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp at h
  | succ n ih =>
    intro i m mv left h
    unfold merge.localized_loop at h
    obtain ⟨c,run,h⟩ := step h
    by_cases more : i.val < m.val
    · obtain ⟨j,jv,next⟩ := next_some i m more
      simp only [merge.localized_loop.body,next,bind_ok,uncurry_apply_pair] at run
      obtain ⟨p,hp,run⟩ := got run
      obtain ⟨counts,_,run⟩ := got run
      obtain ⟨b,man,isman⟩ := manifest_run p
      simp only [man,bind_ok] at run
      have on := fun h => ih j m mv (by omega) h
      cases counts with
      | false => simp at run; subst run; exact on h
      | true =>
        by_cases zero : p.language = 0#u32
        · simp [zero] at run; subst run; exact on h
        · cases b with
          | false => simp [zero] at run; subst run; exact on h
          | true => exact ⟨_,p,indexed hp,(isman.mp rfl).1,(isman.mp rfl).2,zero⟩
    · simp only [merge.localized_loop.body,next_none i m more,bind_ok,uncurry_apply_pair,ok.injEq] at run
      subst run
      simp at h

/-- What the merge passes over from the start. -/
def Passed (pieces : List merge.Piece) (i : Nat) : Prop := ∃ p, pieces[i]? = some p ∧ Default p ∧ ∃ (j : Nat) (q : merge.Piece), pieces[j]? = some q ∧ Localized q

private theorem chosen_loop (pieces : Slice merge.Piece) (drops : Bool) (why : drops = true → ∃ (j : Nat) (q : merge.Piece), pieces.val[j]? = some q ∧ Localized q) (n : Nat) :
    ∀ (i m : Std.Usize) (o o' : alloc.vec.Vec Std.Usize), m.val = pieces.val.length → pieces.val.length-i.val ≤ n → i.val ≤ pieces.val.length →
    (∀ x ∈ o.val, x.val < pieces.val.length) → (∀ j < i.val, (∃ x ∈ o.val, x.val = j) ∨ Passed pieces.val j) → merge.chosen_loop ⟨i,m⟩ pieces drops o = ok o' →
    (∀ x ∈ o'.val, x.val < pieces.val.length) ∧ ∀ j < pieces.val.length, (∃ x ∈ o'.val, x.val = j) ∨ Passed pieces.val j := by
  induction n with
  | zero =>
    intro i m o o' mv left upto inside all h
    unfold merge.chosen_loop at h
    obtain ⟨c,run,h⟩ := step h
    simp only [merge.chosen_loop.body,next_none i m (by omega),bind_ok,uncurry_apply_pair,ok.injEq] at run
    subst run
    simp only at h
    subst h
    exact ⟨inside,fun j lt => all j (by omega)⟩
  | succ n ih =>
    intro i m o o' mv left upto inside all h
    unfold merge.chosen_loop at h
    obtain ⟨c,run,h⟩ := step h
    by_cases more : i.val < m.val
    · obtain ⟨j,jv,next⟩ := next_some i m more
      simp only [merge.chosen_loop.body,next,bind_ok,uncurry_apply_pair] at run
      have take : (do let order1 ← alloc.vec.Vec.push o i; ok (cont (({start := j, «end» := m} : core.ops.range.Range Std.Usize),order1))) = ok c →
          (∀ x ∈ o'.val, x.val < pieces.val.length) ∧ ∀ j < pieces.val.length, (∃ x ∈ o'.val, x.val = j) ∨ Passed pieces.val j := fun run => by
        obtain ⟨o1,push,run⟩ := got run
        simp only [ok.injEq] at run
        subst run
        refine ih j m o1 o' mv (by omega) (by omega) (fun x mem => ?_) (fun k lt => ?_) h
        · rw [pushed push] at mem
          rcases List.mem_append.mp mem with mem | mem
          · exact inside x mem
          · rw [List.mem_singleton.mp mem]; omega
        · rw [pushed push]
          by_cases old : k < i.val
          · exact (all k old).imp (fun ⟨x,mem,e⟩ => ⟨x,List.mem_append_left _ mem,e⟩) id
          · exact .inl ⟨i,by simp,by omega⟩
      cases drops with
      | false => exact take (by simpa using run)
      | true =>
        simp only [ite_true] at run
        obtain ⟨p,hp,run⟩ := got run
        obtain ⟨b,sup,run⟩ := got run
        cases b with
        | false => exact take (by simpa using run)
        | true =>
          simp at run
          subst run
          refine ih j m o o' mv (by omega) (by omega) inside (fun k lt => ?_) h
          by_cases old : k < i.val
          · exact all k old
          · obtain rfl : k = i.val := by omega
            refine .inr ⟨p,indexed hp,?_,why rfl⟩
            unfold merge.superseded at sup
            obtain ⟨c,man,isman⟩ := manifest_run p
            split at sup
            next zero =>
              simp only [man,bind_ok] at sup
              cases c with
              | false => simp at sup
              | true => exact ⟨(isman.mp rfl).1,(isman.mp rfl).2,zero⟩
            next => simp at sup
    · simp only [merge.chosen_loop.body,next_none i m more,bind_ok,uncurry_apply_pair,ok.injEq] at run
      subst run
      simp only at h
      subst h
      exact ⟨inside,fun j lt => all j (by omega)⟩

theorem chosen_run {pieces : Slice merge.Piece} {rules : merge.Rules} {o : alloc.vec.Vec Std.Usize} (h : merge.chosen pieces rules = ok o) :
    (∀ x ∈ o.val, x.val < pieces.val.length) ∧ ∀ j < pieces.val.length, (∃ x ∈ o.val, x.val = j) ∨ Passed pieces.val j := by
  unfold merge.chosen at h
  obtain ⟨drops,hd,h⟩ := got h
  refine chosen_loop pieces drops (fun e => ?_) _ 0#usize pieces.len _ o (by simp) (Nat.le_refl _) (Nat.zero_le _) (by simp [alloc.vec.Vec.with_capacity]) (fun j lt => absurd lt (by simp)) h
  subst e
  split at hd
  · unfold merge.localized at hd
    exact localized_loop pieces none _ 0#usize pieces.len (by simp) (Nat.le_refl _) hd
  · simp at hd

/-! ## Without the default manifest -/

private theorem popped {w w' : alloc.vec.Vec merge.Kept} {o : Option merge.Kept} (run : alloc.vec.Vec.pop w = ok (o,w')) :
    match o with | none => w.val = [] | some k => w.val = w'.val ++ [k] := by
  obtain ⟨⟨o1,v⟩,run',last,init⟩ := Straight.result (alloc.vec.Vec.pop_spec w)
  rw [run'] at run
  simp only [ok.injEq,Prod.mk.injEq] at run last init
  obtain ⟨rfl,rfl⟩ := run
  rcases List.eq_nil_or_concat w.val with nil | ⟨xs,x,is⟩
  · rw [nil] at last; simp at last; subst last; exact nil
  · have is : w.val = xs ++ [x] := by simpa using is
    rw [is] at last init ⊢
    simp at last init
    subst last
    simp [init]

/-- `out` is what is left of `kept`. -/
structure Left (pieces : List merge.Piece) (kept out : List merge.Kept) : Prop where
  sublist : out.Sublist kept
  all : ∀ k ∈ kept, k ∈ out ∨ (∃ p, pieces[k.first.val]? = some p ∧ Default p) ∧ ∃ l ∈ out, ∃ q, pieces[l.first.val]? = some q ∧ q.typ = .Id 24#u32 ∧ q.name = .Id 1#u32

private theorem default_loop (pieces : Slice merge.Piece) (n : Nat) : ∀ (kept out out' : alloc.vec.Vec merge.Kept) (tail : List merge.Kept), kept.val.length = n →
    Left pieces.val tail out.val.reverse → merge.without_default_loop kept pieces out = ok out' → Left pieces.val (kept.val ++ tail) out'.val.reverse := by
  induction n with
  | zero =>
    intro kept out out' tail len is h
    unfold merge.without_default_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.without_default_loop.body at run
    simp only [] at run
    obtain ⟨⟨o,kept1⟩,pop,run⟩ := got run
    have pop := popped pop
    cases o with
    | none =>
      simp at run
      subst run
      simp only at h
      subst h
      rw [List.length_eq_zero_iff.mp len]
      exact is
    | some k => simp only at pop; rw [pop] at len; simp at len
  | succ n ih =>
    intro kept out out' tail len is h
    unfold merge.without_default_loop at h
    obtain ⟨c,run,h⟩ := step h
    unfold merge.without_default_loop.body at run
    simp only [] at run
    obtain ⟨⟨o,kept1⟩,pop,run⟩ := got run
    have pop := popped pop
    cases o with
    | none => simp only at pop; rw [pop] at len; simp at len
    | some k =>
      simp only at pop run
      obtain ⟨p,hp,run⟩ := got run
      have len : kept1.val.length = n := by rw [pop] at len; simpa using len
      have again : kept.val ++ tail = kept1.val ++ (k :: tail) := by rw [pop]; simp
      rw [again]
      have keep : (do let out1 ← alloc.vec.Vec.push out k; ok (cont (kept1,out1))) = ok c →
          Left pieces.val (kept1.val ++ (k :: tail)) out'.val.reverse := fun run => by
        obtain ⟨o1,push,run⟩ := got run
        simp only [ok.injEq] at run
        subst run
        refine ih kept1 o1 out' (k :: tail) len ?_ h
        rw [pushed push]
        simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append]
        refine ⟨is.sublist.cons_cons k,fun x mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact .inl (by simp)
        · exact (is.all x mem).imp (List.mem_cons_of_mem _) fun ⟨d,l,hl,rest⟩ => ⟨d,l,List.mem_cons_of_mem _ hl,rest⟩
      obtain ⟨b,man,isman⟩ := manifest_run p
      simp only [man,bind_ok] at run
      split at run
      next zero =>
        cases b with
        | false => exact keep (by simpa using run)
        | true =>
          simp only [ite_true] at run
          obtain ⟨b1,ends,run⟩ := got run
          cases b1 with
          | false => exact keep (by simpa using run)
          | true =>
            simp at run
            subst run
            refine ih kept1 out out' (k :: tail) len ⟨is.sublist.cons k,fun x mem => ?_⟩ h
            rcases List.mem_cons.mp mem with rfl | mem
            · refine .inr ⟨⟨p,indexed hp,(isman.mp rfl).1,(isman.mp rfl).2,zero⟩,?_⟩
              unfold merge.ends_with_manifest at ends
              rcases List.eq_nil_or_concat out.val with nil | ⟨xs,l,eq⟩
              · simp [core.slice.Slice.is_empty,Slice.length,alloc.vec.Vec.deref,nil] at ends
              · have eq : out.val = xs ++ [l] := by simpa using eq
                obtain ⟨e,_,ends⟩ := got ends
                split at ends
                next => simp at ends
                next =>
                  obtain ⟨z,sub,ends⟩ := got ends
                  obtain ⟨l',hl,ends⟩ := got ends
                  obtain ⟨q,hq,ends⟩ := got ends
                  obtain ⟨b,man,isman⟩ := manifest_run q
                  rw [man] at ends
                  simp only [ok.injEq] at ends
                  subst ends
                  have mem := List.mem_of_getElem? (indexed hl)
                  exact ⟨l',by simpa [alloc.vec.Vec.deref] using mem,q,indexed hq,isman.mp rfl⟩
            · exact is.all x mem
      next => exact keep (by simpa using run)

theorem default_run {pieces : Slice merge.Piece} {kept out : alloc.vec.Vec merge.Kept} (h : merge.without_default pieces kept = ok out) : Left pieces.val kept.val out.val := by
  unfold merge.without_default at h
  obtain ⟨o1,run,h⟩ := got h
  have := default_loop pieces _ kept _ o1 [] rfl ⟨by simp [alloc.vec.Vec.with_capacity],by simp⟩ run
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,core.slice.Slice.reverse,uncurry_apply_pair,ok.injEq] at h
  subst h
  simpa [alloc.vec.Vec.val] using this

/-! ## The merge -/

/-- A piece as the claim sees it. -/
def pieceOf (p : merge.Piece) : Stocked := ⟨⟨idOf p.typ,idOf p.name,.id p.language.val⟩,p.codepage.val,bytes p.data.val⟩

theorem id_inj {a b : names.Name} (h : idOf a = idOf b) : a = b := by
  cases a <;> cases b <;> simp [idOf] at h
  · rename_i x y
    have : x.val = y.val := List.map_injective_iff.mpr (fun _ _ e => by scalar_tac) h
    rw [names.Name.String.injEq]
    exact alloc.vec.Vec.ext _ _ this
  · rename_i x y
    rw [names.Name.Id.injEq]
    scalar_tac

theorem same_key {p q : merge.Piece} : (pieceOf p).key = (pieceOf q).key ↔ key p = key q := by
  constructor
  · intro h
    simp only [pieceOf,Meaning.ResourceKey.mk.injEq,ResourceId.id.injEq] at h
    rw [key,key,id_inj h.1,id_inj h.2.1,h.2.2]
  · intro h
    obtain ⟨a,b,c⟩ := key_inj h
    simp only [pieceOf,a,b,c]

/-- What the merge kept, without the bytes of the tree. -/
structure Merges (pieces : List merge.Piece) (rules : merge.Rules) (order : List Std.Usize) (kept out : List merge.Kept) : Prop where
  inside : ∀ x ∈ order, x.val < pieces.length
  all : ∀ j < pieces.length, (∃ x ∈ order, x.val = j) ∨ Passed pieces j
  state : State pieces rules order kept
  left : Left pieces kept out

theorem Merges.ordered {pieces : List merge.Piece} {rules : merge.Rules} {order : List Std.Usize} {kept out : List merge.Kept} (h : Merges pieces rules order kept out) :
    Ordered pieces out where
  inside := fun k mem => ⟨_,List.getElem?_eq_getElem (h.inside _ (h.state.stands k (h.left.sublist.subset mem)).first)⟩
  rising := h.state.order.sublist h.left.sublist

private theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {xs : List α}, (∀ x ∈ xs, ∃ y, f x = some y) → ∃ ys, xs.mapM f = some ys ∧ ∀ y, y ∈ ys ↔ ∃ x ∈ xs, f x = some y
  | [],_ => ⟨[],rfl,by simp⟩
  | x :: xs,h => by
    obtain ⟨y,hy⟩ := h x (by simp)
    obtain ⟨ys,hys,is⟩ := mapM_some (f := f) (xs := xs) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨y :: ys,by rw [List.mapM_cons,hy,hys]; rfl,fun z => ?_⟩
    rw [List.exists_mem_cons_iff,hy,List.mem_cons,is,Option.some.injEq]
    exact or_congr_left eq_comm

private theorem state_unique {pieces : List merge.Piece} {rules : merge.Rules} {os : List Std.Usize} {kept : List merge.Kept} (h : State pieces rules os kept) {k l : merge.Kept}
    (hk : k ∈ kept) (hl : l ∈ kept) (same : keyAt pieces k.first = keyAt pieces l.first) : k = l := by
  obtain ⟨i,li,rfl⟩ := List.getElem_of_mem hk
  obtain ⟨j,lj,rfl⟩ := List.getElem_of_mem hl
  have rises := List.pairwise_iff_getElem.mp h.order
  rcases Nat.lt_trichotomy i j with lt | rfl | lt
  · exact absurd same (ne_of_lt (rises i j li lj lt))
  · rfl
  · exact absurd same (ne_of_gt (rises j i lj li lt))

/-- **Nothing is lost and nothing is new.** `found` are the kept resources, with a code page only under GNU ld's name. -/
theorem merged_stocks {pieces : List merge.Piece} {rules : merge.Rules} {order : List Std.Usize} {kept out : List merge.Kept} (h : Merges pieces rules order kept out)
    {l : Link} (bfd : l.options.bfd = rules.gnu) {found : List Stocked} (is : List.Forall₂ (fun k f => ∃ p, pieces[k.first.val]? = some p ∧ f.key = (pieceOf p).key ∧
      f.codePage = (if rules.gnu then p.codepage.val else 0) ∧ f.data = bytes (match k.joined with | some b => b.val | none => p.data.val)) out found) :
    l.Stocks (pieces.map pieceOf) found := by
  have mem : ∀ {p : merge.Piece} {j : Nat}, pieces[j]? = some p → pieceOf p ∈ pieces.map pieceOf := fun e => List.mem_map_of_mem (List.mem_of_getElem? e)
  have replaced : ∀ {p q : merge.Piece} {j : Nat}, Default p → pieces[j]? = some q → q.typ = .Id 24#u32 → q.name = .Id 1#u32 → key q ≠ key p →
      (pieceOf p).key.replaced (pieces.map pieceOf) = true := by
    intro p q j d e t n ne
    have ne' : (pieceOf q).key ≠ (pieceOf p).key := fun h => ne (same_key.mp h)
    simp only [Meaning.ResourceKey.replaced,Bool.and_eq_true,beq_iff_eq,List.any_eq_true,bne_iff_ne]
    refine ⟨⟨by simp [pieceOf,d.typ,idOf],by simp [pieceOf,d.language]⟩,pieceOf q,mem e,⟨?_,?_⟩,ne'⟩
    · simp [pieceOf,d.typ,t]
    · simp [pieceOf,d.titled,n]
  refine ⟨fun r hr => ?_,fun f hf => ?_⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
    have lt := (List.getElem?_eq_some_iff.mp hj).1
    rcases h.all j lt with ⟨x,hx,rfl⟩ | ⟨p',hp',d,i,q,hq,loc⟩
    · obtain ⟨k,hk,same⟩ := h.state.covers x hx
      rw [key_at hj] at same
      by_cases hk' : k ∈ out
      · obtain ⟨i,li,e⟩ := List.getElem_of_mem hk'
        have li' : i < found.length := by rw [← is.length_eq]; exact li
        obtain ⟨p',hp',key_,_⟩ := is.get li li'
        simp only [List.get_eq_getElem,e] at hp' key_
        rw [key_at hp'] at same
        exact .inl ⟨_,List.getElem_mem li',by rw [key_]; exact same_key.mpr same⟩
      · obtain ⟨⟨p',hp',d⟩,m,hm,q,hq,t,n⟩ := (h.left.all k hk).resolve_left hk'
        rw [key_at hp'] at same
        have d : Default p := by obtain ⟨a,b,c⟩ := key_inj same; exact ⟨a ▸ d.typ,b ▸ d.titled,c ▸ d.language⟩
        refine .inr (replaced d hq t n fun eq => ?_)
        have := state_unique h.state (h.left.sublist.subset hm) hk (by rw [key_at hq,key_at hp',eq,same])
        exact hk' (this ▸ hm)
    · rw [hj] at hp'
      cases hp'
      refine .inr (replaced d hq loc.typ loc.titled fun eq => ?_)
      exact loc.language ((key_inj eq).2.2.trans d.language)
  · obtain ⟨i,li',e⟩ := List.getElem_of_mem hf
    have li : i < out.length := by rw [is.length_eq]; exact li'
    obtain ⟨p,hp,key_,page,data⟩ := is.get li li'
    simp only [List.get_eq_getElem,e] at hp key_ page data
    have stands := h.state.stands _ (h.left.sublist.subset (List.getElem_mem li))
    have pages : l.options.bfd = true → (pieceOf p).codePage = f.codePage := fun b => by rw [page,← bfd,b]; rfl
    cases hj : out[i].joined with
    | none =>
      rw [hj] at data
      refine .inl ⟨⟨pieceOf p,mem hp,key_.symm,data.symm,pages⟩,fun six r hr same => ?_⟩
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨j,hj'⟩ := List.mem_iff_getElem?.mp hq
      have lt := (List.getElem?_eq_some_iff.mp hj').1
      have eq := same_key.mp (same.trans key_)
      have not_default : ¬ Default q := fun d => by
        rw [← same] at six
        simp [pieceOf,d.typ,idOf] at six
      rcases h.all j lt with ⟨x,hx,rfl⟩ | ⟨q',hq',d,_⟩
      · rcases stands.alone hj x hx (by rw [key_at hj',key_at hp,eq]) with e | ⟨q',hq',d⟩
        · rw [e,hp] at hj'; cases hj'; exact data.symm
        · rw [hj'] at hq'; cases hq'; exact absurd d not_default
      · rw [hj'] at hq'; cases hq'; exact absurd d not_default
    | some b =>
      rw [hj] at data
      obtain ⟨gnu,⟨p',hp',six⟩,ss,sb,parts,reached⟩ := stands.joined b hj
      rw [hp] at hp'
      cases hp'
      rw [key_at hp] at parts reached
      have six' : f.key.type = .id 6 := by rw [key_]; simp [pieceOf,six,idOf]
      -- Every piece with the key is one that the merge has seen.
      have seen : ∀ d ∈ ((pieces.map pieceOf).filter (·.key = f.key)).map (·.data), ∃ o ∈ order, ∃ q, keyAt pieces o = key p ∧ pieces[o.val]? = some q ∧ d = bytes q.data.val := by
        intro d hd
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hd
        obtain ⟨hr,same⟩ := List.mem_filter.mp hr
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
        have same : (pieceOf q).key = f.key := by simpa using same
        obtain ⟨j,hj'⟩ := List.mem_iff_getElem?.mp hq
        rcases h.all j (List.getElem?_eq_some_iff.mp hj').1 with ⟨x,hx,rfl⟩ | ⟨q',hq',d,_⟩
        · exact ⟨x,hx,q,by rw [key_at hj']; exact same_key.mp (same.trans key_),hj',rfl⟩
        · rw [hj'] at hq'
          cases hq'
          rw [← same] at six'
          simp [pieceOf,d.typ,idOf] at six'
      have back : ∀ o ∈ order, ∀ q, keyAt pieces o = key p → pieces[o.val]? = some q → bytes q.data.val ∈ ((pieces.map pieceOf).filter (·.key = f.key)).map (·.data) := by
        intro o _ q eq hq
        rw [key_at hq] at eq
        exact List.mem_map.mpr ⟨pieceOf q,List.mem_filter.mpr ⟨mem hq,by simpa [key_] using same_key.mpr eq⟩,rfl⟩
      obtain ⟨pss,all,members⟩ := mapM_some (f := Link.strings 16) (xs := ((pieces.map pieceOf).filter (·.key = f.key)).map (·.data)) fun d hd => by
        obtain ⟨o,ho,q,eq,hq,rfl⟩ := seen d hd
        obtain ⟨q',ps,hq',sq,_⟩ := parts o ho eq
        rw [hq] at hq'; cases hq'
        exact ⟨ps,sq⟩
      refine .inr ⟨bfd.trans gnu,six',⟨pieceOf p,mem hp,key_.symm,pages (bfd.trans gnu)⟩,ss,by rw [data]; exact sb,pss,all,fun i _ => ⟨fun ps hps => ?_,?_⟩⟩
      · obtain ⟨d,hd,sd⟩ := (members ps).mp hps
        obtain ⟨o,ho,q,eq,hq,rfl⟩ := seen d hd
        obtain ⟨q',ps',hq',sq,of⟩ := parts o ho eq
        rw [hq] at hq'; cases hq'
        rw [sq] at sd; cases sd
        exact of i
      · refine (reached i).imp id fun ⟨o,ho,q,ps,eq,hq,sq,e⟩ => ⟨ps,(members ps).mpr ⟨_,back o ho q eq hq,sq⟩,e⟩

/-- Numbers of types, names and languages have 16 bits in the format. -/
def Small (pieces : List merge.Piece) : Prop := ∀ p ∈ pieces, (∀ id, p.typ = .Id id → id.val < 65536) ∧ (∀ id, p.name = .Id id → id.val < 65536) ∧ p.language.val < 65536

/-- Strings come before numbers in a sorted directory. -/
private theorem text_first {α : Type} (f : α → names.Name) : ∀ {xs : List α}, xs.Pairwise (fun a b => rank (f a) < rank (f b)) → ∀ (i : Nat) x, xs[i]? = some x →
    (i < strings xs f ↔ isText (f x) = true)
  | [],_,i,x,h => by simp at h
  | y :: ys,pw,i,x,h => by
    have pw := List.pairwise_cons.mp pw
    have count : strings (y :: ys) f = strings ys f + if isText (f y) then 1 else 0 := by simp [strings,List.countP_cons]
    cases hy : isText (f y) with
    | true =>
      rw [count,hy]
      cases i with
      | zero => simp at h; subst h; simp [hy]
      | succ i =>
        have := text_first f pw.2 i x (by simpa using h)
        rw [← this]; simp
    | false =>
      -- After a number there are only numbers.
      have rest : ∀ z ∈ ys, isText (f z) = false := by
        intro z hz
        have lt := pw.1 z hz
        cases hn : f y with
        | String c => rw [hn] at hy; simp [isText] at hy
        | Id a =>
          cases hm : f z with
          | Id b => rfl
          | String c =>
            rw [hn,hm] at lt
            rcases List.cons_lt_cons_iff.mp lt with h | ⟨h,_⟩ <;> simp at h
      have none_ : strings ys f = 0 := by
        rw [strings,List.countP_eq_zero]
        exact fun z hz => by simp [rest z hz]
      rw [count,hy,none_]
      have : isText (f x) = false := by
        rcases List.mem_cons.mp (List.mem_of_getElem? h) with rfl | mem
        · exact hy
        · exact rest x mem
      simp [this]

theorem tree_fits {pieces : List merge.Piece} {out : List merge.Kept} {ts : List tree.Typed} (small : Small pieces) (filled : ResourceNested.Filled ts)
    (all : List.Forall₂ (Row pieces) out (rows ts)) (sorted : Sorted ts) : Fit ts := by
  have from_ : ∀ t ∈ ts, ∀ n ∈ t.names.val, ∀ l ∈ n.leaves.val, ∃ p ∈ pieces, t.name = p.typ ∧ n.name = p.name ∧ l.language = p.language := by
    intro t ht n hn l hl
    have mem : (t.name,n.name,l) ∈ rows ts :=
      List.mem_flatMap.mpr ⟨t,ht,List.mem_map.mpr ⟨(n.name,l),List.mem_flatMap.mpr ⟨n,hn,List.mem_map.mpr ⟨l,hl,rfl⟩⟩,rfl⟩⟩
    obtain ⟨i,li,e⟩ := List.getElem_of_mem mem
    obtain ⟨⟨p,hp,lang,_⟩,q,hq,typ,name_⟩ := all.get (by rw [all.length_eq]; exact li) li
    rw [hp] at hq
    cases hq
    simp only [List.get_eq_getElem,e] at lang typ name_
    exact ⟨p,List.mem_of_getElem? hp,typ,name_,lang⟩
  have some_ : ∀ t ∈ ts, ∀ n ∈ t.names.val, ∃ p ∈ pieces, t.name = p.typ ∧ n.name = p.name := by
    intro t ht n hn
    obtain ⟨l,hl⟩ := List.exists_mem_of_ne_nil _ ((filled t ht).2 n hn)
    obtain ⟨p,hp,a,b,_⟩ := from_ t ht n hn l hl
    exact ⟨p,hp,a,b⟩
  refine ⟨fun i t h => ⟨text_first _ sorted.types i t h,fun id is => ?_⟩,fun t ht j n h => ⟨text_first _ (sorted.names t ht).names j n h,fun id is => ?_⟩,fun t ht n hn l hl => ?_⟩
  · have ht := List.mem_of_getElem? h
    obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil _ (filled t ht).1
    obtain ⟨p,hp,a,_⟩ := some_ t ht n hn
    exact (small p hp).1 id (a ▸ is)
  · obtain ⟨p,hp,_,b⟩ := some_ t ht n (List.mem_of_getElem? h)
    exact (small p hp).2.1 id (b ▸ is)
  · obtain ⟨p,hp,_,_,c⟩ := from_ t ht n hn l hl
    rw [c]; exact (small p hp).2.2

/-- The steps of the merge, if nothing clashes. -/
theorem merge_run {pieces : Slice merge.Piece} {rules : merge.Rules} {m : merge.Merged} (h : merge.merge pieces rules = ok m) (none_ : m.clashes.val = []) :
    ∃ order kept, ∃ out : alloc.vec.Vec merge.Kept, ∃ ts : alloc.vec.Vec tree.Typed, Merges pieces.val rules order kept out.val ∧
      List.Forall₂ (Row pieces.val) out.val (rows ts.val) ∧ Sorted ts.val ∧ ResourceNested.Filled ts.val ∧
      tree.write ts.deref rules.gnu = ok m.tree := by
  unfold merge.merge at h
  obtain ⟨o0,h0,h⟩ := got h
  obtain ⟨inside,all⟩ := chosen_run h0
  simp only [lift,bind_ok,alloc.vec.Vec.deref_mut,uncurry_apply_pair] at h
  obtain ⟨s,sort,perm,sorted⟩ := order_sorts (pieces := pieces) (s := o0.slice) (by simpa [alloc.vec.Vec.val] using inside)
  rw [sort] at h
  simp only [bind_ok] at h
  obtain ⟨⟨kept,clashes⟩,h1,h⟩ := got h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨out,man⟩,h2,h⟩ := got h
  simp only [uncurry_apply_pair] at h
  obtain ⟨ts,h3,h⟩ := got h
  obtain ⟨o,h4,h⟩ := got h
  simp only [ok.injEq] at h
  subst h
  have state := first_run (order := alloc.vec.Vec.deref ⟨s⟩) (clashes := clashes) (by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using sorted) h1 none_
  have left : Left pieces.val kept.val out.val := by
    split at h2
    · obtain ⟨k2,h5,h2⟩ := got h2
      obtain ⟨_,_,h2⟩ := got h2
      simp only [ok.injEq,Prod.mk.injEq] at h2
      rw [← h2.1]; exact default_run h5
    · simp only [ok.injEq,Prod.mk.injEq] at h2
      rw [← h2.1]; exact ⟨List.Sublist.refl _,fun k hk => .inl hk⟩
  have merges : Merges pieces.val rules s.val kept.val out.val :=
    ⟨fun x hx => inside x (by simpa [alloc.vec.Vec.val] using perm.subset hx),
     fun j lt => (all j lt).imp (fun ⟨x,hx,e⟩ => ⟨x,perm.symm.subset (by simpa [alloc.vec.Vec.val] using hx),e⟩) id,
     by simpa [alloc.vec.Vec.deref,alloc.vec.Vec.val] using state,left⟩
  obtain ⟨rows_,sorted_,filled⟩ := types_run (kept := out.deref) (by simpa [alloc.vec.Vec.deref] using merges.ordered) h3
  exact ⟨s.val,kept.val,out,ts,merges,by simpa [alloc.vec.Vec.deref] using rows_,sorted_,filled,h4⟩

/-- **The merge keeps the resources of the inputs.** If Bald reports no clash, then Windows finds in the tree what the claim about a whole link asks for:
each resource of `pieces` with its data, and nothing else. `Placed` says that the image has the tree, with the address of each piece of data. -/
theorem merge_reads {pieces : Slice merge.Piece} {rules : merge.Rules} {m : merge.Merged} (h : merge.merge pieces rules = ok m) (none_ : m.clashes.val = [])
    {out : alloc.vec.Vec Std.U8} {relocations : alloc.vec.Vec Std.Usize} (tree_ : m.tree = some (out,relocations)) (small : Small pieces.val)
    {mem : Memory} {a : Nat} (placed : Placed mem a out.val (relocations.val.map (·.val))) {l : Link} (bfd : l.options.bfd = rules.gnu) :
    ∃ t found, mem.resourcesAt a out.val.length = .ok t ∧ mem.stock t = .ok found ∧ l.Stocks (pieces.val.map pieceOf) found := by
  obtain ⟨order,kept,ks,ts,merges,all,sorted,filled,write⟩ := merge_run h none_
  rw [tree_] at write
  obtain ⟨s,is,complete⟩ := write_reads write
  have view : (alloc.vec.Vec.deref ts).val = ts.val := by simp [alloc.vec.Vec.deref]
  rw [view] at complete
  rw [← is] at placed ⊢
  obtain ⟨t,read,stock⟩ := tree_read complete placed (tree_fits small filled all sorted)
  refine ⟨t,_,read,stock,merged_stocks merges bfd ?_⟩
  have flat : (ts.val.flatMap fun y => y.names.val.flatMap fun n => n.leaves.val.map fun l => stocked rules.gnu y n l) =
      (rows ts.val).map fun r => (⟨⟨idOf r.1,idOf r.2.1,.id r.2.2.language.val⟩,if rules.gnu then r.2.2.codepage.val else 0,bytes r.2.2.data.val⟩ : Stocked) := by
    simp only [ResourceNested.rows,under,List.map_flatMap,List.map_map]
    rfl
  rw [flat,List.forall₂_map_right_iff]
  refine all.imp fun k r ⟨⟨p,hp,lang,page,data⟩,q,hq,typ,name_⟩ => ?_
  rw [hp] at hq
  cases hq
  exact ⟨p,hp,by simp [pieceOf,typ,name_,lang],by rw [page],congrArg bytes data⟩

#print axioms merge_reads
end ResourceMerge
