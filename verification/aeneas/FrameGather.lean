import FrameCollect
import LoopRounds

/-! The records that the collector of a small link keeps: every FDE of its input, and each CIE once. -/
open Aeneas Aeneas.Std Result
open bald_eh_frame_collect bald_eh_frame_collect.bald_layout_script_types bald_eh_frame_collect.bald_input_types
namespace FrameGather
open FrameCollect

/-- An input record. `key` is what its CIE says: the bytes and the relocations. -/
structure Item (K : Type) where
  file : InputSectionId
  record : Rec
  key : K

def isFde (r : Rec) : Bool := r.kind matches .Fde

variable {σ : Type} [Foreign σ] [ForeignCalls σ] {K : Type}

/-- The records of an input section with their CIEs. The section has had the CIEs `met` before `rs`, and `ks` are the later ones.
An FDE names its CIE by number, and needs an earlier one. -/
def items (s : InputSectionId) : List K → List Rec → List K → Option (List (Item K))
  | _, [], _ => some []
  | met, r :: rs, ks =>
    if isFde r then
      match met[r.payload.val]? with
      | some k => (items s met rs ks).map (⟨s,r,k⟩ :: ·)
      | none => none
    else
      match ks with
      | k :: ks => (items s (met ++ [k]) rs ks).map (⟨s,r,k⟩ :: ·)
      | [] => none

variable [DecidableEq K]

/-- Where the output has the CIE that says `k`. -/
def owner (out : List (Item K × Nat)) (k : K) : Option Nat := out.findIdx? fun x => !isFde x.1.record && decide (x.1.key = k)

/-- One more record for the output: a CIE only if it is new, and an FDE with the place of its CIE. -/
def place (out : List (Item K × Nat)) (x : Item K) : List (Item K × Nat) :=
  if isFde x.record then out ++ [(x,(owner out x.key).getD 0)] else if (owner out x.key).isSome then out else out ++ [(x,out.length)]

/-- `f` is this output record. -/
def Draws (f : Frag) (e : Item K × Nat) : Prop :=
  f.section = e.1.file ∧ f.in_off = e.1.record.in_off ∧ f.len = e.1.record.len ∧
    if isFde e.1.record then ∃ id : Std.U32, f.kind = .Fde id e.1.record.pc_enc ∧ id.val = e.2 else ∃ a, f.kind = .Cie a ∧ (e.1.record.kind = .Cie → a = 0#u32)

/-- What the collector's tables say after the output `out`. -/
structure Rep (eq : core.cmp.Eq K) (m : std.collections.hash.map.HashMap K EhFrameFragmentId) (p : Placed) (out : List (Item K × Nat))
    (met : List K) : Prop where
  kept : Kept p
  frags : List.Forall₂ Draws p.frags.val out
  map : ∀ k, ∃ o, std.collections.hash.map.search (core.borrow.Borrow.Blanket K) eq k m.entries = ok o ∧ o.map (·.val) = owner out k
  locals : List.Forall₂ (fun id k => owner out k = some id.val) p.local_cies.val met
  count : p.fde_count.val = (out.filter fun x => isFde x.1.record).length

theorem owner_append (out : List (Item K × Nat)) (e : Item K × Nat) (k : K) : owner (out ++ [e]) k =
    match owner out k with
    | some i => some i
    | none => if !isFde e.1.record && decide (e.1.key = k) then some out.length else none := by
  unfold owner
  rw [List.findIdx?_append]
  cases out.findIdx? (fun x => !isFde x.1.record && decide (x.1.key = k)) <;> simp

/-- The place that `owner` returns has a CIE that says `k`. -/
theorem owner_there {out : List (Item K × Nat)} {k : K} {i : Nat} (h : owner out k = some i) :
    ∃ e, out[i]? = some e ∧ isFde e.1.record = false ∧ e.1.key = k := by
  obtain ⟨lt,is,_⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at is
  exact ⟨_,List.getElem?_eq_getElem lt,is⟩

private theorem owner_stays {out : List (Item K × Nat)} {k : K} {i : Nat} (e : Item K × Nat) (h : owner out k = some i) :
    owner (out ++ [e]) k = some i := by rw [owner_append,h]

omit [DecidableEq K] in
private theorem forall_push {α β : Type} {R S : α → β → Prop} {a : α} {b : β} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    (∀ x y, R x y → S x y) → S a b → List.Forall₂ S (xs ++ [a]) (ys ++ [b])
  | _, _, .nil, _, h => .cons h .nil
  | _, _, .cons r rest, up, h => .cons (up _ _ r) (forall_push rest up h)

omit [DecidableEq K] in
private theorem forall_get {α β : Type} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ (i : Nat) (y : β), ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y
  | _, _, .cons r _, 0, _, h => by simp at h; subst h; exact ⟨_,rfl,r⟩
  | _, _, .cons _ rest, i+1, y, h => by simpa using forall_get rest i y (by simpa using h)

private theorem owner_is_cie {fs : List Frag} {out : List (Item K × Nat)} (frags : List.Forall₂ Draws fs out) {k : K} {i : Nat}
    (h : owner out k = some i) : IsCie fs i := by
  obtain ⟨e,at_,cie,_⟩ := owner_there h
  obtain ⟨f,there,_,_,_,kind⟩ := forall_get frags i e at_
  rw [cie] at kind
  obtain ⟨a,kind,_⟩ : ∃ a, f.kind = .Cie a ∧ _ := by simpa using kind
  exact ⟨f,there,a,kind⟩

theorem is_cie_exact (r : Rec) : Rec.is_cie r = ok (!isFde r) := by
  obtain ⟨a,b,c,d,k⟩ := r
  cases k <;> simp [Rec.is_cie,isFde,core.cmp.PartialEq.ne.trait_default,core.cmp.PartialEq.ne.default,
    RecKind.Insts.CoreCmpPartialEqRecKind.eq,Discriminant.read_discriminant,RecKind.read_discriminant]

theorem next_some {T : Type} (it : alloc.vec.into_iter.IntoIter T) (x : T) (xs : List T) (h : it.val = x :: xs) :
    ∃ w : alloc.vec.into_iter.IntoIter T, alloc.vec.into_iter.IteratorIntoIter.next it = ok (some x,w) ∧ w.val = xs := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rename_i e; rw [h] at e; cases e
  · rename_i a b e
    rw [h] at e; cases e
    exact ⟨_,rfl,by simp⟩

theorem next_none {T : Type} (it : alloc.vec.into_iter.IntoIter T) (h : it.val = []) :
    alloc.vec.into_iter.IteratorIntoIter.next it = ok (none,it) := by
  unfold alloc.vec.into_iter.IteratorIntoIter.next
  split
  · rfl
  · rename_i a b e; rw [h] at e; cases e

/-- There is room for `n` more records with `bytes` bytes. -/
structure Enough (p : Placed) (n bytes : Nat) : Prop where
  frags : p.frags.val.length+n < 4294967296
  locals : p.local_cies.val.length+n < 4294967296
  size : p.size.val+bytes < 18446744073709551616

def bytes (rs : List Rec) : Nat := (rs.map (·.len.val)).sum

theorem tight_total : ∀ {fs : List Frag} {at_ stop : Nat}, Tight at_ fs stop → stop = at_+(fs.map (·.len.val)).sum
  | [], _, _, h => by cases h; rfl
  | _ :: _, _, _, h => by rw [tight_total h.2]; simp; omega

private theorem size_of {p q : Placed} {f : Frag} (a : Kept p) (b : Kept q) (h : q.frags.val = p.frags.val ++ [f]) :
    q.size.val = p.size.val+f.len.val := by
  have x := tight_total a.tight
  have y := tight_total b.tight
  rw [h] at y
  simp at x y; omega

/-- **The records of one section.** -/
theorem records (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) (s : InputSectionId) :
    ∀ (rs : List Rec) (ks met : List K) (iter : alloc.vec.into_iter.IntoIter Rec) (keys : alloc.vec.into_iter.IntoIter K)
      (m : std.collections.hash.map.HashMap K EhFrameFragmentId) (p : Placed) (out : List (Item K × Nat)) (its : List (Item K)),
      iter.val = rs → keys.val = ks → Rep eq m p out met → items s met rs ks = some its → Enough p rs.length (bytes rs) →
      ∃ m' p' met', collect_serial_loop0_loop0 eq hash iter m p s keys = ok (m',p',none) ∧ Rep eq m' p' (its.foldl place out) met' ∧
        p'.frags.val.length ≤ p.frags.val.length+rs.length ∧ p'.size.val ≤ p.size.val+bytes rs := by
  intro rs
  induction rs with
  | nil =>
    intro ks met iter keys m p out its here _ rep is _
    cases is
    refine ⟨m,p,met,LoopRounds.last ?_,rep,Nat.le_refl _,Nat.le_refl _⟩
    simp only [collect_serial_loop0_loop0.body,next_none iter here,bind_ok,uncurry]
  | cons r rs ih =>
    intro ks met iter keys m p out its here there rep is enough
    obtain ⟨iter',step,here'⟩ := next_some iter r rs here
    have few := enough.frags
    have few' := enough.locals
    have small := enough.size
    simp only [List.length_cons,bytes,List.map_cons,List.sum_cons] at few few' small
    have counted : p.fde_count.val ≤ p.frags.val.length := by
      rw [rep.count,rep.frags.length_eq]; exact List.length_filter_le _ _
    have room : Room p r := ⟨by omega,by omega,by omega,by omega⟩
    unfold items at is
    by_cases f : isFde r = true
    · rw [ite_eq_left f] at is
      split at is
      · rename_i k named
        obtain ⟨its',is',rfl⟩ := Option.map_eq_some_iff.mp is
        obtain ⟨id,at_,own⟩ := forall_get rep.locals _ _ named
        have more := fde_kept p s r rep.kept room
        rw [at_] at more
        obtain ⟨q,run,frags,locals,count,kept⟩ := more
        have size : q.size.val = p.size.val+r.len.val := size_of rep.kept kept frags
        have rep' : Rep eq m q (place out ⟨s,r,k⟩) met := by
          have put : place out ⟨s,r,k⟩ = out ++ [(⟨s,r,k⟩,id.val)] := by simp [place,f,own]
          rw [put]
          refine ⟨kept,?_,?_,?_,?_⟩
          · rw [frags]
            exact forall_push rep.frags (fun _ _ h => h) ⟨rfl,rfl,rfl,by simp only [f,ite_true]; exact ⟨id,rfl,rfl⟩⟩
          · intro k'
            obtain ⟨o,find,is⟩ := rep.map k'
            refine ⟨o,find,is.trans ?_⟩
            rw [owner_append]; cases owner out k' <;> simp [f]
          · rw [locals]; exact rep.locals.imp fun _ _ h => owner_stays _ h
          · rw [count,rep.count,List.filter_append]; simp [f]
        obtain ⟨m',p',met',rest,rep'',fewer,smaller⟩ := ih ks met iter' keys m q _ its' here' there rep' is'
          ⟨by rw [frags]; simp; omega,by rw [locals]; omega,by rw [size]; unfold bytes; omega⟩
        refine ⟨m',p',met',(LoopRounds.more ?_).trans rest,rep'',?_,?_⟩
        · simp only [collect_serial_loop0_loop0.body,step,bind_ok,uncurry,is_cie_exact,f,Bool.not_true,Bool.false_eq_true,ite_false,run,ite_true]
        · rw [frags] at fewer; simp at fewer ⊢; omega
        · rw [size] at smaller; unfold bytes at smaller ⊢; simp only [List.map_cons,List.sum_cons]; omega
      · cases is
    · rw [ite_eq_right f] at is
      have f : isFde r = false := by simpa using f
      cases ks with
      | nil => cases is
      | cons k ks =>
        obtain ⟨its',is',rfl⟩ := Option.map_eq_some_iff.mp is
        obtain ⟨keys',key,there'⟩ := next_some keys k ks there
        obtain ⟨o,find,which⟩ := rep.map k
        cases o with
        | some id =>
          have own : owner out k = some id.val := which.symm
          obtain ⟨v,push,more⟩ := Straight.result (alloc.vec.Vec.push_spec p.local_cies id (by scalar_tac))
          have rep' : Rep eq m {p with local_cies := v} (place out ⟨s,r,k⟩) (met ++ [k]) := by
            have put : place out ⟨s,r,k⟩ = out := by simp [place,f,own]
            rw [put]
            refine ⟨reuse_kept p rep.kept v ?_,rep.frags,rep.map,?_,rep.count⟩
            · intro x hx
              rw [more] at hx
              rcases List.mem_append.mp hx with hx | hx
              · exact rep.kept.locals x hx
              · cases List.mem_singleton.mp hx; exact owner_is_cie rep.frags own
            · rw [more]; exact forall_push rep.locals (fun _ _ h => h) own
          obtain ⟨m',p',met',rest,rep'',fewer,smaller⟩ := ih ks _ iter' keys' m _ _ its' here' there' rep' is'
            ⟨by simp only; omega,by simp only [more]; simp; omega,by simp only; unfold bytes; omega⟩
          refine ⟨m',p',met',(LoopRounds.more ?_).trans rest,rep'',?_,?_⟩
          · simp only [collect_serial_loop0_loop0.body,step,bind_ok,uncurry,is_cie_exact,f,Bool.not_false,ite_true,key,
              core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,std.collections.hash.map.HashMap.get,find,push]
          · simp at fewer ⊢; omega
          · unfold bytes at smaller ⊢; simp only [List.map_cons,List.sum_cons] at smaller ⊢; omega
        | none =>
          have own : owner out k = none := which.symm
          obtain ⟨id,q,kind,run,is_,frags,locals,count,kept,plain⟩ := cie_kept p s r rep.kept room
          have size : q.size.val = p.size.val+r.len.val := size_of rep.kept kept frags
          have long := rep.frags.length_eq
          have rep' : Rep eq ⟨(k,id) :: m.entries⟩ q (place out ⟨s,r,k⟩) (met ++ [k]) := by
            have put : place out ⟨s,r,k⟩ = out ++ [(⟨s,r,k⟩,out.length)] := by simp [place,f,own]
            rw [put]
            refine ⟨kept,?_,?_,?_,?_⟩
            · rw [frags]
              exact forall_push rep.frags (fun _ _ h => h) ⟨rfl,rfl,rfl,by simp only [f,Bool.false_eq_true,ite_false]; exact ⟨kind,rfl,plain⟩⟩
            · intro k'
              obtain ⟨o,find',is⟩ := rep.map k'
              by_cases e : k' = k
              · subst e
                refine ⟨some id,?_,?_⟩
                · simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,same]
                · rw [owner_append,own]; simp [f,is_,long]
              · refine ⟨o,?_,is.trans ?_⟩
                · simp [std.collections.hash.map.search,core.borrow.Borrow.Blanket.borrow,same,e,find']
                · rw [owner_append]; cases owner out k' <;> simp [Ne.symm e]
            · rw [locals]
              exact forall_push rep.locals (fun _ _ h => owner_stays _ h) (by rw [owner_append,own]; simp [f,is_,long])
            · rw [count,rep.count,List.filter_append]; simp [f]
          obtain ⟨m',p',met',rest,rep'',fewer,smaller⟩ := ih ks _ iter' keys' ⟨(k,id) :: m.entries⟩ q _ its' here' there' rep' is'
            ⟨by rw [frags]; simp; omega,by rw [locals]; simp; omega,by rw [size]; unfold bytes; omega⟩
          refine ⟨m',p',met',(LoopRounds.more ?_).trans rest,rep'',?_,?_⟩
          · simp only [collect_serial_loop0_loop0.body,step,bind_ok,uncurry,is_cie_exact,f,Bool.not_false,ite_true,key,
              core.option.Option.ok_or_else,core.result.Result.Insts.CoreOpsTry.branch,std.collections.hash.map.HashMap.get,find,run,
              std.collections.hash.map.HashMap.insert]
          · rw [frags] at fewer; simp at fewer ⊢; omega
          · rw [size] at smaller; unfold bytes at smaller ⊢; simp only [List.map_cons,List.sum_cons]; omega

/-- The records of the whole link. -/
def link : List (InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K) → Option (List (Item K))
  | [] => some []
  | (s,rs,ks) :: rest => do
    let a ← items s [] rs.val ks.val
    let b ← link rest
    some (a ++ b)

def count (ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)) : Nat := (ps.map (·.1.val.length)).sum
def total (ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)) : Nat := (ps.map fun p => bytes p.1.val).sum

/-- What `collect_serial` returns for the output `out`. -/
structure Collected (eh : EhFrames) (out : List (Item K × Nat)) : Prop where
  frags : List.Forall₂ Draws eh.frags.val out
  tight : Tight 0 eh.frags.val (out.map (·.1.record.len.val)).sum
  /-- The end of the section is a record of length 0. -/
  size : eh.size.val = (out.map (·.1.record.len.val)).sum + if out = [] then 0 else 4
  fdes : eh.fde_count.val = (out.filter fun x => isFde x.1.record).length

omit [DecidableEq K] in
private theorem lens {fs : List Frag} {out : List (Item K × Nat)} (h : List.Forall₂ Draws fs out) :
    fs.map (·.len.val) = out.map (·.1.record.len.val) := by
  induction h with
  | nil => rfl
  | cons d _ ih => simp [ih,d.2.2.1]

theorem finished {eq : core.cmp.Eq K} (hash : core.hash.Hash K) {m : std.collections.hash.map.HashMap K EhFrameFragmentId} {p : Placed}
    {out : List (Item K × Nat)} {met : List K} (rep : Rep eq m p out met) (small : p.size.val+4 < 2^64)
    (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter InputSectionId) (alloc.vec.into_iter.IntoIter (alloc.vec.Vec Rec × alloc.vec.Vec K)))
    (stop : iter.fst.slice.val.drop iter.fst.i = []) :
    ∃ eh, collect_serial_loop0 eq hash iter m p = ok (.Ok eh) ∧ Collected eh out := by
  have nothing : core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      (core.iter.traits.iterator.IteratorSliceIter InputSectionId)
      (core.iter.traits.iterator.IteratorVecIntoIter (alloc.vec.Vec Rec × alloc.vec.Vec K)) iter = ok (none,iter) := by
    simp only [core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,LoopRounds.noItem _ _ stop,bind_ok,uncurry]
  obtain ⟨fresh,made⟩ : ∃ d, EhFrames.Insts.CoreDefaultDefault.default = ok d := by
    simp [EhFrames.Insts.CoreDefaultDefault.default,alloc.rcs.arc.Arc.Insts.CoreDefaultDefault.default,
      alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.default.DefaultBool.default,bald_eh_frame_policy.Table.Insts.CoreDefaultDefault.default,
      bald_eh_frame_policy.Input.Insts.CoreDefaultDefault.default]
  have long := lens rep.frags
  have whole : p.size.val = (out.map (·.1.record.len.val)).sum := by
    rw [← long]; simpa using tight_total rep.kept.tight
  have tight := rep.kept.tight
  rw [whole] at tight
  have none_ : p.frags.val = [] ↔ out = [] := by
    have := rep.frags.length_eq
    rw [← List.length_eq_zero_iff,this,List.length_eq_zero_iff]
  by_cases empty : p.frags.val = []
  · refine ⟨{fresh with frags := p.frags, size := p.size, fde_count := p.fde_count},LoopRounds.last ?_,rep.frags,tight,?_,rep.count⟩
    · simp [collect_serial_loop0.body,nothing,uncurry,made,alloc.vec.Vec.is_empty,empty,alloc.rcs.arc.Arc.new]
    · simp only; rw [whole,ite_eq_left (none_.mp empty)]; rfl
  · obtain ⟨n,add,wrap,sum⟩ := Straight.plus64 p.size 4#u64 (by simp [Std.U64.max,Std.U64.numBits]; omega)
    refine ⟨{fresh with frags := p.frags, size := n, fde_count := p.fde_count},LoopRounds.last ?_,rep.frags,tight,?_,rep.count⟩
    · have pure_ {α : Type} (x : α) : lift x = ok x := rfl
      have both := And.intro (And.intro add wrap) @pure_
      simp [collect_serial_loop0.body,nothing,uncurry,made,alloc.vec.Vec.is_empty,empty,alloc.rcs.arc.Arc.new,both]
    · simp only; rw [sum,whole,ite_eq_right fun h => empty (none_.mpr h)]; rfl

theorem sections (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b))) :
    ∀ (ps : List (alloc.vec.Vec Rec × alloc.vec.Vec K)) (ss : List InputSectionId) (all : Slice InputSectionId) (i : Nat)
      (iter : alloc.vec.into_iter.IntoIter (alloc.vec.Vec Rec × alloc.vec.Vec K)) (m : std.collections.hash.map.HashMap K EhFrameFragmentId)
      (p : Placed) (out : List (Item K × Nat)) (met : List K) (its : List (Item K)),
      all.val.drop i = ss → iter.val = ps → ss.length = ps.length → Rep eq m p out met → link (ss.zip ps) = some its →
      p.frags.val.length+count ps < 4294967296 → p.size.val+total ps+4 < 2^64 →
      ∃ eh, collect_serial_loop0 eq hash ⟨⟨all,i⟩,iter⟩ m p = ok (.Ok eh) ∧ Collected eh (its.foldl place out) := by
  intro ps
  induction ps with
  | nil =>
    intro ss all i iter m p out met its at_ _ long rep is _ small
    cases List.length_eq_zero_iff.mp long
    cases is
    exact finished hash rep (by simpa [total] using small) _ at_
  | cons x ps ih =>
    intro ss all i iter m p out met its at_ here long rep is few small
    obtain ⟨rs,ks⟩ := x
    cases ss with
    | nil => cases long
    | cons s ss =>
      obtain ⟨step,rest,_⟩ := LoopRounds.item all i s ss at_
      obtain ⟨iter',step',here'⟩ := next_some iter _ ps here
      simp only [List.zip_cons_cons,link,Option.bind_eq_bind,Option.bind_eq_some_iff] at is
      obtain ⟨a,first,b,later,is⟩ := is
      cases is
      simp only [count,List.map_cons,List.sum_cons,total] at few small
      obtain ⟨v,clear,gone⟩ : ∃ v : alloc.vec.Vec EhFrameFragmentId, alloc.vec.Vec.clear p.local_cies = ok v ∧ v.val = [] :=
        ⟨_,rfl,by simp⟩
      have rep' : Rep eq m {p with local_cies := v} out ([] : List K) :=
        ⟨reuse_kept p rep.kept v (by simp [gone]),rep.frags,rep.map,by rw [gone]; exact .nil,rep.count⟩
      obtain ⟨m',p',met',run,rep'',fewer,smaller⟩ := records eq hash same s rs.val ks.val [] rs ks m _ out a rfl rfl rep' first
        ⟨by simp only; omega,by simp only [gone]; simp; omega,by simp only; omega⟩
      simp only at fewer smaller
      obtain ⟨eh,done_,good⟩ := ih ss all (i+1) iter' m' p' _ met' b rest here' (by simpa using long) rep'' later
        (by unfold count; omega) (by unfold total; omega)
      refine ⟨eh,(LoopRounds.more ?_).trans done_,by rw [List.foldl_append]; exact good⟩
      simp only [collect_serial_loop0.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,step,step',bind_ok,uncurry,
        alloc.vec.IntoIteratorVec.into_iter,clear]
      refine (bind_ok _ _).trans ((bind_ok _ _).trans ?_)
      rw [run]
      simp only [bind_ok,uncurry]

/-- Each output record of an FDE names the first CIE that says the same as its own, which comes before it, and no two CIEs of
the output say the same. -/
def Linked (out : List (Item K × Nat)) : Prop :=
  ∀ (i : Nat) (x : Item K) c, out[i]? = some (x,c) → owner out x.key = some c ∧ if isFde x.record then c < i else c = i

theorem Linked.place {out : List (Item K × Nat)} (l : Linked out) (x : Item K) (known : isFde x.record = true → (owner out x.key).isSome) :
    Linked (place out x) := by
  have push (c : Nat) (own : owner (out ++ [(x,c)]) x.key = some c) (at_ : if isFde x.record then c < out.length else c = out.length) :
      Linked (out ++ [(x,c)]) := by
    intro i y d h
    rcases Nat.lt_trichotomy i out.length with lt | rfl | gt
    · rw [List.getElem?_append_left lt] at h
      exact ⟨owner_stays _ (l i y d h).1,(l i y d h).2⟩
    · simp at h; obtain ⟨rfl,rfl⟩ := h; exact ⟨own,at_⟩
    · rw [List.getElem?_eq_none (by simp; omega)] at h; cases h
  unfold FrameGather.place
  by_cases f : isFde x.record = true
  · obtain ⟨c,own⟩ := Option.isSome_iff_exists.mp (known f)
    rw [ite_eq_left f,own]
    obtain ⟨e,there,_⟩ := owner_there own
    exact push c (owner_stays _ own) (by rw [ite_eq_left f]; exact (List.getElem?_eq_some_iff.mp there).1)
  · rw [ite_eq_right f]
    split
    · exact l
    · rename_i new
      have new : owner out x.key = none := by simpa using new
      exact push _ (by rw [owner_append,new]; simp [f]) (by rw [ite_eq_right f])

theorem owner_place {out : List (Item K × Nat)} {k : K} (x : Item K) (h : (owner out k).isSome) : (owner (place out x) k).isSome := by
  obtain ⟨c,own⟩ := Option.isSome_iff_exists.mp h
  unfold place
  split
  · rw [owner_stays _ own]; rfl
  · split
    · exact h
    · rw [owner_stays _ own]; rfl

theorem owner_placed (out : List (Item K × Nat)) (x : Item K) (cie : isFde x.record = false) : (owner (place out x) x.key).isSome := by
  unfold place
  rw [ite_eq_right (by simp [cie])]
  split
  · assumption
  · rename_i new
    have new : owner out x.key = none := by simpa using new
    rw [owner_append,new]; simp [cie]

/-- The FDEs among the output records. -/
def fdes (out : List (Item K × Nat)) : List (Item K) := (out.map (·.1)).filter fun x => isFde x.record

omit [DecidableEq K] in
private theorem fdes_append (out : List (Item K × Nat)) (e : Item K × Nat) :
    fdes (out ++ [e]) = fdes out ++ if isFde e.1.record then [e.1] else [] := by
  unfold fdes; rw [List.map_append,List.filter_append]; cases h : isFde e.1.record <;> simp [h]

private theorem fdes_place (out : List (Item K × Nat)) (x : Item K) :
    fdes (place out x) = fdes out ++ if isFde x.record then [x] else [] := by
  unfold place
  by_cases f : isFde x.record = true
  · rw [ite_eq_left f,fdes_append]
  · rw [ite_eq_right f,ite_eq_right f]
    split
    · simp
    · rw [fdes_append,ite_eq_right f]

private theorem mem_place {out : List (Item K × Nat)} {x : Item K} {e : Item K × Nat} (h : e ∈ place out x) : e ∈ out ∨ e.1 = x := by
  unfold place at h
  split at h
  · simpa [or_comm] using (List.mem_append.mp h).imp_right fun h => congrArg Prod.fst (List.mem_singleton.mp h)
  · split at h
    · exact .inl h
    · exact (List.mem_append.mp h).imp_right fun h => congrArg Prod.fst (List.mem_singleton.mp h)

/-- What the output keeps of the input records `its`. -/
structure Whole (out : List (Item K × Nat)) (its : List (Item K)) (out' : List (Item K × Nat)) : Prop where
  linked : Linked out'
  fdes : fdes out' = fdes out ++ its.filter fun x => isFde x.record
  /-- Each CIE of the input, or an equal one. -/
  cies : ∀ x ∈ its, (owner out' x.key).isSome
  old : ∀ k, (owner out k).isSome → (owner out' k).isSome
  from_ : ∀ e ∈ out', e ∈ out ∨ e.1 ∈ its

theorem items_whole (s : InputSectionId) : ∀ (rs : List Rec) (ks met : List K) (out : List (Item K × Nat)) its, Linked out →
    (∀ k ∈ met, (owner out k).isSome) → items s met rs ks = some its → Whole out its (its.foldl place out) := by
  intro rs
  induction rs with
  | nil =>
    intro ks met out its l _ is
    cases is
    exact ⟨l,by simp,fun _ h => (List.not_mem_nil h).elim,fun _ h => h,fun _ h => .inl h⟩
  | cons r rs ih =>
    intro ks met out its l known is
    have more {met' ks' its'} {k : K} (e : its = ⟨s,r,k⟩ :: its') (is' : items s met' rs ks' = some its')
        (own : isFde r = true → (owner out k).isSome) (here : ∀ k' ∈ met', (owner (place out ⟨s,r,k⟩) k').isSome)
        (this : (owner (place out ⟨s,r,k⟩) k).isSome) : Whole out its (its.foldl place out) := by
      subst e
      obtain ⟨a,b,c,d,e⟩ := ih ks' met' _ its' (l.place ⟨s,r,k⟩ own) here is'
      refine ⟨a,?_,?_,fun k' h => d k' (owner_place _ h),?_⟩
      · rw [List.foldl_cons,b,fdes_place,List.filter_cons,List.append_assoc]
        cases isFde r <;> simp
      · intro x m
        rcases List.mem_cons.mp m with rfl | m
        · exact d _ this
        · exact c x m
      · intro x m
        rcases e x m with m | m
        · exact (mem_place m).imp_right fun h => by rw [h]; exact List.mem_cons_self
        · exact .inr (List.mem_cons_of_mem _ m)
    unfold items at is
    by_cases f : isFde r = true
    · rw [ite_eq_left f] at is
      split at is
      · rename_i k named
        obtain ⟨its',is',e⟩ := Option.map_eq_some_iff.mp is
        have own := known k (List.mem_of_getElem? named)
        exact more e.symm is' (fun _ => own) (fun k' m => owner_place _ (known k' m)) (owner_place _ own)
      · cases is
    · rw [ite_eq_right f] at is
      cases ks with
      | nil => cases is
      | cons k ks =>
        obtain ⟨its',is',e⟩ := Option.map_eq_some_iff.mp is
        have this := owner_placed out ⟨s,r,k⟩ (by simpa using f)
        exact more e.symm is' (fun h => absurd h f) (fun k' m => (List.mem_append.mp m).elim (fun m => owner_place _ (known k' m))
          fun m => by cases List.mem_singleton.mp m; exact this) this

theorem link_whole : ∀ (ps : List (InputSectionId × alloc.vec.Vec Rec × alloc.vec.Vec K)) (out : List (Item K × Nat)) its, Linked out →
    link ps = some its → Whole out its (its.foldl place out)
  | [], out, its, l, is => by
    cases is
    exact ⟨l,by simp,fun _ h => (List.not_mem_nil h).elim,fun _ h => h,fun _ h => .inl h⟩
  | (s,rs,ks) :: rest, out, its, l, is => by
    simp only [link,Option.bind_eq_bind,Option.bind_eq_some_iff] at is
    obtain ⟨a,first,b,later,is⟩ := is
    cases is
    obtain ⟨l1,f1,c1,o1,m1⟩ := items_whole s rs.val ks.val [] out a l (fun _ h => (List.not_mem_nil h).elim) first
    obtain ⟨l2,f2,c2,o2,m2⟩ := link_whole rest _ b l1 later
    rw [List.foldl_append]
    exact ⟨l2,by rw [f2,f1]; simp,fun x m => (List.mem_append.mp m).elim (fun m => o2 _ (c1 x m)) (c2 x),fun k h => o2 k (o1 k h),
      fun e m => (m2 e m).elim (fun m => (m1 e m).imp_right (List.mem_append_left _)) fun m => .inr (List.mem_append_right _ m)⟩

/-- **What the collector of a small link returns**: all FDEs of the input in order (`fdes`), each CIE once (`cies`), and each FDE
with an equal CIE before it (`linked`). They lie one after another and end with 4 zero bytes. -/
theorem collected (eq : core.cmp.Eq K) (hash : core.hash.Hash K) (same : ∀ a b, eq.partialEqInst.eq a b = ok (decide (a = b)))
    (all : Slice InputSectionId) (parsed : alloc.vec.Vec (alloc.vec.Vec Rec × alloc.vec.Vec K)) (long : all.val.length = parsed.val.length)
    (its : List (Item K)) (is : link (all.val.zip parsed.val) = some its) (few : count parsed.val < 2^32)
    (small : total parsed.val+4 < 2^64) :
    ∃ eh out, collect_serial eq hash all parsed = ok (.Ok eh) ∧ Collected eh out ∧ Whole [] its out := by
  obtain ⟨eh,run,good⟩ := sections eq hash same parsed.val all.val all 0 parsed ⟨[]⟩
    ⟨alloc.vec.Vec.new _,0#u64,0#usize,alloc.vec.Vec.new _⟩ [] [] its rfl rfl long
    ⟨kept_empty,by simp,fun k => ⟨none,by simp [std.collections.hash.map.search],rfl⟩,by simp,rfl⟩ is (by simpa using few) (by simpa using small)
  refine ⟨eh,_,?_,good,link_whole _ [] its (fun _ _ _ h => by simp at h) is⟩
  simp only [collect_serial,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default,core.slice.Slice.iter,bind_ok,
    core.iter.traits.iterator.Iterator.zip.trait_default,core.iter.traits.iterator.Iterator.zip.default]
  exact (congrArg (fun m => m >>= _) (bind_ok _ _)).trans ((bind_ok _ _).trans run)

#print axioms collected
end FrameGather
