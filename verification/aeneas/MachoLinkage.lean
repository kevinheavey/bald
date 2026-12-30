import MachoObjectChecks
import MachoLinkReadObject
import IteratorStream
import MachoNameDriver

/-! Which names of an object the search of archives looks at, as defined and as wanted, are what the claim says of them (`ObjectFile.summary`). -/
open Aeneas Aeneas.Std Result bald_macho_object_checks
open bald_macho_types (Nlist64)
open MachoLink (Claim Symbol Location ObjectFile Candidate)
open MachoLink.Read (Row readSymbol symbolLocation)
namespace MachoLinkage
set_option linter.unusedSimpArgs false

/-- A row of the symbol table, as Bald has it and as the Lean linker reads it. The section of an undefined symbol is zero. The Lean linker does not look at that,
and Bald takes no notice of a symbol with another. -/
structure Same (y : Nlist64) (r : Row) : Prop where
  type : r.type = y.n_type.val
  value : r.value = y.n_value.val
  section_ : r.kind = 0 → y.n_sect.val = 0

/-- What a symbol means to other files. -/
def means (s : Symbol) : linkage.Linkage :=
  if s.external then match s.location with
    | .undefined => .Undefined
    | .alias _ => .Indirect
    | _ => .Defined
  else .Own

theorem masks (v : Std.U8) (m : Std.U8) : ((v &&& m) != 0#u8) = (v.val &&& m.val != 0) := by
  rw [Bool.eq_iff_iff,bne_iff_ne,bne_iff_ne,ne_eq,ne_eq,UScalar.eq_equiv,UScalar.val_and]; rfl

theorem n_stab_val : bald_macho_types.N_STAB.val = 224 := by unfold bald_macho_types.N_STAB; rfl
theorem n_ext_val : bald_macho_types.N_EXT.val = 1 := by unfold bald_macho_types.N_EXT; rfl
theorem n_type_val : bald_macho_types.N_TYPE.val = 14 := by unfold bald_macho_types.N_TYPE; rfl

/-- **What Bald makes of a symbol** is what it means to other files. Rows for debuggers mean nothing. -/
theorem linkage_is {y : Nlist64} {r : Row} (h : Same y r) {sections : Array MachoLink.Section} {s : Symbol} (read : r.stab = false → readSymbol r sections = .ok s) :
    linkage.linkage y = ok (if r.stab then .Own else means s) := by
  have stab : bald_macho_types.Nlist64.is_stab y = ok r.stab := by
    simp only [bald_macho_types.Nlist64.is_stab,lift,bind_ok,bind_tc_ok,masks,n_stab_val]; rw [Row.stab,h.type]
  have ext : bald_macho_types.Nlist64.is_ext y = ok r.external := by
    simp only [bald_macho_types.Nlist64.is_ext,lift,bind_ok,bind_tc_ok,masks,n_ext_val]; rw [Row.external,h.type]
  have kind : bald_macho_types.Nlist64.n_type_field y = ok (y.n_type &&& bald_macho_types.N_TYPE) := by
    simp only [bald_macho_types.Nlist64.n_type_field,lift,bind_ok,bind_tc_ok]
  have same : (y.n_type &&& bald_macho_types.N_TYPE).val = r.kind := by rw [UScalar.val_and,n_type_val,← h.type]; rfl
  unfold linkage.linkage
  simp only [stab,ext,kind,bind_ok,bind_tc_ok]
  cases st : r.stab with
  | true => rfl
  | false =>
  obtain ⟨location,at_,read⟩ := CoreLink.bind_ok.mp (read st)
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
  cases read
  unfold means
  cases r.external with
  | false => rfl
  | true =>
  have is {k : Std.U8} (e : r.kind = k.val) : y.n_type &&& bald_macho_types.N_TYPE = k := by rw [UScalar.eq_equiv,same,e]
  unfold symbolLocation at at_
  split at at_
  · rename_i k
    rw [is (k := 0#u8) k]
    have : y.n_sect = 0#u8 := by rw [UScalar.eq_equiv]; exact h.section_ k
    have value : y.n_value = 0#u64 ↔ r.value = 0 := by rw [UScalar.eq_equiv,h.value]; rfl
    simp only [this,value,ite_true]
    split at at_ <;> rename_i v <;> cases at_
    · simp only [beq_iff_eq] at v
      change (if r.value = 0 then ok linkage.Linkage.Undefined else ok .Defined) = _
      rw [ite_eq_left v]; rfl
    · simp only [beq_iff_eq] at v
      change (if r.value = 0 then ok linkage.Linkage.Undefined else ok .Defined) = _
      rw [ite_eq_right v]; rfl
  · rename_i k; cases at_; rw [is (k := 2#u8) k]; rfl
  · rename_i k; cases at_; rw [is (k := 10#u8) k]; rfl
  · rename_i k
    split at at_
    · obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
      obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
      cases at_; rw [is (k := 14#u8) k]; rfl
    · cases at_
  · cases at_

/-! ## All symbols of an object -/

variable {T : Type}

/-- What one symbol adds to what the search sees as defined and as wanted: its name, and the name that it stands for. -/
def defined : linkage.Linkage × T × T → Option T
  | (.Defined,n,_) | (.Indirect,n,_) => some n
  | _ => none

def wanted : linkage.Linkage × T × T → Option T
  | (.Undefined,n,_) => some n
  | (.Indirect,_,t) => some t
  | _ => none

/-- A row as Bald sees it, and the symbol that it is to the Lean linker, which drops rows for debuggers. -/
def Seen (f : String → T) (x : linkage.Linkage × T × T) : Option Symbol → Prop
  | none => x.1 = .Own
  | some s => x.1 = means s ∧ x.2.1 = f s.name ∧ ∀ t, s.location = .alias t → x.2.2 = f t

theorem defined_one {f : String → T} {x : linkage.Linkage × T × T} {s : Symbol} (h : Seen f x (some s)) : defined x = s.claim.map fun _ => f s.name := by
  obtain ⟨k,n,t⟩ := x
  obtain ⟨rfl,rfl,_⟩ := h
  unfold Symbol.claim means
  cases s.external <;> cases s.location <;> rfl

/-- What a symbol of the Lean linker refers to so that archives are searched for it. -/
def refers (s : Symbol) : Option String :=
  match s.location with
  | .undefined => if s.external then some s.name else none
  | .alias t => some t
  | _ => none

theorem wanted_one {f : String → T} {x : linkage.Linkage × T × T} {s : Symbol} (h : Seen f x (some s)) (seen : ∀ t, s.location = .alias t → s.external = true) :
    wanted x = (refers s).map f := by
  obtain ⟨k,n,t⟩ := x
  obtain ⟨rfl,rfl,other⟩ := h
  unfold means refers
  dsimp only at other
  cases l : s.location with
  | «alias» u => rw [seen u l]; simp only [ite_true,wanted,other u l,Option.map_some]
  | _ => cases s.external <;> rfl

theorem numbered {α β γ : Type} {g : Nat → α → Option β} {p : β → γ} {q : α → Option γ} (each : ∀ i s, (g i s).map p = q s) (l : List α) :
    ((l.mapIdx g).filterMap id).map p = l.filterMap q := by
  induction l generalizing g with
  | nil => rfl
  | cons s l ih =>
    have := ih (g := fun i => g (i+1)) fun i s => each (i+1) s
    rw [List.mapIdx_cons,List.filterMap_cons,List.filterMap_cons,← each 0 s,← this]
    cases g 0 s <;> rfl

/-- **The names that archives are searched for and by.** -/
theorem names_searched {f : String → T} {rows : List (linkage.Linkage × T × T)} {read : List (Option Symbol)} (same : List.Forall₂ (Seen f) rows read)
    {o : ObjectFile} (symbols : read.filterMap id = o.symbols.toList) (seen : ∀ s ∈ o.symbols.toList, ∀ t, s.location = .alias t → s.external = true)
    {path : String} {always : Bool} {position : Nat} :
    let c := Candidate.new path (.ok o) always position
    rows.filterMap defined = MachoNameDriver.defs f c ∧ rows.filterMap wanted = MachoNameDriver.asks f c := by
  intro c
  have same_ : ∀ {p : linkage.Linkage × T × T → Option T} {q : Symbol → Option T}, (∀ x, x.1 = .Own → p x = none) →
      (∀ x s, s ∈ o.symbols.toList → Seen f x (some s) → p x = q s) → rows.filterMap p = o.symbols.toList.filterMap q := by
    intro p q none_ some_
    rw [← symbols] at some_ ⊢
    clear symbols seen
    induction same with
    | nil => rfl
    | @cons x s _ rest h _ ih =>
      cases s with
      | none =>
        rw [List.filterMap_cons_none (none_ x h),List.filterMap_cons_none (by rfl)]
        exact ih fun x s hs => some_ x s (by simpa using hs)
      | some s =>
        have one := some_ x s (by simp) h
        rw [List.filterMap_cons (f := id),List.filterMap_cons,one]
        dsimp only [id]
        rw [List.filterMap_cons,ih fun x s hs => some_ x s (by simp only [List.filterMap_cons,id]; exact List.mem_cons_of_mem _ hs)]
  constructor
  · rw [same_ (q := fun s => s.claim.map fun _ => f s.name) (fun x h => by obtain ⟨k,n,t⟩ := x; cases h; rfl) fun x s _ h => defined_one h]
    simp only [c,MachoNameDriver.defs,Candidate.new,ObjectFile.summary,Array.toList_filterMap,Array.toList_mapIdx]
    exact (numbered (fun i s => by cases s.claim <;> rfl) _).symm
  · rw [same_ (q := fun s => (refers s).map f) (fun x h => by obtain ⟨k,n,t⟩ := x; cases h; rfl) fun x s hs h => wanted_one h (seen s hs)]
    simp only [c,MachoNameDriver.asks,Candidate.new,ObjectFile.summary,Array.toList_filterMap,Array.toList_mapIdx]
    rw [List.filter_eq_self.mpr]
    · exact (numbered (fun i s => by unfold refers; cases s.location <;> cases s.external <;> rfl) _).symm
    · intro d hd
      obtain ⟨x,hx,e⟩ := List.mem_filterMap.mp hd
      obtain ⟨i,lt,rfl⟩ := List.mem_mapIdx.mp hx
      dsimp only [id] at e
      split at e
      · split at e <;> cases e; rfl
      · cases e; rfl
      · cases e

/-! ## The loop over a file's symbols -/

open IteratorStream (Reads)
open Aeneas.Std (core.result.Result)

/-- What `search` relies on. `out w` has the names that `w` took, as defined and as wanted. Row `i` has the name `called i` and may stand for `stands i`. -/
structure Takes {S E : Type} (inst : linkage.Names S E) (out : S → List T × List T) (called stands : Nat → T) : Prop where
  define : ∀ w (i : Std.Usize) y, ∃ w', inst.define w i y = ok w' ∧ out w' = ((out w).1 ++ [called i.val],(out w).2)
  want : ∀ w (i : Std.Usize) y, ∃ w', inst.want w i y = ok w' ∧ out w' = ((out w).1,(out w).2 ++ [called i.val])
  want_target : ∀ w (i : Std.Usize) y, ∃ w', inst.want_target w i y = ok (.Ok (),w') ∧ out w' = ((out w).1,(out w).2 ++ [stands i.val])

/-- The rows from number `k` on, as `names_searched` has them. -/
def rowsFrom (called stands : Nat → T) (k : Nat) (ks : List linkage.Linkage) : List (linkage.Linkage × T × T) := (ks.zipIdx k).map fun (l,i) => (l,called i,stands i)

/-- **The names that Bald takes from a file** are those of its symbols, in their order. -/
theorem search_from {S E I : Type} {iter : core.iter.traits.iterator.Iterator I (core.result.Result Nlist64 E)} {inst : linkage.Names S E} {out : S → List T × List T} {called stands : Nat → T}
    (takes : Takes inst out called stands) : ∀ (ys : List Nlist64) (ks : List linkage.Linkage) (it : I) (w : S) (row : Std.Usize), Reads iter.next it (ys.map .Ok) →
      List.Forall₂ (fun y k => linkage.linkage y = ok k) ys ks → row.val + ys.length ≤ Std.Usize.max →
      ∃ w', linkage.search_loop iter inst it w row = ok (.Ok (),w') ∧
        out w' = ((out w).1 ++ (rowsFrom called stands row.val ks).filterMap defined,(out w).2 ++ (rowsFrom called stands row.val ks).filterMap wanted)
  | [], _, it, w, row, read, kinds, _ => by
    cases kinds
    cases read with
    | nil stop =>
      refine ⟨w,?_,by simp [rowsFrom]⟩
      rw [linkage.search_loop,loop.eq_def]
      simp only [linkage.search_loop.body,stop,bind_ok,bind_tc_ok,uncurry]
  | y :: ys, _, it, w, row, read, kinds, small => by
    cases kinds with
    | @cons _ k _ ks kind kinds =>
    cases read with
    | @cons _ j _ _ step read =>
    obtain ⟨next,add,add',nv⟩ := Straight.plusSize row 1#usize (by simp only [List.length_cons] at small; scalar_tac)
    have nv : next.val = row.val + 1 := nv
    have small : next.val + ys.length ≤ Std.Usize.max := by simp only [List.length_cons] at small; omega
    have go : ∀ w1, (linkage.search_loop.body iter inst it w row = ok (.cont (j,w1,next))) → linkage.search_loop iter inst it w row = linkage.search_loop iter inst j w1 next := by
      intro w1 h
      rw [linkage.search_loop,loop.eq_def]
      simp only [h,bind_ok]; rfl
    have head : rowsFrom called stands row.val (k :: ks) = (k,called row.val,stands row.val) :: rowsFrom called stands next.val ks := by simp [rowsFrom,nv]
    rw [head]
    cases k with
    | Own =>
      obtain ⟨w',run,eq⟩ := search_from takes ys ks j w next read kinds small
      exact ⟨w',(go w (by simp only [linkage.search_loop.body,step,kind,lift,add,add',core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry])).trans run,by simpa [List.filterMap_cons,defined,wanted] using eq⟩
    | Defined =>
      obtain ⟨w1,one,e1⟩ := takes.define w row y
      obtain ⟨w',run,eq⟩ := search_from takes ys ks j w1 next read kinds small
      exact ⟨w',(go w1 (by simp only [linkage.search_loop.body,step,kind,one,lift,add,add',core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry])).trans run,by rw [eq,e1]; simp [List.filterMap_cons,defined,wanted]⟩
    | Undefined =>
      obtain ⟨w1,one,e1⟩ := takes.want w row y
      obtain ⟨w',run,eq⟩ := search_from takes ys ks j w1 next read kinds small
      exact ⟨w',(go w1 (by simp only [linkage.search_loop.body,step,kind,one,lift,add,add',core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry])).trans run,by rw [eq,e1]; simp [List.filterMap_cons,defined,wanted]⟩
    | Indirect =>
      obtain ⟨w1,one,e1⟩ := takes.define w row y
      obtain ⟨w2,two,e2⟩ := takes.want_target w1 row y
      obtain ⟨w',run,eq⟩ := search_from takes ys ks j w2 next read kinds small
      exact ⟨w',(go w2 (by simp only [linkage.search_loop.body,step,kind,one,two,lift,add,add',core.result.Result.Insts.CoreOpsTry.branch,bind_ok,bind_tc_ok,uncurry])).trans run,by rw [eq,e2,e1]; simp [List.filterMap_cons,defined,wanted]⟩

/-- One row of a symbol table, as Bald has it and as the Lean linker reads it. That drops the rows for debuggers. -/
structure Row_ (f : String → T) (sections : _root_.Array MachoLink.Section) (called stands : Nat → T) (i : Nat) (y : Nlist64) (r : Row) (s : Symbol) : Prop where
  same : Same y r
  /-- It doesn't read rows for debuggers. -/
  read : r.stab = false → readSymbol r sections = .ok s
  called : called i = f r.name
  stands : r.kind = 0xa → stands i = f (r.other.getD "")
  /-- Only a name that other files see is an alias. -/
  visible : r.stab = false → r.kind = 0xa → r.external = true

/-- **What Bald takes from a file is what the Lean linker searches for.** The file has the rows `rs`, whose symbols are `ss`. -/
theorem file_is {S E I : Type} {iter : core.iter.traits.iterator.Iterator I (core.result.Result Nlist64 E)} {inst : linkage.Names S E} {out : S → List T × List T} {called stands : Nat → T}
    (takes : Takes inst out called stands) {f : String → T} {sections : _root_.Array MachoLink.Section} {ys : List Nlist64} {rs : List (Row × Symbol)} (size : ys.length = rs.length)
    (rows : ∀ (i : Nat) y r s, ys[i]? = some y → rs[i]? = some (r,s) → Row_ f sections called stands i y r s) {o : ObjectFile}
    (symbols : (rs.filter fun x => !x.1.stab).map (·.2) = o.symbols.toList) (few : ys.length ≤ Std.Usize.max) {it : I} (read : Reads iter.next it (ys.map .Ok)) {w : S} (empty : out w = ([],[]))
    {path : String} {always : Bool} {position : Nat} :
    let c := Candidate.new path (.ok o) always position
    ∃ w', linkage.search iter inst it w = ok (.Ok (),w') ∧ out w' = (MachoNameDriver.defs f c,MachoNameDriver.asks f c) := by
  intro c
  let kind := fun x : Row × Symbol => if x.1.stab then linkage.Linkage.Own else means x.2
  obtain ⟨w',run,eq⟩ := search_from takes ys (rs.map kind) it w 0#usize read (by
    rw [List.forall₂_iff_get]
    refine ⟨by simpa using size,fun i h1 h2 => ?_⟩
    have h2 : i < rs.length := by simpa using h2
    have := rows i _ _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)
    simpa [kind] using linkage_is this.same this.read) (by simpa using few)
  refine ⟨w',run,?_⟩
  rw [eq,empty,List.nil_append,List.nil_append]
  have seen : ∀ i r s, rs[i]? = some (r,s) → ∃ y, ys[i]? = some y ∧ Row_ f sections called stands i y r s := fun i r s h => by
    have lt := (List.getElem?_eq_some_iff.mp h).1
    exact ⟨_,List.getElem?_eq_getElem (by omega),rows i _ r s (List.getElem?_eq_getElem (by omega)) h⟩
  have place : ∀ {r s}, readSymbol r sections = .ok s → s.name = r.name ∧ s.external = r.external ∧ ∀ t, s.location = .alias t → r.kind = 0xa ∧ t = r.other.getD "" := fun {r s} read => by
    unfold readSymbol at read
    obtain ⟨location,at_,read⟩ := CoreLink.bind_ok.mp read
    obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
    obtain ⟨_,_,read⟩ := CoreLink.bind_ok.mp read
    cases read
    refine ⟨rfl,rfl,fun t h => ?_⟩
    dsimp only at h; subst h
    unfold symbolLocation at at_
    split at at_
    · split at at_ <;> cases at_
    · cases at_
    · rename_i k; cases at_; exact ⟨k,rfl⟩
    · split at at_
      · obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
        obtain ⟨_,_,at_⟩ := CoreLink.bind_ok.mp at_
        cases at_
      · cases at_
    · cases at_
  obtain ⟨d,a⟩ := names_searched (f := f) (rows := rowsFrom called stands 0 (rs.map kind)) (read := rs.map fun x => if x.1.stab then none else some x.2) (o := o) (by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [rowsFrom],fun i h1 h2 => ?_⟩
    have h2 : i < rs.length := by simpa using h2
    obtain ⟨y,_,row⟩ := seen i rs[i].1 rs[i].2 (List.getElem?_eq_getElem h2)
    simp only [rowsFrom,List.get_eq_getElem,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,kind]
    cases st : rs[i].1.stab with
    | true => simp [Seen]
    | false =>
      obtain ⟨n,_,al⟩ := place (row.read st)
      simp only [Bool.false_eq_true,ite_false,Seen]
      refine ⟨trivial,by rw [row.called,n],fun t h => ?_⟩
      obtain ⟨k,rfl⟩ := al t h
      exact row.stands k) (by
    rw [← symbols]
    generalize rs = l
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.filterMap_map] at ih ⊢; cases h : x.1.stab <;> simp [List.filterMap_cons,List.filter_cons,h] <;> simpa [Function.comp_def] using ih) (fun s hs t h => by
    rw [← symbols] at hs
    obtain ⟨⟨r,s'⟩,hx,rfl⟩ := List.mem_map.mp hs
    obtain ⟨mem,st⟩ := List.mem_filter.mp hx
    obtain ⟨i,at_⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨y,_,row⟩ := seen i r s' at_
    obtain ⟨_,ex,al⟩ := place (row.read (by simpa using st))
    rw [ex]; exact row.visible (by simpa using st) (al t h).1) (path := path) (always := always) (position := position)
  exact Prod.ext d a

#print axioms linkage_is
#print axioms names_searched
#print axioms search_from
#print axioms file_is
end MachoLinkage
