import LinkReferenceWhole
import LinkReferenceGroups
import LinkReferenceArchive

/-! Every entry of a whole archive occurs exactly once per occurrence
of that archive on the command line, regardless of symbol demand. -/
namespace LinkReference.Whole
open LinkObjects LinkObjects.Ar

/-- For an indexed archive, check the index as well as the chain.
For an unindexed one, start at the first member after any name table. -/
theorem regular_physical {decode b base data} (ok : regularMembers b base .reference decode = .ok data) :
    ∃ names pos ms, Chain b .reference names decode base pos ms ∧ data = ms.map Member.data ∧
      if hasIndex b then Ar.directory b = .ok (expected ms,names,pos)
      else isArchive b ∧ memberStart b 8 = .ok (names,pos) := by
  unfold regularMembers at ok
  split at ok
  · rename_i indexed
    change archiveMembers b base .reference decode = .ok data at ok
    obtain ⟨index,names,pos,ms,head,chain,bytes,eq,_⟩ := Ar.indexed ok
    exact ⟨names,pos,ms,chain,bytes, by rw [ite_eq_left indexed,← eq]; exact head⟩
  · rename_i noIndex
    obtain ⟨_,magic,rest⟩ := bind_read ok
    obtain ⟨⟨names,pos⟩,start,rest⟩ := bind_read rest
    obtain ⟨ms,rows,last⟩ := bind_read rest
    simp only [pure,Except.pure,Except.ok.injEq] at last
    exact ⟨names,pos,ms,chain rows,last.symm,by
      rw [ite_eq_right noIndex]
      exact ⟨checked magic,start⟩⟩

theorem physical {decode} {a : Archive} {base rows i data}
    (read : members a base .reference decode = .ok rows) (slot : rows[i]? = some data) :
    a.Physical true i data := by
  cases a with
  | bsd b => exact (Bsd.occurrence read slot).1
  | thin b fs => exact (Thin.occurrence read slot).1
  | regular b =>
    obtain ⟨names,start,ms,layout,same,dir⟩ := regular_physical read
    rw [same,List.getElem?_map] at slot
    obtain ⟨m,found,rfl⟩ := Option.map_eq_some_iff.mp slot
    obtain ⟨lo,next,_,span,_⟩ := layout.member found
    refine ⟨names,start,m.offset,next,m.name,?_,lo,span⟩
    split at dir
    · exact .inl ⟨_,dir⟩
    exact .inr ⟨rfl,dir⟩

/-- An object takes one slot. A whole archive consumes exactly as
many consecutive slots as its physical member list, even when two
members have the same name or identical contents. -/
inductive Order : Nat → List Input → List ByteArray → Prop
  | nil (base) : Order base [] []
  | object {base b inputs rest} :
      Order (base+1) inputs rest → Order base (.object b :: inputs) (b :: rest)
  | archive {base b ms inputs rest} :
      members b base = .ok ms → Order (base+ms.length) inputs rest →
      Order base (.archive b :: inputs) (ms ++ rest)

theorem expand_iff {base inputs out} :
    expand base inputs = .ok out ↔ Order base inputs out := by
  constructor
  · induction inputs generalizing base out with
    | nil =>
      simp [expand,pure,Except.pure]
      rintro rfl
      exact .nil _
    | cons x xs ih =>
      cases x with
      | object b =>
        rw [expand]
        intro ok
        obtain ⟨rest,more,last⟩ := bind_read ok
        simp only [pure,Except.pure,Except.ok.injEq] at last
        subst out
        exact .object (ih more)
      | archive b =>
        rw [expand]
        intro ok
        obtain ⟨ms,read,more⟩ := bind_read ok
        obtain ⟨rest,recurs,last⟩ := bind_read more
        simp only [pure,Except.pure,Except.ok.injEq] at last
        subst out
        exact .archive read (ih recurs)
  · intro order
    induction order with
    | nil => rfl
    | object _ ih => simp only [expand,Bind.bind,Except.bind,pure,Except.pure,ih]
    | archive read _ ih => simp only [expand,Bind.bind,Except.bind,pure,Except.pure,read,ih]

/-- Splitting the command line immediately before a required archive
identifies its exact interval in the regular input list. -/
theorem interval {base before b after out}
    (ok : expand base (before ++ .archive b :: after) = .ok out) :
    ∃ prior ms suffix, expand base before = .ok prior ∧
      members b (base+prior.length) = .ok ms ∧
      expand (base+prior.length+ms.length) after = .ok suffix ∧ out = prior ++ ms ++ suffix := by
  induction before generalizing base out with
  | nil =>
    rw [List.nil_append,expand] at ok
    obtain ⟨ms,read,more⟩ := bind_read ok
    obtain ⟨rest,recurs,last⟩ := bind_read more
    simp only [pure,Except.pure,Except.ok.injEq] at last
    exact ⟨[],ms,rest,rfl,read,recurs,by simp [← last]⟩
  | cons x xs ih =>
    rw [List.cons_append] at ok
    cases x with
    | object v =>
      rw [expand] at ok
      obtain ⟨rest,more,last⟩ := bind_read ok
      obtain ⟨p,ms,s,prior,read,tail,eq⟩ := ih more
      simp only [pure,Except.pure,Except.ok.injEq] at last
      have off : base + (v :: p).length = base+1+p.length := by simp; omega
      exact ⟨v :: p,ms,s,
        by simp only [expand,Bind.bind,Except.bind,pure,Except.pure,prior],
        by rwa [off],by rwa [off],by simp [← last,eq]⟩
    | archive v =>
      rw [expand] at ok
      obtain ⟨data,first,more⟩ := bind_read ok
      obtain ⟨rest,recurs,last⟩ := bind_read more
      obtain ⟨p,ms,s,prior,read,tail,eq⟩ := ih recurs
      simp only [pure,Except.pure,Except.ok.injEq] at last
      have off : base + (data ++ p).length = base+data.length+p.length := by simp [Nat.add_assoc]
      exact ⟨data ++ p,ms,s,
        by simp only [expand,Bind.bind,Except.bind,pure,Except.pure,first,prior],
        by rwa [off],by rwa [off],
        by simp [← last,eq]⟩

open Relr.Elf Relr.Elf.Objects in
/-- A mandatory member occupies its own regular slot, after any
synthetic command-line definitions. The declarations in that slot
come from the physical ELF bytes at the corresponding archive header. -/
theorem prepared_slot {r : Request} {j : Job} (ok : prepare r = .ok j)
    {before after b prior rows i data}
    (order : expand 0 (before ++ .archive b :: after) = .ok r.regular)
    (first : expand 0 before = .ok prior)
    (read : members b prior.length = .ok rows) (slot : rows[i]? = some data) :
    let n := prior.length + i
    ∃ o f, b.Physical true i data ∧
      j.source.input.regular[(r.options.extra .reference).length + n]? = some o ∧
      readInfoAs 8 1 data = .ok f ∧ Tables data f ∧ Declarations n data f o := by
  intro n
  obtain ⟨pre,ds,post,left,here,_,eq⟩ := interval order
  rw [first] at left
  cases left
  rw [Nat.zero_add,read] at here
  cases here
  obtain ⟨arc,_,os,regular,_,_,info⟩ := input_declarations ok
  have limit : i < rows.length := (List.getElem?_eq_some_iff.mp slot).choose
  have within : n < r.regular.length := by
    rw [eq,List.length_append,List.length_append]
    dsimp [n]
    omega
  have fromFile : (r.regular ++ arc)[n]? = some data := by
    rw [List.getElem?_append_left within,eq,List.append_assoc,
      List.getElem?_append_right (by unfold n; omega)]
    unfold n
    rw [Nat.add_sub_cancel_left,List.getElem?_append_left limit,slot]
  obtain ⟨obj,f,pos,header,tabs,_,defs⟩ := info _ _ fromFile
  have mem : j.source.input.regular[(r.options.extra .reference).length+n]? = some obj := by
    rw [regular,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      List.getElem?_take_of_lt within,pos]
  refine ⟨obj,f,physical read slot,mem,header,tabs,defs ?_⟩
  obtain ⟨_,selected⟩ := regular_prefix ((LinkResolve.select_exact j.source.input _).mp rfl)
  rw [selected]
  exact List.mem_append_left _ (List.mem_of_getElem? mem)

end LinkReference.Whole
