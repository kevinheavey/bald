import WasmCustomParts

/-! All custom sections of the output. `places` gives each input's section its place in the one with its name, and `gather` makes one
section for each name, with every input's in it. -/
set_option linter.unusedSimpArgs false

open Aeneas Aeneas.Std Result ControlFlow bald_wasm_customs WasmLink.Meaning WasmCustomNames
open Aeneas.Std.core.iter.traits.iterator (Iterator)
namespace WasmCustomParts
variable {V I : Type}

private theorem unbind {α β : Type} {m : Result α} {f : α → Result β} {out : β} (h : (m >>= f) = ok out) :
    ∃ x, m = ok x ∧ f x = ok out := by
  cases m <;> simp_all

private theorem equal {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

private theorem pushed {α : Type} {v w : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok w) : w.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [← equal h]; simp
  · simp at h

abbrev Table (V : Type) := hashbrown_1.map.HashMap Str V foldhash.fast.RandomState allocator_api2.stable.alloc.global.Global

/-- What a table has for a name: the entry that was put there last. -/
def look (m : Table V) (q : Str) : Option V := (List.find? (fun e : Str × V => decide (q = e.1)) m).map (·.2)

private theorem get_ok (m : Table V) (q : Str) : hashbrown_1.map.HashMap.get (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
    (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator Str.Insts.CoreHashHash
    (equivalent.Equivalent.Blanket Str.Insts.CoreCmpEq (Shared0T.Insts.CoreBorrowBorrow Str)) m q = ok (look m q) := by
  unfold hashbrown_1.map.HashMap.get look
  induction (m : List (Str × V)) with
  | nil => rfl
  | cons e m ih =>
    rw [List.foldr_cons,ih]
    simp only [equivalent.Equivalent.Blanket.equivalent,Shared0T.Insts.CoreBorrowBorrow.borrow,bind_ok,core.str.traits.PartialEqStr.eq,List.find?_cons]
    by_cases h : q = e.1 <;> simp [h]

private theorem insert_ok (m : Table V) (k : Str) (v : V) : ∃ old, hashbrown_1.map.HashMap.insert (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq)
    (Shared0T.Insts.CoreHashHash Str.Insts.CoreHashHash) foldhash.fast.RandomState.Insts.CoreHashBuildHasherFoldHasher
    allocator_api2.stable.alloc.global.Global.Insts.Allocator_api2StableAllocAllocator m k v = ok (old,(k,v)::m) := by
  unfold hashbrown_1.map.HashMap.insert
  suffices h : ∀ m : List (Str × V), ∃ old, m.foldr (fun (e : Str × V) rest => do
      let same ← (Shared0A.Insts.CoreCmpEq Str.Insts.CoreCmpEq).partialEqInst.eq k e.1
      if same then ok (some e.2) else rest) (ok none) = ok old by
    obtain ⟨old,h⟩ := h m
    exact ⟨old,by rw [h]; simp only [bind_ok]⟩
  intro m
  induction m with
  | nil => exact ⟨none,rfl⟩
  | cons e m ih =>
    obtain ⟨old,ih⟩ := ih
    rw [List.foldr_cons,ih]
    by_cases h : k = e.1
    · exact ⟨some e.2,by simp [core.cmp.impls.PartialEqShared.eq,core.str.traits.PartialEqStr.eq,h]⟩
    · exact ⟨old,by simp [core.cmp.impls.PartialEqShared.eq,core.str.traits.PartialEqStr.eq,h]⟩

private theorem look_cons (m : Table V) (k q : Str) (v : V) : look (((k,v)::m : List (Str × V)) : Table V) q = if q = k then some v else look m q := by
  unfold look
  rw [List.find?_cons]
  by_cases h : q = k <;> simp [h]

/-! ## Places -/

/-- An input's section for `places`: its name and size, and where it is if a pool of strings has it. -/
abbrev Sized := Str × Std.Usize × Option Std.U32

/-- What `places` is given and gives, for one name. -/
def lensOf (label : Str) (rows : List Sized) : List Std.Usize := rows.filterMap fun r => if r.1 = label ∧ r.2.2 = none then some r.2.1 else none
def startsOf (label : Str) (rows : List Sized) (starts : List Std.U32) : List Std.U32 :=
  (rows.zip starts).filterMap fun r => if r.1.1 = label ∧ r.1.2.2 = none then some r.2 else none

theorem places_exact {it : Iterator I Sized} {i : I} {rows : List Sized} (yields : it.Yields i rows)
    {v : alloc.vec.Vec Std.U32} (ran : parts.places it i = ok (some v)) :
    v.val.length = rows.length ∧ ∀ label, Places label 0#u32 (lensOf label rows) (startsOf label rows v.val) := by
  suffices go : ∀ {i rows}, it.Yields i rows → ∀ {sizes : Table Std.U32} {before v : alloc.vec.Vec Std.U32}, parts.places_loop it i sizes before = ok (some v) →
      ∃ new, v.val = before.val ++ new ∧ new.length = rows.length ∧
        ∀ label, Places label ((look sizes label).getD 0#u32) (lensOf label rows) (startsOf label rows new) by
    unfold parts.places at ran
    obtain ⟨sizes,new,ran⟩ := unbind ran
    cases equal new
    obtain ⟨new,e,len,all⟩ := go yields ran
    have e : v.val = new := by simpa using e
    exact ⟨by rw [e]; exact len,fun label => by rw [e]; exact all label⟩
  intro i rows yields
  induction yields with
  | nil step =>
    intro sizes before v ran
    rw [parts.places_loop,loop.eq_def] at ran
    simp only [parts.places_loop.body,step,bind_ok,uncurry] at ran
    cases equal ran
    exact ⟨[],by simp,rfl,fun label => .nil⟩
  | cons step rest ih =>
    rename_i s t x xs
    obtain ⟨label0,len,pooled⟩ := x
    intro sizes before v ran
    rw [parts.places_loop,loop.eq_def] at ran
    obtain ⟨c,body,ran⟩ := unbind ran
    simp only [parts.places_loop.body,step,bind_ok,uncurry,get_ok] at body
    cases pooled with
    | some there =>
      obtain ⟨before',push,body⟩ := unbind body
      cases equal body
      obtain ⟨new,e,length,all⟩ := ih ran
      refine ⟨there::new,by rw [e,pushed push]; simp,by simp [length],fun label => ?_⟩
      simpa [lensOf,startsOf] using all label
    | none =>
    dsimp only at body
    obtain ⟨size,hs,body⟩ := unbind body
    have hs : size = (look sizes label0).getD 0#u32 := by
      cases h : look sizes label0 <;> rw [h] at hs <;> exact (equal hs).symm
    obtain ⟨⟨o,size'⟩,one,body⟩ := unbind body
    cases o with
    | none =>
      simp [core.option.Try.branch,core.option.FromResidual.from_residual] at body
      cases body
      simp at ran
    | some start =>
      simp only [uncurry] at body
      rw [show core.option.Try.branch (some start) = ok (.Continue start) from rfl] at body
      simp only [bind_ok] at body
      obtain ⟨before',push,body⟩ := unbind body
      obtain ⟨old,ins⟩ := insert_ok sizes label0 size'
      rw [ins] at body
      simp only [bind_ok] at body
      cases equal body
      obtain ⟨new,e,length,all⟩ := ih ran
      refine ⟨start::new,by rw [e,pushed push]; simp,by simp [length],fun label => ?_⟩
      have := all label
      rw [look_cons] at this
      by_cases same : label0 = label
      · subst same
        simp only [lensOf,startsOf,List.filterMap_cons,List.zip_cons_cons,and_self,ite_true] at this ⊢
        exact .cons (hs ▸ one) this
      · simp only [lensOf,startsOf,List.filterMap_cons,List.zip_cons_cons,same,false_and,ite_false,Ne.symm same] at this ⊢
        exact this

/-! ## Sections -/

abbrev Input := Str × Std.U32 × Option Buffer

def empty (label : Str) : Section := ⟨label,alloc.vec.Vec.new Piece,0#usize⟩

/-- The parts with one name, each with its place. -/
def partsOf (label : Str) (rows : List Input) : List (Std.U32 × Buffer) := rows.filterMap fun r => if r.1 = label then r.2.2.map (r.2.1,·) else none

private theorem partsOf_append (label : Str) (rows : List Input) (r : Input) :
    partsOf label (rows ++ [r]) = partsOf label rows ++ (if r.1 = label then (r.2.2.map (r.2.1,·)).toList else []) := by
  unfold partsOf
  rw [List.filterMap_append]
  congr 1
  obtain ⟨l,start,b⟩ := r
  by_cases h : l = label <;> cases b <;> simp [h]

private theorem joinAll_append (s : Section) (rows : List (Std.U32 × Buffer)) (r : Std.U32 × Buffer) :
    joinAll s (rows ++ [r]) = (joinAll s rows >>= fun t => parts.join t r.1 r.2) := by
  simp [joinAll,List.foldlM_append]

private theorem named_ok {c t : Section} {start : Std.U32} {b : Buffer} (h : parts.join c start b = ok t) : t.«name» = c.«name» := by
  have push : ∀ {s t : Section} {x : Piece}, bald_wasm_binary.binary.Custom.push s x = ok t → t.«name» = s.«name» := by
    intro s t x h
    unfold bald_wasm_binary.binary.Custom.push at h
    obtain ⟨_,_,h⟩ := unbind h
    obtain ⟨_,_,h⟩ := unbind h
    obtain ⟨_,_,h⟩ := unbind h
    cases equal h
    rfl
  unfold parts.join at h
  obtain ⟨_,_,h⟩ := unbind h
  obtain ⟨_,_,h⟩ := unbind h
  obtain ⟨_,_,h⟩ := unbind h
  obtain ⟨u,zeros,h⟩ := unbind h
  refine (push h).trans ?_
  show u.1 = _
  split at zeros
  · obtain ⟨_,_,zeros⟩ := unbind zeros
    obtain ⟨s1,one,zeros⟩ := unbind zeros
    cases equal zeros
    exact push one
  · cases equal zeros
    rfl

/-- The state after some inputs: a section for each name so far, with the parts so far. -/
structure State (done : List Input) (sections : List Section) (index : Table Std.Usize) : Prop where
  right : ∀ (k : Nat) s, sections[k]? = some s → (∃ i, look index s.«name» = some i ∧ i.val = k) ∧ joinAll (empty s.«name») (partsOf s.«name» done) = ok s
  found : ∀ label i, look index label = some i → ∃ s, sections[i.val]? = some s ∧ s.«name» = label
  all : ∀ r ∈ done, (look index r.1).isSome = true

private theorem State.fresh {done sections index} (st : State done sections index) {label : Str} (none_ : look index label = none) :
    partsOf label done = [] := by
  unfold partsOf
  rw [List.filterMap_eq_nil_iff]
  intro r m
  have := st.all r m
  by_cases h : r.1 = label
  · rw [h,none_] at this; cases this
  · simp [h]

private theorem State.register {done sections index} (st : State done sections index) {label : Str} (none_ : look index label = none) {i : Std.Usize}
    (len : i.val = sections.length) : State done (sections ++ [empty label]) ((label,i)::index : List (Str × Std.Usize)) where
  right k s h := by
    rw [look_cons]
    by_cases old : k < sections.length
    · rw [List.getElem?_append_left old] at h
      obtain ⟨⟨j,a,b⟩,c⟩ := st.right k s h
      have : s.«name» ≠ label := by rintro rfl; rw [none_] at a; cases a
      exact ⟨⟨j,by rw [ite_eq_right this]; exact a,b⟩,c⟩
    · have : k = sections.length := by
        have := (List.getElem?_eq_some_iff.mp h).1
        simp at this
        omega
      subst this
      simp at h
      subst h
      exact ⟨⟨i,by simp [empty],len⟩,by rw [show (empty label).«name» = label from rfl,st.fresh none_]; rfl⟩
  found l j h := by
    rw [look_cons] at h
    split at h
    · rename_i same
      cases h
      exact ⟨empty label,by rw [len]; simp,same.symm⟩
    · obtain ⟨s,a,b⟩ := st.found l j h
      exact ⟨s,by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1]; exact a,b⟩
  all r m := by
    rw [look_cons]
    split
    · rfl
    · exact st.all r m

/-- Without contents, nothing changes. -/
private theorem State.skip {done sections index} (st : State done sections index) {r : Input} (none_ : r.2.2 = none) {i} (here : look index r.1 = some i) :
    State (done ++ [r]) sections index where
  right k s h := by
    obtain ⟨a,b⟩ := st.right k s h
    refine ⟨a,?_⟩
    rw [partsOf_append,none_]
    simpa using b
  found := st.found
  all q m := by
    rcases List.mem_append.mp m with m | m
    · exact st.all q m
    · cases List.mem_singleton.mp m; rw [here]; rfl

private theorem State.put {done sections index} (st : State done sections index) {r : Input} {b} (some_ : r.2.2 = some b) {i} (here : look index r.1 = some i)
    {c t : Section} (at_ : sections[i.val]? = some c) (one : parts.join c r.2.1 b = ok t) : State (done ++ [r]) (sections.set i.val t) index where
  right k s h := by
    obtain ⟨c',a',same⟩ := st.found _ _ here
    cases at_.symm.trans a'
    by_cases k' : i.val = k
    · subst k'
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1] at h
      cases h
      obtain ⟨a,b'⟩ := st.right _ c at_
      rw [named_ok one]
      refine ⟨a,?_⟩
      rw [partsOf_append,ite_eq_left same.symm,some_]
      show joinAll _ (_ ++ [(r.2.1,b)]) = _
      rw [joinAll_append,b']
      simpa only [bind_tc_ok] using one
    · rw [List.getElem?_set_ne k'] at h
      obtain ⟨⟨j,a,b'⟩,c''⟩ := st.right k s h
      refine ⟨⟨j,a,b'⟩,?_⟩
      have : r.1 ≠ s.«name» := by
        intro e
        rw [← e,here] at a
        cases a
        exact k' b'
      rw [partsOf_append,ite_eq_right this,List.append_nil]
      exact c''
  found l j h := by
    obtain ⟨s,a,b'⟩ := st.found l j h
    by_cases k' : i.val = j.val
    · refine ⟨t,by rw [← k']; exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp at_).1,?_⟩
      rw [← k',at_] at a
      cases a
      rw [named_ok one,b']
    · exact ⟨s,by rw [List.getElem?_set_ne k']; exact a,b'⟩
  all q m := by
    rcases List.mem_append.mp m with m | m
    · exact st.all q m
    · cases List.mem_singleton.mp m; rw [here]; rfl

private theorem at_index {v : alloc.vec.Vec Section} {i : Std.Usize} {c back}
    (read : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Section) v i = ok (c,back)) :
    v.val[i.val]? = some c ∧ ∀ c', (back c').val = v.val.set i.val c' := by
  by_cases inside : i.val < v.val.length
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    obtain ⟨⟨x,f⟩,run,rfl,rfl⟩ := Straight.result (alloc.vec.Vec.index_mut_usize_spec v i inside)
    cases equal (read.symm.trans run)
    exact ⟨List.getElem?_eq_getElem inside,fun g' => by simp⟩
  · simp only [alloc.vec.Vec.index_mut_slice_index] at read
    simp [alloc.vec.Vec.index_mut_usize,alloc.vec.Vec.index_usize,inside] at read

/-- **One section for each name.** Every input's name has its section, and that has the parts with this name, each joined at its place. -/
theorem gather_exact {it : Iterator I Input} {i : I} {rows : List Input} (yields : it.Yields i rows) {v : alloc.vec.Vec Section}
    (ran : parts.gather it i = ok v) :
    (∀ s ∈ v.val, joinAll (empty s.«name») (partsOf s.«name» rows) = ok s) ∧ (v.val.map (·.«name»)).Nodup ∧ ∀ r ∈ rows, ∃ s ∈ v.val, s.«name» = r.1 := by
  suffices go : ∀ {i rows}, it.Yields i rows → ∀ {done : List Input} {sections : alloc.vec.Vec Section} {index : Table Std.Usize}, State done sections.val index →
      parts.gather_loop it i sections index = ok v → ∃ index', State (done ++ rows) v.val index' by
    unfold parts.gather at ran
    obtain ⟨index,new,ran⟩ := unbind ran
    cases equal new
    obtain ⟨index,st⟩ := go yields (done := []) (sections := alloc.vec.Vec.new Section) (index := ([] : List (Str × Std.Usize)))
      ⟨fun k s h => by simp at h,fun _ _ h => by simp [look] at h,nofun⟩ ran
    rw [List.nil_append] at st
    refine ⟨fun s m => ?_,?_,fun r m => ?_⟩
    · obtain ⟨k,h⟩ := List.mem_iff_getElem?.mp m
      exact (st.right k s h).2
    · refine List.pairwise_iff_getElem.mpr fun a b ha hb lt => ?_
      simp only [List.length_map] at ha hb
      simp only [List.getElem_map]
      intro same
      obtain ⟨⟨x,hx,vx⟩,_⟩ := st.right a _ (List.getElem?_eq_getElem ha)
      obtain ⟨⟨y,hy,vy⟩,_⟩ := st.right b _ (List.getElem?_eq_getElem hb)
      rw [same,hy] at hx
      cases hx
      omega
    · obtain ⟨j,hj⟩ := Option.isSome_iff_exists.mp (st.all r m)
      obtain ⟨s,a,b⟩ := st.found _ _ hj
      exact ⟨s,List.mem_iff_getElem?.mpr ⟨_,a⟩,b⟩
  intro i rows yields
  induction yields with
  | nil step =>
    intro done sections index st ran
    rw [parts.gather_loop,loop.eq_def] at ran
    simp only [parts.gather_loop.body,step,bind_ok,uncurry] at ran
    cases equal ran
    exact ⟨index,by rw [List.append_nil]; exact st⟩
  | cons step rest ih =>
    rename_i s t x xs
    obtain ⟨label0,start,b⟩ := x
    intro done sections index st ran
    rw [parts.gather_loop,loop.eq_def] at ran
    obtain ⟨c,body,ran⟩ := unbind ran
    simp only [parts.gather_loop.body,step,bind_ok,uncurry,get_ok] at body
    obtain ⟨⟨sections1,index1,k⟩,registered,body⟩ := unbind body
    have : State done sections1.val index1 ∧ look index1 label0 = some k := by
      cases h : look index label0 with
      | some k' => rw [h] at registered; cases equal registered; exact ⟨st,h⟩
      | none =>
        rw [h] at registered
        obtain ⟨old,ins⟩ := insert_ok index label0 (alloc.vec.Vec.len sections)
        dsimp only at registered
        rw [ins] at registered
        simp only [bind_ok] at registered
        obtain ⟨c0,named_,registered⟩ := unbind registered
        have : c0 = empty label0 := by unfold bald_wasm_binary.binary.Custom.named at named_; exact (equal named_).symm
        subst this
        obtain ⟨sections2,push,registered⟩ := unbind registered
        cases equal registered
        refine ⟨?_,by rw [look_cons,ite_eq_left rfl]⟩
        rw [pushed push]
        exact st.register h (by simp)
    obtain ⟨st1,here⟩ := this
    have next : ∀ {sections2 : alloc.vec.Vec Section}, State (done ++ [(label0,start,b)]) sections2.val index1 → c = .cont (t,sections2,index1) →
        ∃ index', State (done ++ (label0,start,b)::xs) v.val index' := by
      rintro sections2 st2 rfl
      have := ih st2 ran
      simpa using this
    cases b with
    | none => exact next (st1.skip rfl here) (equal body).symm
    | some bytes =>
      obtain ⟨⟨c0,back⟩,read,body⟩ := unbind body
      obtain ⟨c1,one,body⟩ := unbind body
      obtain ⟨at_,set⟩ := at_index read
      refine next (sections2 := back c1) ?_ (equal body).symm
      rw [set]
      exact st1.put rfl here at_ one

/-! ## Both together -/

/-- An input's section that has a place: file, position there, name and contents. -/
abbrev Placed := Nat × Nat × Str × Buffer

/-- What `places` gets for an input's section. -/
def sized {K : Type} (which : K → Placed) (pooled : K → Option Std.U32) (k : K) : Sized := ((which k).2.2.1,(which k).2.2.2.len,pooled k)

variable {K : Type} {which : K → Placed} {pooled : K → Option Std.U32}

private theorem zip_filter (label : Str) : ∀ {rows : List K} {starts : List Std.U32}, starts.length = rows.length →
    (∀ k ∈ rows, (which k).2.2.1 = label → pooled k = none) →
    (startsOf label (rows.map (sized which pooled)) starts).zip (((rows.map which).filter (·.2.2.1 = label)).map (·.2.2.2)) =
      (rows.zip starts).filterMap fun r => if (which r.1).2.2.1 = label then some (r.2,(which r.1).2.2.2) else none
  | [], _, _, _ => by simp [startsOf]
  | r::rows, [], h, _ => by simp at h
  | r::rows, s::starts, h, own => by
    have ih := zip_filter label (rows := rows) (starts := starts) (by simpa using h) fun r m => own r (List.mem_cons_of_mem _ m)
    have here := own r List.mem_cons_self
    by_cases same : (which r).2.2.1 = label
    · simp [startsOf,sized,same,here same] at ih ⊢; exact ih
    · simp [startsOf,sized,same] at ih ⊢; exact ih

private theorem lens_filter (label : Str) : ∀ rows : List K, (∀ k ∈ rows, (which k).2.2.1 = label → pooled k = none) →
    lensOf label (rows.map (sized which pooled)) = ((rows.map which).filter (·.2.2.1 = label)).map (·.2.2.2.len)
  | [], _ => rfl
  | r::rows, own => by
    have ih := lens_filter label rows fun r m => own r (List.mem_cons_of_mem _ m)
    unfold lensOf at ih ⊢
    rw [List.map_cons,List.filterMap_cons,List.map_cons]
    by_cases h : (which r).2.2.1 = label
    · rw [List.filter_cons_of_pos (by simpa using h),List.map_cons,← ih]
      simp only [sized,h,own r List.mem_cons_self h,and_self,ite_true]
    · rw [List.filter_cons_of_neg (by simpa using h),← ih]
      simp only [sized,h,false_and,ite_false]

/-- And what `gather` gets, once its place is known. -/
def filled {K : Type} (which : K → Placed) (pooled : K → Option Std.U32) (r : K × Std.U32) : Input :=
  ((which r.1).2.2.1,r.2,if (pooled r.1).isSome then none else some (which r.1).2.2.2)

/-- **Custom sections.** For each name that the claim joins (`Link.joins`), `gather` makes a section. The contents of each input's section are in it, where the
claim looks for them. `rows` are the inputs' sections with their contents filled in. A pool can have those of other names. -/
theorem customs_exact {l : Link} {strip : WasmLink.Strip} {j : Join} (mem : j ∈ l.joins strip) {label : Str} (named : Named j.name label)
    {rows : List K} (all : (((rows.map which).filter (·.2.2.1 = label)).map fun r => (r.1,r.2.1,r.2.2.2.val.length)) = rowsOf j.name (l.contributions strip))
    (own : ∀ k ∈ rows, (which k).2.2.1 = label → pooled k = none)
    {I₁ : Type} {it₁ : Iterator I₁ Sized} {i₁} (yields₁ : it₁.Yields i₁ (rows.map (sized which pooled)))
    {starts : alloc.vec.Vec Std.U32} (placed : parts.places it₁ i₁ = ok (some starts))
    {I₂ : Type} {it₂ : Iterator I₂ Input} {i₂} (yields₂ : it₂.Yields i₂ ((rows.zip starts.val).map (filled which pooled)))
    {v : alloc.vec.Vec Section} (ran : parts.gather it₂ i₂ = ok v) (count : 2*rows.length < Std.Usize.max) :
    ∃ s ∈ v.val, s.«name» = label ∧ ∀ x ∈ j.parts, ∃ k ∈ rows, (which k).2.2.1 = label ∧ x.file = (which k).1 ∧ x.custom = (which k).2.1 ∧
      ((contents s).drop x.start).take (which k).2.2.2.val.length = shown (which k).2.2.2.val := by
  obtain ⟨length,places⟩ := places_exact yields₁ placed
  have filled_ : partsOf label ((rows.zip starts.val).map (filled which pooled)) =
      (rows.zip starts.val).filterMap fun r => if (which r.1).2.2.1 = label then some (r.2,(which r.1).2.2.2) else none := by
    unfold partsOf
    rw [List.filterMap_map]
    refine List.filterMap_congr fun r m => ?_
    have : r.1 ∈ rows := (List.of_mem_zip m).1
    simp only [Function.comp,filled]
    by_cases e : (which r.1).2.2.1 = label
    · simp [e,own _ this e]
    · simp [e]
  obtain ⟨right,_,every⟩ := gather_exact yields₂ ran
  let mine := ((rows.map which).filter (·.2.2.1 = label)).map fun r => (r.1,r.2.1,r.2.2.2)
  have lens : lensOf label (rows.map (sized which pooled)) = mine.map (·.2.2.len) := by
    rw [lens_filter label rows own,List.map_map]
    rfl
  have few : mine.length ≤ rows.length := by simp only [mine,List.length_map]; exact (List.length_filter_le _ _).trans (by simp)
  obtain ⟨t,joined,called,bytes⟩ := parts_exact mem named (rows := mine) (by simpa [mine,List.map_map,Function.comp_def] using all)
    (starts := startsOf label _ starts.val) (by rw [← lens]; exact places label) (by omega)
  have same : (startsOf label (rows.map (sized which pooled)) starts.val).zip (mine.map (·.2.2)) = partsOf label ((rows.zip starts.val).map (filled which pooled)) := by
    rw [filled_,← zip_filter label (by simpa using length) own]
    simp [mine,List.map_map,Function.comp_def]
  rw [same] at joined
  obtain ⟨r,m,is⟩ : ∃ r ∈ (rows.zip starts.val).map (filled which pooled), r.1 = label := by
    have : partsOf label ((rows.zip starts.val).map (filled which pooled)) ≠ [] := by
      intro e
      have none_ := e ▸ same
      have : mine ≠ [] := by
        intro e
        apply joins_some mem
        rw [← all]
        simpa [mine] using e
      have long := congrArg List.length none_
      have : (startsOf label (rows.map (sized which pooled)) starts.val).length = mine.length := by
        have := places label
        rw [lens] at this
        have go : ∀ {size lens starts}, Places label size lens starts → starts.length = lens.length := by
          intro size lens starts h
          induction h with
          | nil => rfl
          | cons _ _ ih => simp [ih]
        simpa using go this
      simp [this] at long
      contradiction
    obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ this
    obtain ⟨r,m,h⟩ := List.mem_filterMap.mp hp
    refine ⟨r,m,?_⟩
    by_contra no
    simp [no] at h
  obtain ⟨s,ms,is'⟩ := every r m
  have is' := is'.trans is
  have := right s ms
  rw [is'] at this
  cases equal (joined.symm.trans this)
  refine ⟨t,ms,is',fun x hx => ?_⟩
  obtain ⟨q,mq,h1,h2,h3⟩ := bytes x hx
  obtain ⟨r',mr,rfl⟩ := List.mem_map.mp mq
  obtain ⟨mr,is_⟩ := List.mem_filter.mp mr
  obtain ⟨k,mk_,rfl⟩ := List.mem_map.mp mr
  exact ⟨k,mk_,by simpa using is_,h1,h2,h3⟩

#print axioms places_exact
#print axioms gather_exact
#print axioms customs_exact

end WasmCustomParts
