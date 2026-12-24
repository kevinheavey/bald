import CommandOptions
import CommandFiles
import BaldStageCommand

/-! From Bald's flat list of inputs to the files that a link reads. The
theorems compare the groups that the numbers of the inputs make, also with
library scripts among them, with the files that the reference opens. -/
open Aeneas Aeneas.Std Result
open LinkReference LinkReference.Command LinkReference.ScriptSource CommandWords CommandInputs CommandFiles
open CoreLink (Files Snapshot Disk)
open bald_args
open LinkObjects (ResultOf)
open BaldStage (Given Opens)
open ScriptResolve (Same)
namespace CommandOpens

variable {files : Files} {dirs : List String}

/-! ## Lists of inputs -/

/-- An input and its files. -/
abbrev Row := bald_args_common.Input × Got

/-- The files of an input as the leaves of one bracket. -/
def leaves (x : Row) : List (Sequence.Tree Given) := x.2.found.map (leaf x.1.whole_archive)

/-- The reference reads these inputs one after the other, and gets this list. -/
inductive Listed (files : Files) : List Row → List Argument → Prop
  | nil : Listed files [] []
  | cons {x rows ys zs} : Entered files x.1.whole_archive (x.2.trees x.1.whole_archive) x.2.found ys → Listed files rows zs →
      Listed files (x::rows) (ys ++ zs)

theorem Listed.names {rows : List Row} {ys : List Argument} (h : Listed files rows ys) :
    (filesOf ys).map Prod.fst = (rows.flatMap fun x => x.2.found.map fun f => (f.path,f.bytes)).map Prod.fst := by
  induction h with
  | nil => rfl
  | cons e _ ih => rw [filesOf_append,List.map_append,e.names,ih,List.flatMap_cons,List.map_append,List.map_map]; rfl

theorem Listed.read {rows : List Row} {ys : List Argument} (h : Listed files rows ys) :
    ∀ m ∈ rows.flatMap fun x => x.2.found.map fun f => (f.path,f.bytes), files.read m.1 = some m.2 := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    intro m mem
    rcases List.mem_append.mp (List.flatMap_cons ▸ mem) with mem | mem
    · obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mem
      exact e.read f mf
    · exact ih m mem

theorem Listed.leaves {rows : List Row} {ys : List Argument} (h : Listed files rows ys) (flat : ∀ zs, .group zs ∉ ys) :
    List.Forall₂ (Opens files) ys (rows.flatMap leaves) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    rw [List.flatMap_cons]
    exact List.rel_append (e.flat fun zs m => flat zs (by simp [m])) (ih fun zs m => flat zs (by simp [m]))

theorem expand_files (S : Search files dirs) {k : Nat} {l : Bool} {is : List bald_args_common.Input}
    {ps : List (String × Flags)} (each : List.Forall₂ (Is k) is (ps.map fun x => (x.1,x.2,l)))
    (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i) {s s' : ScriptSource.State} (u : Usually dirs s)
    {xs : List Argument}
    (h : (s.expandAll false (ps.map fun x => .file x.1 x.2) : Snapshot _).run files = .ok (s',xs)) :
    Same s s' ∧ ∃ gs, List.Forall₂ (Opened S) is gs ∧ Listed files (is.zip gs) xs := by
  induction ps generalizing is s s' xs with
  | nil =>
    cases each
    simp only [List.map_nil,ScriptSource.State.expandAll] at h
    cases h
    exact ⟨Same.refl _,[],.nil,.nil⟩
  | cons p ps ih =>
    cases each with
    | cons one more =>
    simp only [List.map_cons,ScriptSource.State.expandAll] at h
    obtain ⟨⟨m,ys⟩,first,h⟩ := run_bind h
    obtain ⟨⟨t,zs⟩,rest,h⟩ := run_bind h
    cases h
    obtain ⟨same,g,o,e⟩ := expand_input S one (usual _ (by simp)) (readable _ (by simp)) u first
    obtain ⟨same',gs,os,es⟩ := ih more (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m]))
      (u.same same) rest
    exact ⟨Same.trans same same',g::gs,.cons o os,.cons e es⟩

/-- A nested group is still nested in the reference's list. -/
theorem expand_nested {s s' : ScriptSource.State} {xs zs : List Argument} {ys : List Argument} (m : .group ys ∈ xs)
    (h : (s.expandAll false xs : Snapshot _).run files = .ok (s',zs)) : ∃ us, .group us ∈ zs := by
  induction xs generalizing s s' zs with
  | nil => cases m
  | cons x xs ih =>
    simp only [ScriptSource.State.expandAll] at h
    obtain ⟨⟨t,vs⟩,first,h⟩ := run_bind h
    obtain ⟨⟨t',bs⟩,rest,h⟩ := run_bind h
    cases h
    rcases List.mem_cons.mp m with rfl | m
    · simp only [ScriptSource.State.expand] at first
      obtain ⟨⟨_,us⟩,_,first⟩ := run_bind first
      cases first
      exact ⟨us,by simp⟩
    · obtain ⟨us,m⟩ := ih m rest
      exact ⟨us,by simp [m]⟩

/-! ## The groups -/

def number (x : Row) : Nat := x.1.group.val

/-- Two neighbours are in the same bracket. -/
def joined (a b : Row) : Bool := number a == number b && number a != 0

/-- What one bracket stands for. The objects of a `--start-lib` list act as an archive. -/
def bracket : List Row → ResultOf (List (Sequence.Tree Given))
  | [] => .error "empty"
  | x::xs =>
    if number x = 0 then .ok (x.2.trees x.1.whole_archive)
    else if x.1.lazy then do
      return [.leaf ⟨"",false,← LinkEdit.Archives.collect ((x::xs).flatMap fun y => y.2.found.map fun f => (f.path,f.bytes))⟩]
    else .ok [.group ((x::xs).flatMap leaves)]

/-- The inputs of the link, from Bald's flat list and the files that it opened. -/
def tree (xs : List Row) : ResultOf (List (Sequence.Tree Given)) := return (← (xs.splitBy joined).mapM bracket).flatten

theorem mapM_append {α β : Type} {f : α → ResultOf β} {xs ys : List α} {zs : List β} (h : (xs ++ ys).mapM f = .ok zs) :
    ∃ us vs, xs.mapM f = .ok us ∧ ys.mapM f = .ok vs ∧ zs = us ++ vs := by
  rw [List.mapM_append] at h
  obtain ⟨us,first,h⟩ := CoreLink.bind_ok.mp h
  obtain ⟨vs,rest,h⟩ := CoreLink.bind_ok.mp h
  cases h
  exact ⟨us,vs,first,rest,rfl⟩

theorem tree_append {xs ys : List Row} (apart : ∀ x ∈ xs, ∀ y ∈ ys, joined x y = false)
    {ts : List (Sequence.Tree Given)} (h : tree (xs ++ ys) = .ok ts) :
    ∃ us vs, tree xs = .ok us ∧ tree ys = .ok vs ∧ ts = us ++ vs := by
  unfold tree at h ⊢
  rw [List.splitBy_append (fun x hx y hy => ?_)] at h
  · obtain ⟨w,all,h⟩ := CoreLink.bind_ok.mp h
    cases h
    obtain ⟨us,vs,first,rest,rfl⟩ := mapM_append all
    exact ⟨us.flatten,vs.flatten,by rw [first]; rfl,by rw [rest]; rfl,by simp⟩
  · exact apart _ (List.mem_of_getLast? hx) _ (List.mem_of_mem_head? hy)

theorem tree_join {xs ys : List Row} (apart : ∀ x ∈ xs, ∀ y ∈ ys, joined x y = false)
    {us vs : List (Sequence.Tree Given)} (h : tree xs = .ok us) (k : tree ys = .ok vs) : tree (xs ++ ys) = .ok (us ++ vs) := by
  unfold tree at h k ⊢
  rw [List.splitBy_append (fun x hx y hy => apart _ (List.mem_of_getLast? hx) _ (List.mem_of_mem_head? hy)),List.mapM_append]
  obtain ⟨u,first,h⟩ := CoreLink.bind_ok.mp h
  obtain ⟨v,rest,k⟩ := CoreLink.bind_ok.mp k
  cases h
  cases k
  rw [first,rest]
  simp [Bind.bind,Except.bind,pure,Except.pure]

/-- The files between each `--start-lib` and `--end-lib` fit into an archive. -/
def Joint (files : Files) (xs : List Argument) : Prop :=
  ∀ ys, .lib ys ∈ xs → ∀ ms : List (String × ByteArray), (ScriptSource.filesOf ys).map Prod.fst = ms.map Prod.fst →
    (∀ m ∈ ms, files.read m.1 = some m.2) → ∃ a, LinkEdit.Archives.collect ms = .ok a

theorem numbered {k : Nat} {is : List bald_args_common.Input} {es : List Entry} (h : List.Forall₂ (Is k) is es) :
    ∀ i ∈ is, i.group.val = k := by
  induction h with
  | nil => simp
  | cons one _ ih => exact List.forall_mem_cons.mpr ⟨one.group,ih⟩

/-- One bracket of the reference's list and its part of Bald's. -/
theorem same_bracket (S : Search files dirs) {k : Nat} (pos : 0 < k) {a : Argument} (solid : Solid a) (list : ∀ p f, a ≠ .file p f)
    {is : List bald_args_common.Input} (each : List.Forall₂ (Is k) is (entries false a))
    (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i) {s s' : ScriptSource.State} (u : Usually dirs s) {xs : List Argument}
    (h : (s.expand false a : Snapshot _).run files = .ok (s',xs)) (flat : ∀ ys, .group ys ∈ xs → ∀ zs, .group zs ∉ ys) :
    Same s s' ∧ ∃ gs, List.Forall₂ (Opened S) is gs ∧ is ≠ [] ∧
      (Joint files xs → ∃ ts, tree (is.zip gs) = .ok ts) ∧ ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) xs ts := by
  have block (l : Bool) (ps : List (String × Flags)) (some_ : ps ≠ []) {gs : List Got}
      (each : List.Forall₂ (Is k) is (ps.map fun x => (x.1,x.2,l))) (os : List.Forall₂ (Opened S) is gs) :
      ∃ x rows, is.zip gs = x::rows ∧ number x ≠ 0 ∧ x.1.lazy = l ∧ tree (x::rows) = bracket (x::rows) := by
    have all : ∀ x ∈ is.zip gs, number x = k := by
      intro x m
      exact numbered each _ (List.of_mem_zip m).1
    cases ps with
    | nil => exact (some_ rfl).elim
    | cons p ps =>
    cases each with
    | @cons i _ is _ one more =>
    cases os with
    | @cons _ g _ gs o os =>
    refine ⟨(i,g),is.zip gs,rfl,by rw [all _ (by simp)]; omega,one.lib,?_⟩
    unfold tree
    rw [List.splitBy_of_isChain (by simp)]
    · simp only [List.mapM_cons,List.mapM_nil]
      cases bracket ((i,g)::is.zip gs) <;> simp [Bind.bind,Except.bind,pure,Except.pure]
    · refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun a ma b mb => ?_)
      simp only [joined,all a ma,all b mb]
      simp
      omega
  cases solid with
  | file p f => exact (list p f rfl).elim
  | @lib ps some_ =>
    have shape : entries false (.lib (ps.map fun x => .file x.1 x.2)) = ps.map fun x => (x.1,x.2,true) := by
      simp only [entries]
      clear * -
      induction ps <;> simp_all [entriesOf,entries]
    rw [shape] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,ys⟩,inner,h⟩ := run_bind h
    cases h
    obtain ⟨same,gs,os,es⟩ := expand_files S each usual readable u inner
    obtain ⟨x,rows,z,n,l,t⟩ := block true ps some_ each os
    have names := es.names
    have read := es.read
    refine ⟨same,gs,os,by rintro rfl; simp at z,fun joint => ?_,fun ts ok => ?_⟩
    · obtain ⟨a,joint⟩ := joint _ (by simp) _ names read
      rw [z] at joint ⊢
      refine ⟨[.leaf ⟨"",false,a⟩],?_⟩
      rw [t]
      simp only [bracket,n,l,↓reduceIte,joint]
      rfl
    rw [z] at ok names read
    rw [t] at ok
    simp only [bracket,n,l,↓reduceIte] at ok
    obtain ⟨a,joint,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    exact .cons (.lib names read joint) .nil
  | @group ys some_ solid apart =>
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    have files_ : ∀ y ∈ ys, ∃ p f, y = .file p f := by
      intro y my
      cases y with
      | file p f => exact ⟨p,f,rfl⟩
      | lib => exact (apart _ my).elim
      | group =>
        obtain ⟨us,mu⟩ := expand_nested my inner
        exact (flat zs (by simp) us mu).elim
    obtain ⟨ps,rfl⟩ : ∃ ps : List (String × Flags), ys = ps.map fun x => .file x.1 x.2 := by
      clear * - files_
      induction ys with
      | nil => exact ⟨[],rfl⟩
      | cons y ys ih =>
        obtain ⟨p,f,rfl⟩ := files_ y (by simp)
        obtain ⟨ps,rfl⟩ := ih fun y m => files_ y (by simp [m])
        exact ⟨(p,f)::ps,rfl⟩
    have shape : entries false (.group (ps.map fun x => .file x.1 x.2)) = ps.map fun x => (x.1,x.2,false) := by
      simp only [entries]
      clear * -
      induction ps <;> simp_all [entriesOf,entries]
    rw [shape] at each
    obtain ⟨same,gs,os,es⟩ := expand_files S each usual readable u inner
    obtain ⟨x,rows,z,n,l,t⟩ := block false ps (by simpa using some_) each os
    refine ⟨same,gs,os,by rintro rfl; simp at z,fun _ => ?_,fun ts ok => ?_⟩
    · rw [z,t]
      simp only [bracket,n,l,↓reduceIte,Bool.false_eq_true]
      exact ⟨_,rfl⟩
    have leaves := es.leaves (flat zs (by simp))
    rw [z] at ok leaves
    rw [t] at ok
    simp only [bracket,n,l,↓reduceIte,Bool.false_eq_true] at ok
    cases ok
    exact .cons (.group leaves) .nil

/-! ## The whole command -/

/-- The reference reads these items one after the other. -/
def Loads (files : Files) : ScriptSource.State → List Item → ScriptSource.State → Prop
  | s,[],t => t = s
  | s,item::js,t => ∃ a m, item = .input a ∧ (s.add a false : Snapshot _).run files = .ok m ∧ Loads files m js t

theorem Loads.split {js ks : List Item} {s t : ScriptSource.State} (h : Loads files s (js ++ ks) t) :
    ∃ m, Loads files s js m ∧ Loads files m ks t := by
  induction js generalizing s with
  | nil => exact ⟨s,rfl,h⟩
  | cons j js ih =>
    obtain ⟨a,m,e,one,more⟩ := h
    obtain ⟨n,x,y⟩ := ih more
    exact ⟨n,⟨a,m,e,one,x⟩,y⟩

theorem read_loads {js : List Item} (inputs : ∀ j ∈ js, ∃ a, j = .input a) {root : String} {t : ScriptSource.State}
    {script : Option String} (h : (ScriptSource.read .x86 dirs root js : Snapshot _).run files = .ok (t,script)) :
    Loads files {dirs,sysroot := root} js t := by
  unfold ScriptSource.read at h
  obtain ⟨⟨s,src⟩,loop,last⟩ := run_bind h
  cases last
  clear h
  generalize ({dirs,sysroot := root} : ScriptSource.State) = start at loop ⊢
  generalize (#[] : _root_.Array String) = acc at loop
  induction js generalizing start acc with
  | nil => cases loop; rfl
  | cons j js ih =>
    obtain ⟨a,rfl⟩ := inputs j (by simp)
    rw [List.forIn_cons] at loop
    obtain ⟨x,one,more⟩ := run_bind loop
    obtain ⟨m,first,made⟩ := run_bind one
    cases made
    exact ⟨a,m,rfl,first,ih (fun j m => inputs j (by simp [m])) _ _ more⟩

theorem add_run {s t : ScriptSource.State} {a : Argument} (h : (s.add a false : Snapshot _).run files = .ok t) :
    ∃ m xs, (s.expand false a : Snapshot _).run files = .ok (m,xs) ∧ t = {m with inputs := m.inputs ++ xs.toArray} := by
  unfold ScriptSource.State.add at h
  obtain ⟨⟨m,xs⟩,one,h⟩ := run_bind h
  cases h
  exact ⟨m,xs,one,rfl⟩

theorem closed_inputs {js : List Item} {is : List bald_args_common.Input} {n : Nat} (h : Closed js is n) :
    (∀ j ∈ js, ∃ a, j = .input a) ∧ ∀ i ∈ is, i.group.val ≤ n := by
  induction h with
  | nil => simp
  | file _ i ih =>
    refine ⟨fun j m => ?_,fun x m => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.1 j m
      · exact ⟨_,List.mem_singleton.mp m⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.2 x m
      · rw [List.mem_singleton.mp m,i.group]
        omega
  | bracket _ lt _ _ each ih =>
    refine ⟨fun j m => ?_,fun x m => ?_⟩
    · rcases List.mem_append.mp m with m | m
      · exact ih.1 j m
      · exact ⟨_,List.mem_singleton.mp m⟩
    · rcases List.mem_append.mp m with m | m
      · exact (ih.2 x m).trans lt.le
      · exact (numbered each x m).le

theorem forall_split {α β : Type} {r : α → β → Prop} {xs : List α} {ys zs : List β} (h : List.Forall₂ r xs (ys ++ zs)) :
    ∃ us vs, List.Forall₂ r us ys ∧ List.Forall₂ r vs zs ∧ xs = us ++ vs := by
  induction ys generalizing xs with
  | nil => exact ⟨[],xs,.nil,h,rfl⟩
  | cons y ys ih =>
    cases h with
    | @cons x _ _ _ one more =>
      obtain ⟨us,vs,a,b,rfl⟩ := ih more
      exact ⟨x::us,vs,.cons one a,b,rfl⟩

mutual
/-- Readable scripts do not change the search directories. -/
theorem expand_same (S : Search files dirs) {k : Nat} {l : Bool} (a : Argument) {is : List bald_args_common.Input}
    (each : List.Forall₂ (Is k) is (entries l a)) (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i)
    {s t : ScriptSource.State} (u : Usually dirs s) {xs : List Argument}
    (h : (s.expand false a : Snapshot _).run files = .ok (t,xs)) : Same s t := by
  cases a with
  | file p f =>
    simp only [entries] at each
    cases each with
    | cons one _ => exact (expand_input S one (usual _ (by simp)) (readable _ (by simp)) u h).1
  | group ys =>
    simp only [entries] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    exact expandAll_same S ys each usual readable u inner
  | lib ys =>
    simp only [entries] at each
    simp only [ScriptSource.State.expand] at h
    obtain ⟨⟨m,zs⟩,inner,h⟩ := run_bind h
    cases h
    exact expandAll_same S ys each usual readable u inner
theorem expandAll_same (S : Search files dirs) {k : Nat} {l : Bool} (ys : List Argument) {is : List bald_args_common.Input}
    (each : List.Forall₂ (Is k) is (entriesOf l ys)) (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i)
    {s t : ScriptSource.State} (u : Usually dirs s) {xs : List Argument}
    (h : (s.expandAll false ys : Snapshot _).run files = .ok (t,xs)) : Same s t := by
  cases ys with
  | nil =>
    simp only [ScriptSource.State.expandAll] at h
    cases h
    exact Same.refl _
  | cons a ys =>
    simp only [entriesOf] at each
    obtain ⟨us,vs,first,more,rfl⟩ := forall_split each
    simp only [ScriptSource.State.expandAll] at h
    obtain ⟨⟨m,xs⟩,one,h⟩ := run_bind h
    obtain ⟨⟨m',zs⟩,rest,h⟩ := run_bind h
    cases h
    have same := expand_same S a first (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) u one
    exact Same.trans same (expandAll_same S ys more (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m]))
      (u.same same) rest)
end

/-- These items are added to the state, and nothing else changes that matters later. -/
def Grown (s : ScriptSource.State) (xs : List Argument) (t : ScriptSource.State) : Prop :=
  t.dirs = s.dirs ∧ t.sysroot = s.sysroot ∧ t.inputs = s.inputs ++ xs.toArray ∧ t.startup = s.startup ∧
    t.wanted = s.wanted

theorem _root_.CommandFiles.Usually.grown {s t : ScriptSource.State} {xs : List Argument} (h : Usually dirs s) (grown : Grown s xs t) :
    Usually dirs t := ⟨grown.1.trans h.dirs,grown.2.1.trans h.root,grown.2.2.2.2.trans h.wanted⟩

theorem Grown.add {s m n : ScriptSource.State} {xs ys : List Argument} (h : Grown s xs m) (same : Same m n) :
    Grown s (xs ++ ys) {n with inputs := n.inputs ++ ys.toArray} :=
  ⟨same.1.trans h.1,same.2.1.trans h.2.1,by simp [same.2.2.1,h.2.2.1],same.2.2.2.1.trans h.2.2.2.1,same.2.2.2.2.trans h.2.2.2.2⟩

theorem loads_grown (S : Search files dirs) {js : List Item} {is : List bald_args_common.Input} {n : Nat} (closed : Closed js is n)
    (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i) {s t : ScriptSource.State} (u : Usually dirs s)
    (h : Loads files s js t) : ∃ xs : List Argument, Grown s xs t := by
  induction closed generalizing t with
  | nil => cases h; exact ⟨[],rfl,rfl,by simp,rfl,rfl⟩
  | file _ one ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨xs,grown⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) before
    exact ⟨xs ++ ys,grown.add (expand_input S one (usual _ (by simp)) (readable _ (by simp)) (u.grown grown) ran).1⟩
  | bracket _ _ _ _ each ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨xs,grown⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) before
    exact ⟨xs ++ ys,grown.add (expand_same S _ each (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m]))
      (u.grown grown) ran)⟩

/-- **Bald's tree is the reference's**, if there are no nested groups. -/
theorem loads (S : Search files dirs) {js : List Item} {is : List bald_args_common.Input} {n : Nat} (closed : Closed js is n)
    (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i) {s t : ScriptSource.State} (u : Usually dirs s)
    (h : Loads files s js t) (flat : ∀ ys, .group ys ∈ t.inputs.toList → ∀ zs, .group zs ∉ ys) :
    ∃ gs xs, List.Forall₂ (Opened S) is gs ∧ Grown s xs t ∧ (Joint files xs → ∃ ts, tree (is.zip gs) = .ok ts) ∧
      ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) xs ts := by
  induction closed generalizing t with
  | nil =>
    cases h
    refine ⟨[],[],.nil,⟨rfl,rfl,by simp,rfl,rfl⟩,fun _ => ⟨_,rfl⟩,fun ts ok => ?_⟩
    cases ok
    exact .nil
  | @file js is n p f i closed one ih =>
    obtain ⟨m,before,a,m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨zs,shape⟩ := loads_grown S closed (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) u before
    obtain ⟨same,g,o,entered⟩ := expand_input S one (usual i (by simp)) (readable i (by simp)) (u.grown shape) ran
    obtain ⟨gs,xs,os,grown,exists_,rest⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) before
      (fun ys m => flat ys (by simp only [same.2.2.1]; simp at m ⊢; tauto))
    have apart : ∀ x ∈ is.zip gs, ∀ y ∈ [i].zip [g], joined x y = false := fun x _ y my => by
      have : number y = 0 := by rw [List.mem_singleton.mp my]; exact one.group
      simp only [joined,this]
      by_cases z : number x = 0 <;> simp [z]
    have this : tree [(i,g)] = .ok (g.trees i.whole_archive) := by
      simp [tree,List.splitBy,List.splitBy.loop,bracket,number,one.group,Bind.bind,Except.bind,pure,Except.pure]
    refine ⟨gs ++ [g],xs ++ ys,List.rel_append os (.cons o .nil),grown.add same,fun joint => ?_,fun ts ok => ?_⟩
    · obtain ⟨us,ok⟩ := exists_ fun ys m => joint ys (by simp [m])
      rw [List.zip_append os.length_eq]
      exact ⟨_,tree_join apart ok this⟩
    rw [List.zip_append os.length_eq] at ok
    obtain ⟨us,vs,ok1,ok2,rfl⟩ := tree_append apart ok
    refine List.rel_append (rest _ ok1) ?_
    rw [List.zip_cons_cons,List.zip_nil_right,this] at ok2
    cases ok2
    exact entered.trees
  | @bracket js is n a new k closed lt list solid each ih =>
    obtain ⟨m,before,a',m',e,added,rfl⟩ := h.split
    cases e
    obtain ⟨m2,ys,ran,rfl⟩ := add_run added
    obtain ⟨zs,shape⟩ := loads_grown S closed (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) u before
    obtain ⟨same,hs,oh,_,single,made⟩ := same_bracket S (by omega) solid list each (fun i m => usual i (by simp [m]))
      (fun i m => readable i (by simp [m])) (u.grown shape) ran (fun ys m => flat ys (by simp [m]))
    obtain ⟨gs,xs,os,grown,exists_,rest⟩ := ih (fun i m => usual i (by simp [m])) (fun i m => readable i (by simp [m])) before
      (fun ys m => flat ys (by simp only [same.2.2.1]; simp at m ⊢; tauto))
    have apart : ∀ x ∈ is.zip gs, ∀ y ∈ new.zip hs, joined x y = false := fun x mx y my => by
      have low : number x ≤ n := (closed_inputs closed).2 _ (List.of_mem_zip mx).1
      have high : number y = k := numbered each _ (List.of_mem_zip my).1
      have : number x ≠ number y := by omega
      simp [joined,this]
    refine ⟨gs ++ hs,xs ++ ys,List.rel_append os oh,grown.add same,fun joint => ?_,fun ts ok => ?_⟩
    · obtain ⟨us,ok1⟩ := exists_ fun ys m => joint ys (by simp [m])
      obtain ⟨vs,ok2⟩ := single fun ys m => joint ys (by simp [m])
      rw [List.zip_append os.length_eq]
      exact ⟨_,tree_join apart ok1 ok2⟩
    rw [List.zip_append os.length_eq] at ok
    obtain ⟨us,vs,ok1,ok2,rfl⟩ := tree_append apart ok
    exact List.rel_append (rest _ ok1) (made _ ok2)

/-- The files of one command. Bald searches the same directories (`S`), finds files for every
input, and the groups that it makes from the numbers are the reference's. -/
theorem opens {j : Job} (S : Search files j.searchDirs) (root : j.sysroot = "") (wanted : j.wanted = .x86) {is : List bald_args_common.Input} {n : Nat}
    (closed : Closed j.inputs is n)
    (usual : ∀ i ∈ is, Usual i) (readable : ∀ i ∈ is, Readable S i) {src : ScriptSource.State} {script : Option String}
    (read : (j.read : Snapshot _).run files = .ok (src,script)) (flat : Equivalence.Flat src.files) :
    ∃ gs, List.Forall₂ (Opened S) is gs ∧ (Joint files src.files → ∃ ts, tree (is.zip gs) = .ok ts) ∧
      ∀ ts, tree (is.zip gs) = .ok ts → List.Forall₂ (Opens files) src.files ts := by
  unfold Job.read at read
  rw [wanted] at read
  obtain ⟨⟨t,text⟩,first,rest⟩ := run_bind read
  have same : src.files = t.files := by
    dsimp only at rest
    split at rest
    · split at rest
      · cases rest
        rfl
      · obtain ⟨_,bad,_⟩ := run_bind rest
        cases bad
    · cases rest
      rfl
  rw [same] at flat ⊢
  have steps := read_loads (closed_inputs closed).1 first
  obtain ⟨zs,shape⟩ := loads_grown S closed usual readable ⟨rfl,root,rfl⟩ steps
  have list : t.files = t.inputs.toList := by
    have : t.startup = none := shape.2.2.2.1
    simp [ScriptSource.State.files,this]
  rw [list] at flat ⊢
  obtain ⟨gs,xs,os,shape,exists_,made⟩ := loads S closed usual readable ⟨rfl,root,rfl⟩ steps flat
  have list : t.inputs.toList = xs := by rw [shape.2.2.1]; simp
  rw [list]
  exact ⟨gs,os,exists_,made⟩

/-- **Stage 90 for covered lines.** `options` says what `b'` holds. Bald opens the files of each input, also
through library scripts that its small reader accepts, and the tree of these files is what the claim `Arguments` asks for. -/
theorem opened_arguments {σ : Type} [bald_args.Foreign σ] {args raw words : List String}
    (expanded : (CoreLink.Command.expand .gnu 16 args : Snapshot _).run files = .ok raw)
    (spelled : CommandSpelled.Spelled raw words) {rust : Slice Str} (texts : List.Forall₂ Text rust.val raw) {s : Command.State}
    (accepted : (interpret args : Snapshot Command.State).run files = .ok s) (short : words.length ≤ U32.max)
    {s₀ : bald_args_state.ParseState (σ := σ)} {w₀} (start : BaldStageCommand.First s₀ w₀)
    {src : ScriptSource.State} {script : Option String} (read : (s.job.read : Snapshot _).run files = .ok (src,script))
    (flat : Equivalence.Flat src.files) :
    ∃ b', BaldStageCommand.ReadAll rust s₀ w₀ b' ∧ List.Forall₂ CommandOptions.Path b'.input.lib_dirs.val s.job.dirs ∧
      s.job.searchDirs = BaldStageCommand.searched b' s.job.dirs ∧ ∀ S : Search files s.job.searchDirs, let is := b'.input.inputs.val
      BaldStageCommand.root b' = "" → BaldStageCommand.wanted b' = .x86 → (∀ i ∈ is, Usual i) → (∀ i ∈ is, Readable S i) → (∃ gs, List.Forall₂ (Opened S) is gs ∧
          (Joint files src.files → ∃ ts, tree (is.zip gs) = .ok ts)) ∧
        ∀ gs ts, List.Forall₂ (Opened S) is gs → tree (is.zip gs) = .ok ts →
          BaldStage.Arguments files args (BaldStageCommand.settings b' args) ts := by
  obtain ⟨b',last,run,same,items,places,_,root,searched,wanted⟩ := BaldStageCommand.options expanded spelled texts accepted short start
  obtain ⟨done,rest,n,e,closed,none_,_⟩ := items
  cases none_
  rw [List.append_nil] at e
  refine ⟨b',run,places,searched,fun S none_ x86 usual readable => ?_⟩
  rw [e] at usual readable ⊢
  obtain ⟨gs,os,exists_,made⟩ := opens S (root.trans none_) (wanted.trans x86) closed usual readable read flat
  refine ⟨⟨gs,os,exists_⟩,fun hs ts theirs ok => ⟨s,src,script,accepted,read,same,?_⟩⟩
  rw [all_unique theirs os usual] at ok
  exact made ts ok

#print axioms same_bracket
#print axioms opens
#print axioms opened_arguments
end CommandOpens
