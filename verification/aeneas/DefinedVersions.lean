import LoopRounds
import MapRun
import OwnVersions

/-! The versions that a file defines, for a whole link: those of its version script and those that only `.symver` names. -/
open Aeneas Aeneas.Std Result
open bald_layout_dyn_strings
open bald_input_types (GlobalId)
open bald_layout_types (VerDef)
open PartialLoop (Gives)
open MapLooks (look)
open NumberedVersions (passed failed)
open VersionText (names_plain)
open OwnVersions (Known Keeps Belongs Reads Stands)
open core.iter.traits.iterator
namespace DefinedVersions
variable {σ : Type} [Foreign σ]

theorem just {α : Type} {x y : α} (h : ok x = ok y) : x = y := by simpa using h

abbrev Text := Slice Std.U8
abbrev Versions := std.collections.hash.map.HashMap GlobalId (alloc.vec.Vec Std.U8 × Bool)

/-- The name of a node of a version script. -/
def nameOf (node : bald_version_script.VersionNode (σ := σ)) : Option Text := node.«name».map fun n => alloc.vec.Vec.deref n

/-- The first record is that of the file. -/
def Headed (has : own.Own Text) (table : List Std.U8) (base : Text) : Prop := ∃ d, has.records.val.head? = some d ∧ Reads table d base ∧ d.flags = 1#u16

/-- `rev` gives the items of a slice from the last to the first. -/
theorem reversed {T : Type} : ∀ (l : List T) (s : Slice T), s.val = l.reverse →
    (IteratorRev (core.slice.iter.Iter.Insts.CoreIterTraitsDouble_endedDoubleEndedIteratorSharedT T)).Yields ⟨⟨s,0⟩⟩ l
  | [], s, is => by
    refine .nil (t := ⟨⟨s,0⟩⟩) ?_
    change core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,core.slice.iter.IteratorSliceIter.next_back,is]
  | x :: l, s, is => by
    obtain ⟨⟨o,it⟩,run,o_,s_,i_⟩ := Straight.result (core.slice.iter.IteratorSliceIter.next_back.spec ⟨s,0⟩ (by simp [is]))
    dsimp only at o_ s_ i_
    obtain ⟨s',i'⟩ := it
    dsimp only at s_ i_
    subst i_
    refine .cons (t := ⟨⟨s',0⟩⟩) ?_ (reversed l s' (by rw [s_,is]; simp))
    change core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next _ _ = _
    simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,run,bind_ok]
    rw [o_,is]; simp

theorem nodes_of {script : bald_version_script.VersionScript (σ := σ)} {nodes} (ran : bald_version_script.VersionScript.impl.nodes script = ok nodes) :
    nodes = alloc.vec.Vec.deref script.nodes := by
  simpa [bald_version_script.VersionScript.impl.nodes,alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref] using ran.symm

/-- Parents change no name and no number. -/
theorem nodes_described (script : bald_version_script.VersionScript (σ := σ)) (numbers : Slice Std.U16) {has : own.Own Text} {table : List Std.U8} {base : Text}
    (known : Known id has table) (headed : Headed has table base)
    (above : ∀ (i : Nat) n v, script.nodes.val[i]? = some n → (nameOf n).isSome → numbers.val[i]? = some v → 1 < v.val) :
    Gives (versions.describe_nodes has script numbers) fun r => Known id r table ∧ Keeps has r table table ∧ Headed r table base ∧ r.numbers = has.numbers := by
  unfold versions.describe_nodes
  refine Gives.step fun nodes nodes_ => ?_
  obtain rfl := nodes_of nodes_
  refine Gives.step fun it iter => Gives.step fun e numerate => Gives.step fun ⟨v,hm⟩ ran => Gives.ret ?_
  obtain rfl : (⟨alloc.vec.Vec.deref script.nodes,0⟩ : core.slice.iter.Iter _) = it := by simpa [core.slice.Slice.iter] using iter
  obtain rfl : (⟨⟨alloc.vec.Vec.deref script.nodes,0⟩,0#usize⟩ : core.iter.adapters.enumerate.Enumerate _) = e := by
    simpa [Iterator.enumerate.trait_default,Iterator.enumerate.default] using numerate
  have deref_ : (alloc.vec.Vec.deref script.nodes).val = script.nodes.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  unfold versions.describe_nodes_loop at ran
  refine Gives.loops (fun x => x.1.iter.slice = alloc.vec.Vec.deref script.nodes ∧ x.1.count.val = x.1.iter.i ∧
      Known id (⟨x.2.1,x.2.2⟩ : own.Own Text) table ∧ Keeps has ⟨x.2.1,x.2.2⟩ table table ∧ Headed ⟨x.2.1,x.2.2⟩ table base ∧ x.2.2 = has.numbers)
    (post := fun x => Known id (⟨x.1,x.2⟩ : own.Own Text) table ∧ Keeps has ⟨x.1,x.2⟩ table table ∧ Headed ⟨x.1,x.2⟩ table base ∧ x.2 = has.numbers) ?_
    ⟨rfl,rfl,known,.same _ _,headed,rfl⟩ _ ran
  rintro ⟨it,v,hm⟩ ⟨same,count,known',keeps,headed',kept⟩
  dsimp only at same count known' keeps headed' kept ⊢
  unfold versions.describe_nodes_loop.body
  refine Gives.step fun ⟨o,next⟩ got => ?_
  rcases MapRun.enumerated got with ⟨rfl,_⟩ | ⟨node,rfl,at_,next_,count'⟩
  · exact Gives.ret ⟨known',keeps,headed',kept⟩
  rw [same,deref_] at at_
  have same' : next.iter.slice = alloc.vec.Vec.deref script.nodes ∧ next.count.val = next.iter.i := by
    rw [next_]; exact ⟨same,by rw [count',count]⟩
  cases named : node.«name» with
  | none =>
    change Gives (if node.«name».isSome = true then _ else _) _
    rw [ite_eq_right (by simp [named])]
    exact Gives.ret ⟨same'.1,same'.2,known',keeps,headed',kept⟩
  | some n =>
    change Gives (if node.«name».isSome = true then _ else _) _
    rw [ite_eq_left (by simp [named])]
    refine Gives.step fun b _ => Gives.step fun parents _ => Gives.step fun number read => Gives.step fun it1 iter =>
      Gives.step fun it2 rev => Gives.step fun it3 mapped => Gives.step fun own' ran => Gives.ret ?_
    obtain rfl : (⟨parents,0⟩ : core.slice.iter.Iter _) = it1 := by simpa [core.slice.Slice.iter] using iter
    obtain rfl : (⟨⟨parents,0⟩⟩ : core.iter.adapters.rev.Rev _) = it2 := by simpa [Iterator.rev.trait_default,Iterator.rev.default] using rev
    obtain rfl : (⟨⟨⟨parents,0⟩⟩,()⟩ : core.iter.adapters.map.Map _ _) = it3 := by simpa [Iterator.map.default] using mapped
    have big := above _ _ number at_ (by simp [nameOf,named]) (by rw [← count]; exact MapRun.index_got read)
    obtain ⟨known'',keeps',kept',d,at_d,offsets,records_,-⟩ := OwnVersions.described names_plain _ _ _
      ((reversed parents.val.reverse parents (by simp)).map _ () (fun n => alloc.vec.Vec.deref n) fun x _ => by
        change (do let v ← ok x; let s ← ok (alloc.vec.Vec.deref v); ok (s,())) = _
        simp) known' number (by omega) _ ran
    refine ⟨same'.1,same'.2,known'',keeps.trans keeps',?_,kept'.trans kept⟩
    obtain ⟨d0,at_0,reads,flags_⟩ := headed'
    refine ⟨d0,?_,reads,flags_⟩
    change own'.records.val.head? = _
    rw [records_]
    dsimp only at at_0 ⊢
    cases h : v.val with
    | nil => rw [h] at at_0; cases at_0
    | cons a l =>
      rw [h] at at_0
      obtain ⟨k,hk⟩ : ∃ k, number.val - 1 = k + 1 := ⟨number.val - 2,by omega⟩
      rw [hk]; exact at_0

/-- What `.symver` binds. -/
def Bound (records : List VerDef) (table : List Std.U8) (text : alloc.vec.Vec Std.U8) (default : Bool) (v : Std.U16) : Prop :=
  if text.val = [] then default = false ∧ v = 32769#u16
  else ∃ n, Belongs records table n (alloc.vec.Vec.deref text) ∧ v = if default then n else n ||| 32768#u16

/-- The script or `.symver` defines this version. -/
def Named (script : Option (bald_version_script.VersionScript (σ := σ))) (explicit : Versions) (undeclared : Bool) (text : Text) : Prop :=
  (∃ s n, script = some s ∧ n ∈ s.nodes.val ∧ nameOf n = some text) ∨
    undeclared = true ∧ ∃ p ∈ explicit.entries, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = text

/-- What a link's own versions are. -/
structure Defined (script : Option (bald_version_script.VersionScript (σ := σ))) (base : Text) (explicit : Versions) (undeclared : Bool) (table : List Std.U8)
    (out : versions.Definitions) : Prop where
  /-- Records are numbered in order, and leave a bit of the numbers free. -/
  numbered : ∀ (i : Nat) d, out.records.val[i]? = some d → d.ndx.val = i + 1
  few : out.records.val.length < 2^15
  /-- The first record is that of the file. -/
  file : out.records.val ≠ [] → ∃ d, out.records.val.head? = some d ∧ Reads table d base ∧ d.flags = 1#u16
  /-- All other records are of versions that the script or `.symver` names. -/
  others : ∀ (i : Nat) d, out.records.val[i+1]? = some d → d.flags = 0#u16 ∧ ∃ text, Reads table d text ∧ Named script explicit undeclared text
  /-- A node of the script leads to the record with its name. One without a name leads to that of the default node, or to the file. -/
  nodes : ∀ s, script = some s → out.node_versions.val.length = s.nodes.val.length ∧
    ∀ (i : Nat) n v, s.nodes.val[i]? = some n → out.node_versions.val[i]? = some v → Stands out.records.val table id s.default_node (out.node_versions.val.take i) (nameOf n) v
  /-- Without a script there are no nodes. -/
  bare : script = none → out.node_versions.val = []
  /-- A symbol that `.symver` binds leads to the record with the name of its version. The symbol `foo@` has the version of the file, and is hidden. -/
  explicit_ : ∀ g v, look out.explicit_versions g = some v → ∃ text default, (g,(text,default)) ∈ explicit.entries ∧ Bound out.records.val table text default v
  /-- If undeclared versions are defined, every name gets a record. -/
  all : undeclared = true → ∀ g text default, (g,(text,default)) ∈ explicit.entries → text.val ≠ [] → (look out.explicit_versions g).isSome

theorem any_named (script : bald_version_script.VersionScript (σ := σ)) :
    Gives (bald_version_script.VersionScript.has_named_version script) fun b => b = script.nodes.val.any fun n => (nameOf n).isSome := by
  have deref_ : (alloc.vec.Vec.deref script.nodes).val = script.nodes.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  unfold bald_version_script.VersionScript.has_named_version
  obtain ⟨i,run,-⟩ := (show (IteratorSliceIter _).Yields ⟨alloc.vec.Vec.deref script.nodes,0⟩ script.nodes.val by
      simpa [deref_] using Iterator.Yields.ofSlice (alloc.vec.Vec.deref script.nodes) 0).any
    bald_version_script.VersionScript.has_named_version.closure.Insts.CoreOpsFunctionFnMutTupleShared1VersionNodeBool () (fun n => (nameOf n).isSome) (fun n _ => by
      simp [bald_version_script.VersionScript.has_named_version.closure.Insts.CoreOpsFunctionFnMutTupleShared1VersionNodeBool.call_mut,nameOf])
  refine Gives.step fun v arc => Gives.step fun it iter => Gives.step fun ⟨b,rest⟩ ran => Gives.ret ?_
  obtain rfl : script.nodes = v := by simpa [alloc.rcs.arc.Arc.Insts.CoreOpsDerefDeref.deref] using arc
  obtain rfl : (⟨alloc.vec.Vec.deref script.nodes,0⟩ : core.slice.iter.Iter _) = it := by simpa [core.slice.Slice.iter] using iter
  have := run.symm.trans ran
  exact (Prod.mk.inj (just this)).1.symm

/-- The nodes of the script. -/
theorem scripted (table : alloc.vec.Vec Std.U8) (script : bald_version_script.VersionScript (σ := σ)) (base : Str) (text : Text)
    (spelled : core.str.Str.as_bytes base = ok text) (has : own.Own Text) (empty : has = ⟨alloc.vec.Vec.new _,⟨[]⟩⟩) :
    Gives (versions.define_nodes table script base has) fun r => ∀ nodes, r.1 = .Ok nodes → Known id r.2.1 r.2.2.val ∧ table.val <+: r.2.2.val ∧
      (r.2.1.records.val ≠ [] → Headed r.2.1 r.2.2.val text) ∧ nodes.val.length = script.nodes.val.length ∧
      (∀ (i : Nat) n v, script.nodes.val[i]? = some n → nodes.val[i]? = some v → Stands r.2.1.records.val r.2.2.val id script.default_node (nodes.val.take i) (nameOf n) v) ∧
      ∀ m, (look r.2.1.numbers m).isSome → ∃ n ∈ script.nodes.val, nameOf n = some m := by
  have deref_ : (alloc.vec.Vec.deref script.nodes).val = script.nodes.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  have known : Known (bytes := id) has table.val := by
    subst empty
    exact ⟨fun i d h => by simp at h,fun n v h => by simp [look] at h,by simp,fun i d h => by simp at h⟩
  have unnamed : has.records.val = [] ∧ ∀ m, look has.numbers m = none := by subst empty; exact ⟨rfl,fun _ => rfl⟩
  unfold versions.define_nodes
  refine Gives.step fun b test => ?_
  have test := any_named _ _ test
  cases b with
  | false =>
    refine Gives.step fun nodes nodes_ => Gives.step fun v fill => Gives.ret fun nodes' eq => ?_
    obtain rfl := nodes_of nodes_
    obtain rfl : v = nodes' := by simpa using eq
    obtain ⟨v',run,is,-⟩ := Straight.result (alloc.vec.from_elem_global_spec core.clone.CloneU16 bald_elf_types.VER_NDX_GLOBAL (Slice.len (alloc.vec.Vec.deref script.nodes)) rfl)
    obtain rfl := just (run.symm.trans fill)
    have is : v'.val = List.replicate script.nodes.val.length 1#u16 := by rw [is]; simp [deref_,bald_elf_types.VER_NDX_GLOBAL]
    have none_ : ∀ n ∈ script.nodes.val, nameOf n = none := by
      intro n h
      have := List.any_eq_false.1 test.symm n h
      simpa using this
    refine ⟨known,List.prefix_rfl,fun some_ => absurd (by subst empty; rfl) some_,by rw [is]; simp,fun i n v at_n at_v => ?_,fun m h => (by dsimp only at h; rw [unnamed.2 m] at h; cases h)⟩
    rw [none_ n (List.mem_of_getElem? at_n)]
    have one : ∀ w ∈ v'.val, w = 1#u16 := fun w h => by rw [is] at h; exact List.eq_of_mem_replicate h
    change v = _
    rw [one v (List.mem_of_getElem? at_v)]
    cases script.default_node with
    | none => rfl
    | some d =>
      change 1#u16 = ((v'.val.take i)[d.val]?).getD 1#u16
      cases h : (v'.val.take i)[d.val]? with
      | none => rfl
      | some w => exact (one w (List.mem_of_mem_take (List.mem_of_getElem? h))).symm
  | true =>
    refine Gives.step fun text' spelled' => ?_
    obtain rfl := just (spelled.symm.trans spelled')
    refine Gives.step fun ⟨r,has1,table1⟩ ran => passed (fun u good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
    obtain ⟨known1,keeps1,⟨d,records_,reads,flags_⟩,numbers_⟩ := OwnVersions.file_right known unnamed.1 text _ ran u good
    refine Gives.step fun nodes nodes_ => Gives.step fun it iter => Gives.step fun names mapped => Gives.step fun default default_ => ?_
    obtain rfl := nodes_of nodes_
    obtain rfl : (⟨alloc.vec.Vec.deref script.nodes,0⟩ : core.slice.iter.Iter _) = it := by simpa [core.slice.Slice.iter] using iter
    obtain rfl : (⟨⟨alloc.vec.Vec.deref script.nodes,0⟩,()⟩ : core.iter.adapters.map.Map _ _) = names := by simpa [Iterator.map.default] using mapped
    obtain rfl : script.default_node = default := by simpa [bald_version_script.VersionScript.impl.default_node] using default_
    refine Gives.step fun ⟨r,has2,table2⟩ ran => passed (fun numbers good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
    obtain ⟨known2,keeps2,long,stands,first_,above,among⟩ := OwnVersions.nodes_numbered names_plain _ _ _
      ((show (IteratorSliceIter _).Yields ⟨alloc.vec.Vec.deref script.nodes,0⟩ script.nodes.val by
        simpa [deref_] using Iterator.Yields.ofSlice (alloc.vec.Vec.deref script.nodes) 0).map _ () nameOf fun n _ => by
          obtain ⟨name_,_⟩ := n
          change (do
            let o ← core.option.Option.as_ref name_
            let o1 ← core.option.Option.map (⟨fun (_ : Unit) n => do let v ← ok n; ok (alloc.vec.Vec.deref v)⟩ : core.ops.function.FnOnce Unit (alloc.vec.Vec Std.U8) Text) o ()
            ok (o1,())) = _
          cases name_ <;> simp [nameOf,core.option.Option.as_ref,core.option.Option.map]) known1 (by rw [records_]; simp) _ _ ran numbers good
    dsimp only at records_ reads keeps1 known2 keeps2 stands first_ above among numbers_
    refine Gives.step fun has3 ran => Gives.ret fun numbers' eq => ?_
    obtain rfl : numbers = numbers' := by simpa using eq
    have headed : Headed has2 table2.val text := by
      refine ⟨d,first_ d (by rw [records_]; subst empty; simp),reads.grown keeps2.grown,flags_⟩
    have derefs : (alloc.vec.Vec.deref numbers).val = numbers.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
    obtain ⟨known3,keeps3,headed3,numbers3⟩ := nodes_described script _ known2 headed (fun i n v at_n some_ at_v => by
      obtain ⟨name_,h⟩ := Option.isSome_iff_exists.1 some_
      rw [derefs] at at_v
      have := above i name_ v (by rw [List.getElem?_map,at_n,Option.map_some,h]) at_v
      rw [records_] at this; simp at this; omega) _ ran
    refine ⟨known3,(keeps1.grown.trans keeps2.grown),fun _ => headed3,by simpa using long,fun i n v at_n at_v => ?_,fun m h => ?_⟩
    · exact (stands i (nameOf n) v (by rw [List.getElem?_map,at_n]; rfl) at_v).kept keeps3
    · dsimp only at h
      rw [numbers3] at h
      rcases among m h with h | h
      · exact List.mem_map.1 h
      · rw [numbers_,unnamed.2 m] at h; cases h

/-- Names that have no record yet get one. -/
theorem missing (table : alloc.vec.Vec Std.U8) (names : alloc.vec.Vec (GlobalId × Text)) {has : own.Own Text} {base : Text}
    (known : Known id has table.val) (headed : Headed has table.val base) :
    Gives (versions.define_missing table names has) fun r => ∀ u, r.1 = .Ok u → Known id r.2.1 r.2.2.val ∧ Keeps has r.2.1 table.val r.2.2.val ∧
      Headed r.2.1 r.2.2.val base ∧ (∀ p ∈ names.val, (look r.2.1.numbers p.2).isSome) ∧
      ∀ m, (look r.2.1.numbers m).isSome → (∃ p ∈ names.val, p.2 = m) ∨ (look has.numbers m).isSome := by
  unfold versions.define_missing versions.define_missing_loop
  refine Gives.step fun it into => Gives.step fun ⟨r,table1,has1⟩ ran => Gives.ret ?_
  obtain rfl := just (α := alloc.vec.into_iter.IntoIter (GlobalId × Text)) into
  refine Gives.loops (fun x => ∃ done rest, names.val = done ++ rest ∧ (IteratorVecIntoIter (GlobalId × Text)).Yields x.1 rest ∧ Known id x.2.2 x.2.1.val ∧
      Keeps has x.2.2 table.val x.2.1.val ∧ Headed x.2.2 x.2.1.val base ∧ (∀ p ∈ done, (look x.2.2.numbers p.2).isSome) ∧
      ∀ m, (look x.2.2.numbers m).isSome → (∃ p ∈ names.val, p.2 = m) ∨ (look has.numbers m).isSome)
    (post := fun r => ∀ u, r.1 = .Ok u → Known id r.2.2 r.2.1.val ∧ Keeps has r.2.2 table.val r.2.1.val ∧ Headed r.2.2 r.2.1.val base ∧
      (∀ p ∈ names.val, (look r.2.2.numbers p.2).isSome) ∧ ∀ m, (look r.2.2.numbers m).isSome → (∃ p ∈ names.val, p.2 = m) ∨ (look has.numbers m).isSome) ?_
    ⟨[],names.val,rfl,.ofVec names,known,.same _ _,headed,by simp,fun _ h => .inr h⟩ _ ran
  rintro ⟨it,table1,has1⟩ ⟨done,rest,whole,yields,known1,keeps,headed1,all,among⟩
  dsimp only at yields known1 keeps headed1 all among ⊢
  unfold versions.define_missing_loop.body
  cases yields with
  | nil stop =>
    refine Gives.step fun x eq => ?_
    obtain rfl := just (stop.symm.trans eq)
    exact Gives.ret fun _ _ => ⟨known1,keeps,headed1,by simpa [whole] using all,among⟩
  | @cons _ it' p rest step more =>
    refine Gives.step fun x eq => ?_
    obtain rfl := just (step.symm.trans eq)
    obtain ⟨g,name_⟩ := p
    refine Gives.step fun b there => ?_
    have there := OwnVersions.defined_right names_plain has1 name_ _ there
    cases b with
    | true =>
      refine Gives.ret ⟨done ++ [(g,name_)],rest,by simp [whole],more,known1,keeps,headed1,fun p h => ?_,among⟩
      rcases List.mem_append.1 h with h | h
      · exact all p h
      · rw [List.mem_singleton.1 h]; exact there.symm
    | false =>
      refine Gives.step fun ⟨r,has2,table2⟩ ran => passed (fun u good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
      obtain ⟨d,at_d,reads,flags_⟩ := headed1
      obtain ⟨known2,-,keeps2,mine,-,first_,-,among2⟩ := OwnVersions.define names_plain known1 (fun h => by rw [h] at at_d; cases at_d) name_ _ ran u good
      refine Gives.ret ⟨done ++ [(g,name_)],rest,by simp [whole],more,known2,keeps.trans keeps2,⟨d,first_ d at_d,reads.grown keeps2.grown,flags_⟩,fun p h => ?_,fun m h => ?_⟩
      · rcases List.mem_append.1 h with h | h
        · exact keeps2.defined _ (all p h)
        · rw [List.mem_singleton.1 h]; exact mine
      · rcases among2 m h with rfl | h
        · exact .inl ⟨(g,m),by simp [whole],rfl⟩
        · exact among m h

theorem by_global : core.slice.Slice.KeyOrder versions.define_undeclared_versions.closure.Insts.CoreOpsFunctionFnMutTupleShared4PairGlobalIdShared3SliceU8GlobalId
    bald_input_types.GlobalId.Insts.CoreCmpOrd () (fun a b : GlobalId × Text => decide (a.1.val < b.1.val)) := by
  refine ⟨⟨Prod.fst,fun _ => rfl,fun a b => ?_⟩,?_,?_⟩
  · obtain ⟨a,x⟩ := a
    obtain ⟨b,y⟩ := b
    change core.cmp.PartialOrd.lt_body _ a b = _
    simp only [core.cmp.PartialOrd.lt_body,bald_input_types.GlobalId.Insts.CoreCmpPartialOrdGlobalId.partial_cmp,bald_input_types.GlobalId.Insts.CoreCmpOrd.cmp,bind_ok]
    rw [show core.cmp.impls.OrdU32.cmp a b = compare a.val b.val from rfl]
    rcases Nat.lt_trichotomy a.val b.val with h | h | h
    · simp [Nat.compare_eq_lt.mpr h,h]
    · simp [h]
    · simp [Nat.compare_eq_gt.mpr h,Nat.le_of_lt h]
  · intro a b h; simp only [decide_eq_true_eq,decide_eq_false_iff_not] at *; omega
  · intro a b c h g; simp only [decide_eq_false_iff_not] at *; omega

/-- The entries of a map, in some order. -/
theorem entries_of {K V : Type} {m : std.collections.hash.map.HashMap K V} {it : List (K × V)}
    (ran : SharedAHashMap.Insts.CoreIterTraitsCollectIntoIteratorPairSharedAKSharedAVIter.into_iter m = ok it) : it.Perm m.entries := by
  obtain rfl := just ran
  exact (core.slice.Slice.ties m.entries).property

theorem undeclared_ (table : alloc.vec.Vec Std.U8) (base : Str) (text : Text) (spelled : core.str.Str.as_bytes base = ok text) (explicit : Versions)
    {has : own.Own Text} (known : Known id has table.val) (headed : has.records.val ≠ [] → Headed has table.val text) :
    Gives (versions.define_undeclared_versions table base explicit has) fun r => ∀ u, r.1 = .Ok u → Known id r.2.1 r.2.2.val ∧ Keeps has r.2.1 table.val r.2.2.val ∧
      (r.2.1.records.val ≠ [] → Headed r.2.1 r.2.2.val text) ∧
      (∀ p ∈ explicit.entries, p.2.1.val ≠ [] → (look r.2.1.numbers (alloc.vec.Vec.deref p.2.1)).isSome) ∧
      ∀ m, (look r.2.1.numbers m).isSome → (∃ p ∈ explicit.entries, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = m) ∨ (look has.numbers m).isSome := by
  unfold versions.define_undeclared_versions
  refine Gives.step fun it into => Gives.step fun found ran => ?_
  have perm := entries_of into
  obtain ⟨found_,from_⟩ : (∀ p ∈ it, p.2.1.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref p.2.1)).isSome ∨ (p.1,alloc.vec.Vec.deref p.2.1) ∈ found.val) ∧
      ∀ x ∈ found.val, ∃ p ∈ it, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = x.2 := by
    unfold versions.define_undeclared_versions_loop at ran
    refine Gives.loops (fun x => ∃ done, it = done ++ x.1 ∧ (∀ p ∈ done, p.2.1.val ≠ [] →
        (look has.numbers (alloc.vec.Vec.deref p.2.1)).isSome ∨ (p.1,alloc.vec.Vec.deref p.2.1) ∈ x.2.val) ∧
        ∀ y ∈ x.2.val, ∃ p ∈ it, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = y.2)
      (post := fun found => (∀ p ∈ it, p.2.1.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref p.2.1)).isSome ∨ (p.1,alloc.vec.Vec.deref p.2.1) ∈ found.val) ∧
        ∀ x ∈ found.val, ∃ p ∈ it, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = x.2)
      ?_ ⟨[],rfl,by simp,by simp⟩ _ ran
    rintro ⟨rest,found⟩ ⟨done,whole,all,from_⟩
    dsimp only at whole all from_ ⊢
    unfold versions.define_undeclared_versions_loop.body
    refine Gives.step fun ⟨o,rest'⟩ next => ?_
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (just next)
    cases rest with
    | nil => exact Gives.ret ⟨by simpa [whole] using all,from_⟩
    | cons p rest =>
      obtain ⟨g,name_,default⟩ := p
      have more : ∀ found' : alloc.vec.Vec (GlobalId × Text), (∀ x ∈ found.val, x ∈ found'.val) →
          (name_.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref name_)).isSome ∨ (g,alloc.vec.Vec.deref name_) ∈ found'.val) →
          (∀ y ∈ found'.val, y ∈ found.val ∨ name_.val ≠ [] ∧ alloc.vec.Vec.deref name_ = y.2) →
          ∃ done', it = done' ++ rest ∧ (∀ p ∈ done', p.2.1.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref p.2.1)).isSome ∨ (p.1,alloc.vec.Vec.deref p.2.1) ∈ found'.val) ∧
            ∀ y ∈ found'.val, ∃ p ∈ it, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = y.2 := by
        intro found' keep mine new
        refine ⟨done ++ [(g,name_,default)],by simp [whole],fun p h some_ => ?_,fun y h => (new y h).elim (from_ y) fun h => ⟨(g,name_,default),by simp [whole],h⟩⟩
        rcases List.mem_append.1 h with h | h
        · exact (all p h some_).imp_right (keep _)
        · rw [List.mem_singleton.1 h] at some_ ⊢; exact mine some_
      refine Gives.step fun b empty => ?_
      have empty : b = decide (name_.val = []) := by
        simp only [alloc.vec.Vec.is_empty,ok.injEq] at empty
        rw [← empty]; simp
      cases b with
      | true => exact Gives.ret (more found (fun _ h => h) (fun some_ => absurd (of_decide_eq_true empty.symm) some_) fun _ h => .inl h)
      | false =>
        refine Gives.step fun text' slice => Gives.step fun b there => ?_
        obtain rfl : alloc.vec.Vec.deref name_ = text' := by simpa [alloc.vec.Vec.as_slice] using slice
        have there := OwnVersions.defined_right names_plain ⟨has.records,has.numbers⟩ _ _ there
        cases b with
        | true => exact Gives.ret (more found (fun _ h => h) (fun _ => .inl there.symm) fun _ h => .inl h)
        | false =>
          refine Gives.step fun found' push => Gives.ret (more found' ?_ (fun _ => .inr ?_) ?_)
          · intro x h; rw [PartialLoop.pushed _ push]; exact List.mem_append_left _ h
          · rw [PartialLoop.pushed _ push]; simp
          · intro y h
            rw [PartialLoop.pushed _ push] at h
            refine (List.mem_append.1 h).imp_right fun h => ⟨of_decide_eq_false empty.symm,by rw [List.mem_singleton.1 h]⟩
  have every : ∀ has' : own.Own Text, (∀ n, (look has.numbers n).isSome → (look has'.numbers n).isSome) → (∀ p ∈ found.val, (look has'.numbers p.2).isSome) →
      ∀ p ∈ explicit.entries, p.2.1.val ≠ [] → (look has'.numbers (alloc.vec.Vec.deref p.2.1)).isSome := by
    intro has' keep all p h some_
    rcases found_ p (perm.symm.subset h) some_ with h | h
    · exact keep _ h
    · exact all _ h
  refine Gives.step fun b empty => ?_
  have empty : b = decide (found.val = []) := by
    simp only [alloc.vec.Vec.is_empty,ok.injEq] at empty
    rw [← empty]; simp
  cases b with
  | true =>
    have none_ : found.val = [] := of_decide_eq_true empty.symm
    exact Gives.ret fun _ _ => ⟨known,.same _ _,headed,every has (fun _ h => h) (by simp [none_]),fun _ h => .inr h⟩
  | false =>
    refine Gives.step fun ⟨s,put⟩ lent => Gives.step fun sorted ran => Gives.step fun b none_ => ?_
    obtain ⟨rfl,rfl⟩ : found.slice = s ∧ (fun s => (⟨s⟩ : alloc.vec.Vec (GlobalId × Text))) = put := by simpa [alloc.vec.Vec.deref_mut,lift] using lent
    obtain ⟨out,run,perm',-⟩ := Straight.result (core.slice.Slice.sort_unstable_by_key.spec _ _ found.slice () _ by_global)
    obtain rfl := just (run.symm.trans ran)
    have none_ : b = decide (has.records.val = []) := by
      simp only [alloc.vec.Vec.is_empty,ok.injEq] at none_
      rw [← none_]; simp
    have finish : ∀ (table1 : alloc.vec.Vec Std.U8) (has1 : own.Own Text), Known id has1 table1.val → Keeps has has1 table.val table1.val → Headed has1 table1.val text → has1.numbers = has.numbers →
        Gives (versions.define_missing table1 ⟨out⟩ has1) fun r => ∀ u, r.1 = .Ok u → Known id r.2.1 r.2.2.val ∧ Keeps has r.2.1 table.val r.2.2.val ∧
          (r.2.1.records.val ≠ [] → Headed r.2.1 r.2.2.val text) ∧
          (∀ p ∈ explicit.entries, p.2.1.val ≠ [] → (look r.2.1.numbers (alloc.vec.Vec.deref p.2.1)).isSome) ∧
          ∀ m, (look r.2.1.numbers m).isSome → (∃ p ∈ explicit.entries, p.2.1.val ≠ [] ∧ alloc.vec.Vec.deref p.2.1 = m) ∨ (look has.numbers m).isSome := by
      intro table1 has1 known1 keeps1 headed1 numbers_
      refine Gives.imp (missing table1 ⟨out⟩ known1 headed1) fun r good u h => ?_
      obtain ⟨a,b,c,d,e⟩ := good u h
      refine ⟨a,keeps1.trans b,fun _ => c,every _ (keeps1.trans b).defined fun p h => d p (perm'.symm.subset h),fun m h => ?_⟩
      rcases e m h with ⟨x,hx,rfl⟩ | h
      · obtain ⟨p,hp,is_⟩ := from_ x (perm'.subset hx)
        exact .inl ⟨p,perm.subset hp,is_⟩
      · rw [numbers_] at h; exact .inr h
    cases b with
    | false => exact finish table has known (.same _ _) (headed (of_decide_eq_false none_.symm)) rfl
    | true =>
      refine Gives.step fun text' spelled' => ?_
      obtain rfl := just (spelled.symm.trans spelled')
      refine Gives.step fun ⟨r,has1,table1⟩ ran => passed (fun u good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
      obtain ⟨known1,keeps1,⟨d,records_,reads,flags_⟩,numbers_⟩ := OwnVersions.file_right known (of_decide_eq_true none_.symm) text _ ran u good
      refine finish table1 has1 known1 keeps1 ⟨d,?_,reads,flags_⟩ numbers_
      rw [records_,of_decide_eq_true none_.symm]; rfl

theorem numbers_right {has : own.Own Text} {table : List Std.U8} (known : Known id has table) (explicit : Versions) :
    Gives (versions.explicit_numbers has explicit) fun m => (∀ g v, look m g = some v → ∃ text default, (g,(text,default)) ∈ explicit.entries ∧ Bound has.records.val table text default v) ∧
      ∀ g text default, (g,(text,default)) ∈ explicit.entries → text.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref text)).isSome → (look m g).isSome := by
  unfold versions.explicit_numbers
  refine Gives.step fun start blank => Gives.step fun it into => ?_
  obtain rfl : (⟨[]⟩ : std.collections.hash.map.HashMap GlobalId Std.U16) = start := by
    simpa [std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] using blank
  have perm := entries_of into
  have deref_ (text : alloc.vec.Vec Std.U8) : (alloc.vec.Vec.deref text).val = text.val := by unfold alloc.vec.Vec.deref; rw [Slice.from_val]
  unfold versions.explicit_numbers_loop
  refine Gives.loops (fun x => ∃ done, it = done ++ x.1 ∧
      (∀ g v, look x.2 g = some v → ∃ text default, (g,(text,default)) ∈ done ∧ Bound has.records.val table text default v) ∧
      ∀ g text default, (g,(text,default)) ∈ done → text.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref text)).isSome → (look x.2 g).isSome) ?_
    ⟨[],rfl,by simp [look],by simp⟩
  rintro ⟨rest,m⟩ ⟨done,whole,right,all⟩
  dsimp only at whole right all ⊢
  unfold versions.explicit_numbers_loop.body
  refine Gives.step fun ⟨o,rest'⟩ next => ?_
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (just next)
  cases rest with
  | nil =>
    rw [List.append_nil] at whole
    subst whole
    refine Gives.ret ⟨fun g v h => ?_,fun g t d h => all g t d (perm.symm.subset h)⟩
    obtain ⟨t,d,h,b⟩ := right g v h
    exact ⟨t,d,perm.subset h,b⟩
  | cons p rest =>
    obtain ⟨g,text,default⟩ := p
    refine Gives.step fun text' slice => Gives.step fun o ran => ?_
    obtain rfl : alloc.vec.Vec.deref text = text' := by simpa [alloc.vec.Vec.as_slice] using slice
    have bound_ := OwnVersions.explicit_right names_plain known _ default _ ran
    simp only [id,deref_] at bound_
    cases o with
    | none =>
      refine Gives.ret ⟨done ++ [(g,text,default)],by simp [whole],fun g' v h => ?_,fun g' t d h some_ is => ?_⟩
      · obtain ⟨t,d,h,b⟩ := right g' v h
        exact ⟨t,d,List.mem_append_left _ h,b⟩
      · rcases List.mem_append.1 h with h | h
        · exact all g' t d h some_ is
        · obtain ⟨rfl,rfl,rfl⟩ : g' = g ∧ t = text ∧ d = default := by simpa using h
          rw [ite_eq_right some_] at bound_
          rw [← bound_.1] at is; cases is
    | some number =>
      refine Gives.step fun ⟨old,m'⟩ new => Gives.ret ?_
      have looks := VersionText.inserted _ _ (fun x => by
        change bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq g x = _
        simp [bald_input_types.GlobalId.Insts.CoreCmpPartialEqGlobalId.eq]) _ _ _ _ _ new
      dsimp only at looks ⊢
      refine ⟨done ++ [(g,text,default)],by simp [whole],fun g' v h => ?_,fun g' t d h some_ is => ?_⟩
      · rw [looks] at h
        split at h
        · rename_i same
          subst same
          obtain rfl := Option.some.inj h
          refine ⟨text,default,by simp,?_⟩
          unfold Bound
          split
          · rename_i none_
            rw [ite_eq_left none_] at bound_
            cases default with
            | true => cases bound_
            | false => exact ⟨rfl,Option.some.inj bound_⟩
          · rename_i some_
            rw [ite_eq_right some_] at bound_
            exact bound_.2 _ rfl
        · obtain ⟨t,d,h,b⟩ := right g' v h
          exact ⟨t,d,List.mem_append_left _ h,b⟩
      · rw [looks]
        split
        · rfl
        · rename_i other
          rcases List.mem_append.1 h with h | h
          · exact all g' t d h some_ is
          · exact absurd (by simpa using h : g' = g ∧ _).1 other

/-- `build_definitions` gives this, for any script, any `.symver` and any order in which a map has its entries. -/
theorem definitions_right (table : alloc.vec.Vec Std.U8) (script : Option (bald_version_script.VersionScript (σ := σ))) (base : Str) (text : Text)
    (spelled : core.str.Str.as_bytes base = ok text) (exports : alloc.vec.Vec GlobalId) (explicit : Versions) (undeclared : Bool) :
    Gives (versions.build_definitions table script base exports explicit undeclared) fun r => ∀ out, r.1 = .Ok out →
      table.val <+: r.2.val ∧ out.exports = exports ∧ Defined script text explicit undeclared r.2.val out := by
  have last : ∀ (has : own.Own Text) (table1 : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec Std.U16), Known id has table1.val → table.val <+: table1.val →
      (has.records.val ≠ [] → Headed has table1.val text) →
      (∀ s, script = some s → nodes.val.length = s.nodes.val.length ∧
        ∀ (i : Nat) n v, s.nodes.val[i]? = some n → nodes.val[i]? = some v → Stands has.records.val table1.val id s.default_node (nodes.val.take i) (nameOf n) v) →
      (undeclared = true → ∀ p ∈ explicit.entries, p.2.1.val ≠ [] → (look has.numbers (alloc.vec.Vec.deref p.2.1)).isSome) →
      (∀ m, (look has.numbers m).isSome → Named script explicit undeclared m) → (script = none → nodes.val = []) →
      Gives (do
        let numbers ← versions.explicit_numbers has explicit
        ok (core.result.Result.Ok (E := anyhow.Error) (⟨exports,has.records,nodes,numbers⟩ : versions.Definitions),table1))
        fun r => ∀ out, r.1 = .Ok out → table.val <+: r.2.val ∧ out.exports = exports ∧ Defined script text explicit undeclared r.2.val out := by
    intro has table1 nodes known grown headed stands all named bare
    refine Gives.step fun m ran => Gives.ret fun out eq => ?_
    obtain rfl := core.result.Result.Ok.inj eq
    obtain ⟨right,every⟩ := numbers_right known explicit _ ran
    exact ⟨grown,rfl,known.numbered,known.few,headed,fun i d at_ => (known.each i d at_).imp_right fun ⟨n,mem,reads⟩ => ⟨n,reads,named n mem⟩,stands,bare,right,fun u g t d h some_ => every g t d h some_ (all u _ h some_)⟩
  have finish : ∀ (has : own.Own Text) (table1 : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec Std.U16), Known id has table1.val → table.val <+: table1.val →
      (has.records.val ≠ [] → Headed has table1.val text) →
      (∀ s, script = some s → nodes.val.length = s.nodes.val.length ∧
        ∀ (i : Nat) n v, s.nodes.val[i]? = some n → nodes.val[i]? = some v → Stands has.records.val table1.val id s.default_node (nodes.val.take i) (nameOf n) v) →
      (∀ m, (look has.numbers m).isSome → ∃ s n, script = some s ∧ n ∈ s.nodes.val ∧ nameOf n = some m) → (script = none → nodes.val = []) →
      Gives (if undeclared = true then do
          let (r,has2,table2) ← versions.define_undeclared_versions table1 base explicit has
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | core.ops.control_flow.ControlFlow.Continue _ => do
            let numbers ← versions.explicit_numbers has2 explicit
            ok (core.result.Result.Ok (⟨exports,has2.records,nodes,numbers⟩ : versions.Definitions),table2)
          | core.ops.control_flow.ControlFlow.Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual versions.Definitions (core.convert.FromSame anyhow.Error) residual
            ok (r1,table2)
        else do
          let numbers ← versions.explicit_numbers has explicit
          ok (core.result.Result.Ok (⟨exports,has.records,nodes,numbers⟩ : versions.Definitions),table1))
        fun r => ∀ out, r.1 = .Ok out → table.val <+: r.2.val ∧ out.exports = exports ∧ Defined script text explicit undeclared r.2.val out := by
    intro has table1 nodes known grown headed stands named bare
    split
    · refine Gives.step fun ⟨r,has2,table2⟩ ran => passed (fun u good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
      obtain ⟨known2,keeps,headed2,all,among⟩ := undeclared_ table1 base text spelled explicit known headed _ ran u good
      refine last has2 table2 nodes known2 (grown.trans keeps.grown) headed2 (fun s h => ⟨(stands s h).1,fun i n v a b => ((stands s h).2 i n v a b).kept keeps⟩) (fun _ => all) (fun m h => ?_) bare
      rcases among m h with h | h
      · exact .inr ⟨by assumption,h⟩
      · exact .inl (named m h)
    · rename_i no
      exact last has table1 nodes known grown headed stands (fun yes => absurd yes no) (fun m h => .inl (named m h)) bare
  unfold versions.build_definitions
  refine Gives.step fun has make => ?_
  obtain rfl : (⟨alloc.vec.Vec.new _,⟨[]⟩⟩ : own.Own Text) = has := by
    simpa [own.Own.new,std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] using make
  cases script with
  | none =>
    exact finish _ table (alloc.vec.Vec.new _) ⟨fun i d h => by simp at h,fun n v h => by simp [look] at h,by simp,fun i d h => by simp at h⟩ List.prefix_rfl (fun h => absurd rfl h)
      (fun s h => by cases h) (fun m h => by simp [look] at h) fun _ => rfl
  | some script =>
    refine Gives.step fun ⟨r,has1,table1⟩ ran => passed (fun nodes good => ?_) fun e _ => Gives.step fun r2 err => Gives.ret fun j h => absurd h (failed _ _ err j)
    obtain ⟨known,grown,headed,long,stands,named⟩ := scripted table script base text spelled _ rfl _ ran nodes good
    refine finish has1 table1 nodes known grown headed (fun s h => ?_) (fun m h => (let ⟨n,a,b⟩ := named m h; ⟨script,n,rfl,a,b⟩)) fun h => by cases h
    obtain rfl := Option.some.inj h
    exact ⟨long,stands⟩

#print axioms reversed
#print axioms nodes_described
#print axioms scripted
#print axioms missing
#print axioms undeclared_
#print axioms numbers_right
#print axioms definitions_right
end DefinedVersions
