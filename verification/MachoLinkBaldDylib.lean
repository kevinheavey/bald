import MachoLinkReadDylib
import MachoLinkBaldFile

/-! What a dylib says. An export trie is described as the tree that it is, since Bald's reader and the Lean linker's go through it in different orders. -/
namespace MachoLink.Bald
open CoreLink Read

mutual
/-- The exports in the subtree of the node at `p`, whose name so far is `name`: its own first, then those of its children in the file's order. `k` counts the nodes. -/
inductive Node (b : ByteArray) : Nat → ByteArray → Nat → List Exported → Prop
  | mk {p : Nat} {name : ByteArray} {found start n k outs} : readTerminal b p name = .ok (found,start) → field b start 1 = .ok n → Edges b (start+1) n name k outs →
      Node b p name (k+1) (found.toList ++ outs)
/-- The same for the `n` children whose edges begin at `q`. -/
inductive Edges (b : ByteArray) : Nat → Nat → ByteArray → Nat → List Exported → Prop
  | nil {q name} : Edges b q 0 name 0 []
  | cons {q n name child next k l o o'} : findZero b q b.size < b.size → getUnsigned 64 b (findZero b q b.size+1) = .ok (child,next) →
      Node b child (name++b.extract q (findZero b q b.size)) k o → Edges b next n name l o' → Edges b q (n+1) name (k+l) (o++o')
end

/-- The edges alone: the children and their names. -/
inductive Links (b : ByteArray) (name : ByteArray) : Nat → Nat → List (Nat × ByteArray) → Prop
  | nil {q} : Links b name q 0 []
  | cons {q n child next l} : findZero b q b.size < b.size → getUnsigned 64 b (findZero b q b.size+1) = .ok (child,next) →
      Links b name next n l → Links b name q (n+1) ((child,name++b.extract q (findZero b q b.size))::l)

/-- The trees of a list of nodes, one after the other. -/
inductive Forest (b : ByteArray) : List (Nat × ByteArray) → Nat → List Exported → Prop
  | nil : Forest b [] 0 []
  | cons {p name l k m o o'} : Node b p name k o → Forest b l m o' → Forest b ((p,name)::l) (k+m) (o++o')

theorem Forest.split {b : ByteArray} {l r : List (Nat × ByteArray)} : ∀ {k o}, Forest b (l++r) k o → ∃ k1 k2 o1 o2, Forest b l k1 o1 ∧ Forest b r k2 o2 ∧ k = k1+k2 ∧ o = o1++o2 := by
  induction l with
  | nil => intro k o h; exact ⟨0,k,[],o,.nil,h,by omega,rfl⟩
  | cons x l ih =>
    intro k o h
    cases h with
    | cons node rest =>
      obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := ih rest
      exact ⟨_,_,_,_,.cons node a,c,by omega,by rw [List.append_assoc]⟩

/-- Only the order depends on which child comes first. -/
theorem Forest.turned {b : ByteArray} {l : List (Nat × ByteArray)} : ∀ {k o}, Forest b l.reverse k o → ∃ o', Forest b l k o' ∧ o.Perm o' := by
  induction l with
  | nil => intro k o h; exact ⟨o,h,.refl _⟩
  | cons x l ih =>
    intro k o h
    rw [List.reverse_cons] at h
    obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := h.split
    obtain ⟨o',a,same⟩ := ih a
    cases c with
    | @cons _ _ _ k' _ _ _ node none_ =>
      cases none_
      have node := Forest.cons node a
      rw [show k'+k1 = k1+(k'+0) by omega] at node
      refine ⟨_,node,?_⟩
      rw [List.append_nil]
      exact List.perm_append_comm.trans (same.append_left _)

theorem Links.edges {b name q n l} (h : Links b name q n l) : ∀ {k o}, Forest b l k o → Edges b q n name k o := by
  induction h with
  | nil => intro k o f; cases f; exact .nil
  | cons inside read _ ih => intro k o f; cases f with | cons node rest => exact .cons inside read node (ih rest)

abbrev Work := List (Nat × ByteArray)

def edgeStep (b name : ByteArray) (s : Work × Nat) : Result (ForInStep (Work × Nat)) := do
  require (decide (findZero b s.snd b.size < b.size)) "unterminated edge in export trie"
  let x ← getUnsigned 64 b (findZero b s.snd b.size + 1)
  require (decide (x.fst < b.size)) "export trie refers past its end"
  pure (ForInStep.yield ((x.fst, name ++ b.extract s.snd (findZero b s.snd b.size)) :: s.fst, x.snd))

theorem edges_read {b name : ByteArray} : ∀ (L : List Nat) (s r : Work × Nat), forIn L s (fun _ s => edgeStep b name s) = .ok r → ∃ l, Links b name s.2 L.length l ∧ r.1 = l.reverse ++ s.1 := by
  intro L
  induction L with
  | nil => intro s r h; cases h; exact ⟨[],.nil,rfl⟩
  | cons x L ih =>
    intro s r h
    rw [List.forIn_cons] at h
    obtain ⟨y,step,h⟩ := bind_ok.mp h
    unfold edgeStep at step
    obtain ⟨_,inside,step⟩ := bind_ok.mp step
    obtain ⟨⟨child,next⟩,read,step⟩ := bind_ok.mp step
    obtain ⟨_,_,step⟩ := bind_ok.mp step
    cases step
    obtain ⟨l,links,same⟩ := ih _ _ h
    refine ⟨_,.cons (by simpa using require_ok.mp inside) read links,?_⟩
    rw [same]; simp

abbrev State := Option (Array Exported) × Work × Std.HashSet Nat × Array Exported

def nodeStep (b : ByteArray) (s : State) : Result (ForInStep State) :=
  match s.snd.fst with
  | (p, name) :: rest => do
    require (!s.snd.snd.fst.contains p) "export trie is not a tree"
    let x ← readTerminal b p name
    match x.fst with
      | some e => do
        let n ← field b x.snd 1
        let r ← forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, x.snd + 1) fun _ s => edgeStep b name s
        pure (ForInStep.yield (none, r.fst, s.snd.snd.fst.insert p, s.snd.snd.snd.push e))
      | _ => do
        let n ← field b x.snd 1
        let r ← forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, x.snd + 1) fun _ s => edgeStep b name s
        pure (ForInStep.yield (none, r.fst, s.snd.snd.fst.insert p, s.snd.snd.snd))
  | _ => pure (ForInStep.done (some s.snd.snd.snd, s.snd.fst, s.snd.snd.fst, s.snd.snd.snd))

theorem nodes_read {b : ByteArray} : ∀ (L : List Nat) (s r : State), s.1 = none → forIn L s (fun _ s => nodeStep b s) = .ok r → ∀ found, r.1 = some found →
    ∃ k outs, Forest b s.2.1 k outs ∧ found.toList.Perm (s.2.2.2.toList ++ outs) := by
  intro L
  induction L with
  | nil => intro s r none_ h found e; cases h; rw [none_] at e; cases e
  | cons x L ih =>
    intro s r none_ h found e
    rw [List.forIn_cons] at h
    obtain ⟨y,step,h⟩ := bind_ok.mp h
    obtain ⟨o,work,seen,out⟩ := s
    unfold nodeStep at step
    dsimp only at step none_ ⊢
    cases work with
    | nil => cases step; cases h; cases e; exact ⟨0,[],.nil,by simp⟩
    | cons w rest =>
      obtain ⟨p,name⟩ := w
      dsimp only at step
      obtain ⟨_,_,step⟩ := bind_ok.mp step
      obtain ⟨⟨f,start⟩,term,step⟩ := bind_ok.mp step
      dsimp only at step
      -- Both cases go on alike.
      have both : ∃ n r', field b start 1 = .ok n ∧ forIn (List.range' 0 ((n - 0 + 1 - 1) / 1)) (rest, start + 1) (fun _ s => edgeStep b name s) = .ok r' ∧
          y = .yield (none,r'.1,seen.insert p,out ++ f.toArray) := by
        cases f with
        | none =>
          obtain ⟨n,count,step⟩ := bind_ok.mp step
          obtain ⟨r',edges,step⟩ := bind_ok.mp step
          cases step; exact ⟨n,r',count,edges,by simp⟩
        | some e =>
          obtain ⟨n,count,step⟩ := bind_ok.mp step
          obtain ⟨r',edges,step⟩ := bind_ok.mp step
          cases step; exact ⟨n,r',count,edges,by simp⟩
      obtain ⟨n,r',count,edges,rfl⟩ := both
      obtain ⟨k,outs,forest,same⟩ := ih _ _ rfl h found e
      obtain ⟨l,links,r_⟩ := edges_read _ _ _ edges
      dsimp only at forest same links r_
      rw [r_] at forest
      obtain ⟨k1,k2,o1,o2,a,c,rfl,rfl⟩ := forest.split
      obtain ⟨o',a,turned⟩ := a.turned
      have edges := links.edges a
      rw [List.length_range',show (n-0+1-1)/1 = n by omega] at edges
      refine ⟨_,_,.cons (.mk term count edges) c,same.trans ?_⟩
      rw [Array.toList_append,List.append_assoc]
      refine List.Perm.append_left _ ?_
      cases f with
      | none => simpa using turned.append_right o2
      | some e => simpa using turned.append_right o2

/-- What the Lean linker reads from a trie are the exports of its tree, in another order. -/
theorem trie_ok {b : ByteArray} {found : Array Exported} (ok : readTrie b = .ok found) (some_ : b.size ≠ 0) : ∃ k outs, Node b 0 .empty k outs ∧ found.toList.Perm outs := by
  unfold readTrie at ok
  rw [show b.isEmpty = false by simpa [ByteArray.isEmpty] using some_] at ok
  simp only [Bool.false_eq_true,ite_false,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size] at ok
  obtain ⟨r,run,ok⟩ := bind_ok.mp ok
  have run : forIn (List.range' 0 ((b.size + 1 - 0 + 1 - 1) / 1)) ((none, [(0, ByteArray.empty)], ∅, #[]) : State) (fun _ s => nodeStep b s) = .ok r := run
  cases e : r.1 with
  | none => rw [e] at ok; cases ok
  | some f =>
    rw [e] at ok
    cases ok
    obtain ⟨k,outs,forest,same⟩ := nodes_read _ _ _ rfl run found e
    cases forest with
    | cons node rest =>
      cases rest
      exact ⟨_,_,node,by simpa using same⟩

#print axioms trie_ok

/-! ## Bald's record -/

/-- Bald's record of a dylib in plain types. -/
structure Dylib where
  installName : String
  current : Nat
  compatibility : Nat
  /-- All exported names, those of weak definitions, and those of thread-local variables. -/
  all : List ByteArray
  weak : List ByteArray
  threadLocal : List ByteArray
  reexports : List String
  clients : List String
  umbrella : Option String
  deadStrippable : Bool

/-- **What Bald's record of a dylib stands for.** The names have no order: both linkers look them up. Bald reads run paths when it needs them,
and platforms only for warnings, so neither is in its record. -/
structure Dylib.Means (x : Dylib) (l : Library) : Prop where
  installName : x.installName = l.installName
  current : x.current = l.current
  compatibility : x.compatibility = l.compatibility
  all : (x.all.map spell).Perm (l.exports.toList.map (·.name))
  weak : (x.weak.map spell).Perm ((l.exports.toList.filter (·.weak)).map (·.name))
  threadLocal : (x.threadLocal.map spell).Perm ((l.exports.toList.filter (·.threadLocal)).map (·.name))
  reexports : x.reexports = l.reexports
  clients : x.clients = l.clients
  umbrella : x.umbrella = l.umbrella
  deadStrippable : x.deadStrippable = l.deadStrippable

/-! ## How the Lean linker goes through the commands -/

/-- The commands with an export trie: two for the older tables, and one for the trie alone. -/
def isTrie (c : Command) : Bool := c.code == 0x22 || c.code == 0x80000022 || c.code == 0x80000033

def trieAt (b : ByteArray) (c : Command) (p : Nat) : Result (Array Exported) := do
  readTrie (← slice b (← field c.data p 4) (← field c.data (p+4) 4))

/-- What the trie of a command has, and nothing for other commands. -/
def exportsOf (b : ByteArray) (c : Command) : Result (Array Exported) :=
  if c.code = 0x80000033 then trieAt b c 8 else if c.code = 0x22 ∨ c.code = 0x80000022 then trieAt b c 40 else .ok #[]

def of (code : Nat) (cs : List Command) : List Command := cs.filter (·.code == code)

/-- The texts of the commands of one kind. -/
def texts (code fixed : Nat) (cs : List Command) (out : List String) : Prop := (of code cs).mapM (·.text fixed) = .ok out

structure Read (b : ByteArray) (h : Header) (l : Library) : Prop where
  kind : h.kind = 6 ∨ h.kind = 9
  id : ∃ c, of 0xd h.commands.toList = [c] ∧ c.text 24 = .ok l.installName ∧ field c.data 16 4 = .ok l.current ∧ field c.data 20 4 = .ok l.compatibility
  table : (∀ c ∈ h.commands.toList, isTrie c = false) → rowExports h b = .ok l.exports
  tries : (∃ c ∈ h.commands.toList, isTrie c = true) → ∃ g : Command → List Exported, (∀ c ∈ h.commands.toList, ∃ es, exportsOf b c = .ok es ∧ es.toList = g c) ∧
    l.exports.toList.Perm ((h.commands.toList.flatMap g).map Exported.library)
  reexports : if h.flags.testBit 20 then l.reexports = [] else texts 0x8000001f 24 h.commands.toList l.reexports
  clients : texts 0x14 12 h.commands.toList l.clients
  umbrella : (of 0x12 h.commands.toList).getLast?.mapM (·.text 12) = .ok l.umbrella
  deadStrippable : l.deadStrippable = h.flags.testBit 22
  runpaths : texts 0x8000001c 12 h.commands.toList l.runpaths

/-- What is left once the exports are known. -/
def rest (path : String) (h : Header) (id : Command) (exports : Array LibraryExport) : Result Library :=
  (if h.flags.testBit 20 then pure [] else (of 0x8000001f h.commands.toList).mapM (·.text 24)) >>= fun reexports => do
  return {
    path, installName := ← id.text 24, current := ← field id.data 16 4, compatibility := ← field id.data 20 4
    platforms := ← h.platforms, exports, reexports
    runpaths := ← (of 0x8000001c h.commands.toList).mapM (·.text 12), clients := ← (of 0x14 h.commands.toList).mapM (·.text 12)
    umbrella := ← (of 0x12 h.commands.toList).getLast?.mapM (·.text 12), deadStrippable := h.flags.testBit 22 }

theorem rest_read {path h id exports l} (ok : rest path h id exports = .ok l) : l.exports = exports ∧ id.text 24 = .ok l.installName ∧ field id.data 16 4 = .ok l.current ∧
    field id.data 20 4 = .ok l.compatibility ∧ (if h.flags.testBit 20 then l.reexports = [] else texts 0x8000001f 24 h.commands.toList l.reexports) ∧
    texts 0x14 12 h.commands.toList l.clients ∧ (of 0x12 h.commands.toList).getLast?.mapM (·.text 12) = .ok l.umbrella ∧ l.deadStrippable = h.flags.testBit 22 ∧ texts 0x8000001c 12 h.commands.toList l.runpaths := by
  unfold rest at ok
  obtain ⟨re,hre,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h1,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h2,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h3,ok⟩ := bind_ok.mp ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h6,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h4,ok⟩ := bind_ok.mp ok
  obtain ⟨_,h5,ok⟩ := bind_ok.mp ok
  cases ok
  refine ⟨rfl,h1,h2,h3,?_,h4,h5,rfl,h6⟩
  dsimp only
  split at hre
  · rename_i yes; rw [ite_eq_left yes]; cases hre; rfl
  · rename_i no; rw [ite_eq_right no]; exact hre

theorem tries_read {b : ByteArray} : ∀ (l : List (Command × Nat)) (out r : Array LibraryExport), forIn l out (fun x out => (do
      let p ← field x.1.data x.2 4
      let n ← field x.1.data (x.2+4) 4
      let data ← slice b p n
      let es ← readTrie data
      pure (ForInStep.yield (out ++ es.map Exported.library)) : Result (ForInStep (Array LibraryExport)))) = .ok r →
    ∃ parts, l.mapM (fun x => trieAt b x.1 x.2) = .ok parts ∧ r.toList = out.toList ++ (parts.flatMap (·.toList)).map Exported.library := by
  intro l
  induction l with
  | nil => intro out r h; cases h; exact ⟨[],rfl,by simp⟩
  | cons x l ih =>
    intro out r h
    rw [List.forIn_cons] at h
    obtain ⟨y,step,h⟩ := bind_ok.mp h
    obtain ⟨_,h1,step⟩ := bind_ok.mp step
    obtain ⟨_,h2,step⟩ := bind_ok.mp step
    obtain ⟨_,h3,step⟩ := bind_ok.mp step
    obtain ⟨es,h4,step⟩ := bind_ok.mp step
    cases step
    have here : trieAt b x.1 x.2 = .ok es := bind_ok.mpr ⟨_,h1,bind_ok.mpr ⟨_,h2,bind_ok.mpr ⟨_,h3,h4⟩⟩⟩
    obtain ⟨parts,all,same⟩ := ih _ _ h
    refine ⟨es::parts,?_,by rw [same]; simp⟩
    rw [List.mapM_cons]
    exact bind_ok.mpr ⟨_,here,bind_ok.mpr ⟨_,all,rfl⟩⟩

/-- The kinds of commands are apart, so one after the other they have all exports. -/
theorem kinds_together {g : Command → List Exported} : ∀ (cs : List Command), (∀ c ∈ cs, isTrie c = false → g c = []) →
    (((of 0x22 cs ++ of 0x80000022 cs) ++ of 0x80000033 cs).flatMap g).Perm (cs.flatMap g) := by
  intro cs
  induction cs with
  | nil => intro _; exact .refl _
  | cons c cs ih =>
    intro none_
    have ih := ih (fun c m => none_ c (List.mem_cons_of_mem _ m))
    have first := none_ c List.mem_cons_self
    unfold isTrie at first
    unfold of at ih ⊢
    simp only [List.filter_cons,List.flatMap_cons,List.flatMap_append] at ih ⊢
    by_cases a : c.code = 0x22
    · simp only [a,beq_self_eq_true,ite_true,List.flatMap_cons,List.append_assoc]
      simpa using ih.append_left (g c)
    by_cases d : c.code = 0x80000022
    · simp only [d,beq_self_eq_true,ite_true,List.flatMap_cons,List.append_assoc]
      refine (List.Perm.trans ?_ (ih.append_left (g c)))
      simpa using List.perm_append_comm_assoc _ (g c) _
    by_cases e : c.code = 0x80000033
    · simp only [e,beq_self_eq_true,ite_true,List.flatMap_cons]
      refine (List.Perm.trans ?_ (ih.append_left (g c)))
      have := List.perm_append_comm_assoc (List.flatMap g (List.filter (·.code == 0x22) cs) ++ List.flatMap g (List.filter (·.code == 0x80000022) cs)) (g c) (List.flatMap g (List.filter (·.code == 0x80000033) cs))
      simpa [List.append_assoc] using this
    · have a' : (c.code == 0x22) = false := by simpa using a
      have d' : (c.code == 0x80000022) = false := by simpa using d
      have e' : (c.code == 0x80000033) = false := by simpa using e
      rw [first (by rw [a',d',e']; rfl)]
      simp only [a',d',e']
      simpa using ih

/-- The exports of a command, if its trie can be read. -/
def got (b : ByteArray) (c : Command) : List Exported := match exportsOf b c with | .ok es => es.toList | .error _ => []

theorem parts_are {α : Type} {f : α → Result (Array Exported)} {g : α → List Exported} : ∀ {l : List α} {parts}, l.mapM f = .ok parts → (∀ x ∈ l, ∀ es, f x = .ok es → g x = es.toList) →
    (∀ x ∈ l, ∃ es, f x = .ok es) ∧ parts.flatMap (·.toList) = l.flatMap g := by
  intro l
  induction l with
  | nil => intro parts h _; cases h; exact ⟨fun _ m => (by cases m),rfl⟩
  | cons x l ih =>
    intro parts h same
    rw [List.mapM_cons] at h
    obtain ⟨es,one,h⟩ := bind_ok.mp h
    obtain ⟨more,all,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨a,c⟩ := ih all (fun x m => same x (List.mem_cons_of_mem _ m))
    refine ⟨fun y m => ?_,by simp [c,same x List.mem_cons_self es one]⟩
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨es,one⟩
    · exact a y m

theorem library_read {path : String} {b : ByteArray} {l : Library} (ok : Library.readImage path b = .ok l) : ∃ h, readHeader b = .ok h ∧ Read b h l := by
  have ok := label_ok ok
  obtain ⟨h,head,ok⟩ := bind_ok.mp ok
  refine ⟨h,head,?_⟩
  obtain ⟨_,kind,ok⟩ := bind_ok.mp ok
  obtain ⟨id,only,ok⟩ := bind_ok.mp ok
  have toList (code : Nat) : (h.commands.filter (·.code == code)).toList = of code h.commands.toList := by simp [of]
  have only_ : ∀ c, id = some c → of 0xd h.commands.toList = [c] := by
    intro c e
    unfold Header.only at only
    obtain ⟨_,few,only⟩ := bind_ok.mp only
    cases only
    have few := require_ok.mp few
    rw [← toList]
    rw [← Array.getElem?_toList] at e
    simp only [decide_eq_true_eq] at few
    generalize (h.commands.filter (·.code == 0xd)) = a at *
    obtain ⟨a⟩ := a
    match a with
    | [] => cases e
    | [x] => cases e; rfl
    | x::y::z => simp at few
  cases id with
  | none => cases ok
  | some id =>
  dsimp only at ok
  simp only [toList] at ok
  have kind : h.kind = 6 ∨ h.kind = 9 := by simpa using require_ok.mp kind
  split at ok
  · rename_i none_
    obtain ⟨exports,rows,ok⟩ := bind_ok.mp ok
    obtain ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩ := rest_read (id := id) (path := path) (h := h) (l := l) (exports := exports) (by
      unfold rest
      split at ok
      · rename_i yes; rw [ite_eq_left yes]; exact ok
      · rename_i no; rw [ite_eq_right no]; exact ok)
    refine ⟨kind,⟨id,only_ _ rfl,h1,h2,h3⟩,fun _ => rows,fun some_ => ?_,h4,h5,h6,h7,h8⟩
    exfalso
    obtain ⟨c,m,t⟩ := some_
    simp only [List.append_eq_nil_iff,List.map_eq_nil_iff] at none_
    obtain ⟨⟨a,d⟩,e⟩ := none_
    have a := List.filter_eq_nil_iff.mp a c m
    have d := List.filter_eq_nil_iff.mp d c m
    have e := List.filter_eq_nil_iff.mp e c m
    unfold isTrie at t
    simp_all
  · rename_i some_
    obtain ⟨out,loop,ok⟩ := bind_ok.mp ok
    obtain ⟨rfl,h1,h2,h3,h4,h5,h6,h7,h8⟩ := rest_read (id := id) (path := path) (h := h) (l := l) (exports := out) (by
      unfold rest
      split at ok
      · rename_i yes; rw [ite_eq_left yes]; exact ok
      · rename_i no; rw [ite_eq_right no]; exact ok)
    obtain ⟨parts,all,same⟩ := tries_read (b := b) _ _ _ loop
    refine ⟨kind,⟨id,only_ _ rfl,h1,h2,h3⟩,fun none_ => ?_,fun _ => ?_,h4,h5,h6,h7,h8⟩
    · exfalso
      refine some_ ?_
      have gone (k : Nat) (same : ∀ c : Command, c.code = k → isTrie c = true) : of k h.commands.toList = [] := by
        refine List.filter_eq_nil_iff.mpr (fun c m e => ?_)
        have := same c (by simpa using e)
        rw [none_ c m] at this
        cases this
      rw [gone 0x22 (fun c e => by simp [isTrie,e]),gone 0x80000022 (fun c e => by simp [isTrie,e]),gone 0x80000033 (fun c e => by simp [isTrie,e])]
      rfl
    · have kinds : ∀ x ∈ (of 0x22 h.commands.toList ++ of 0x80000022 h.commands.toList).map (fun c => (c,40)) ++ (of 0x80000033 h.commands.toList).map (fun c => (c,8)),
          exportsOf b x.1 = trieAt b x.1 x.2 := by
        intro x m
        rcases List.mem_append.mp m with m | m
        · obtain ⟨c,in_,rfl⟩ := List.mem_map.mp m
          have code : c.code = 0x22 ∨ c.code = 0x80000022 := (List.mem_append.mp in_).imp (fun m => by simpa using (List.mem_filter.mp m).2) (fun m => by simpa using (List.mem_filter.mp m).2)
          unfold exportsOf
          rw [ite_eq_right (by rcases code with e | e <;> rw [e] <;> decide),ite_eq_left code]
        · obtain ⟨c,in_,rfl⟩ := List.mem_map.mp m
          have code : c.code = 0x80000033 := by simpa using (List.mem_filter.mp in_).2
          unfold exportsOf
          rw [ite_eq_left code]
      obtain ⟨each,flat⟩ := parts_are (g := fun x => got b x.1) all (fun x m es e => by unfold got; rw [kinds x m,e])
      refine ⟨got b,fun c m => ?_,?_⟩
      · suffices ∃ es, exportsOf b c = .ok es by obtain ⟨es,e⟩ := this; exact ⟨es,e,by unfold got; rw [e]⟩
        by_cases t : isTrie c = true
        · obtain ⟨p,mem⟩ : ∃ p, (c,p) ∈ (of 0x22 h.commands.toList ++ of 0x80000022 h.commands.toList).map (fun c => (c,40)) ++ (of 0x80000033 h.commands.toList).map (fun c => (c,8)) := by
            unfold isTrie at t
            simp only [Bool.or_eq_true] at t
            rcases t with (t | t) | t
            · exact ⟨40,List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_append_left _ (List.mem_filter.mpr ⟨m,t⟩),rfl⟩)⟩
            · exact ⟨40,List.mem_append_left _ (List.mem_map.mpr ⟨c,List.mem_append_right _ (List.mem_filter.mpr ⟨m,t⟩),rfl⟩)⟩
            · exact ⟨8,List.mem_append_right _ (List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨m,t⟩,rfl⟩)⟩
          obtain ⟨es,e⟩ := each _ mem
          exact ⟨es,(kinds _ mem).trans e⟩
        · unfold isTrie at t
          simp only [Bool.or_eq_true,beq_iff_eq,not_or] at t
          exact ⟨#[],by unfold exportsOf; rw [ite_eq_right t.2,ite_eq_right (not_or.mpr t.1)]⟩
      · rw [same,flat]
        have together := kinds_together (g := got b) h.commands.toList (fun c _ t => by
          unfold isTrie at t
          simp only [Bool.or_eq_false_iff,beq_eq_false_iff_ne] at t
          unfold got exportsOf
          rw [ite_eq_right t.2,ite_eq_right (not_or.mpr t.1)])
        refine (List.Perm.trans (List.Perm.of_eq ?_) (together.map _))
        simp [List.flatMap_map]

#print axioms library_read
end MachoLink.Bald
