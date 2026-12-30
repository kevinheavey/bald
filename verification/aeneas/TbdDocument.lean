import TbdHeads
import MachoLinkBaldStubFour
import MachoLinkBaldStubOld

/-! One document of a text stub, for Bald and for the Lean linker. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- From `i`, Bald and the Lean linker read these lines, and what follows starts at `n`. -/
def Many (t : Slice Std.U8) (i : Std.Usize) (ls : List Line) (n : Std.Usize) : Prop :=
  i.val ≤ n.val ∧ n.val ≤ t.val.length ∧ ∃ k ≤ n.val-i.val, ∀ size > t.val.length, ∀ fuel acc, readLines size (fuel+k) acc (raw (t.val.drop i.val)) = readLines size fuel (ls.reverse++acc) (raw (t.val.drop n.val))

theorem Many.start {t : Slice Std.U8} {i : Std.Usize} (h : i.val ≤ t.val.length) : Many t i [] i := ⟨Nat.le_refl _,h,0,Nat.zero_le _,fun _ _ _ _ => rfl⟩

theorem Took.many {t : Slice Std.U8} {i j n : Std.Usize} {a b : List Line} (h : Took t i a j) (r : Many t j b n) : Many t i (a++b) n := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨r1,r2,k,k1,r3⟩ := r
  refine ⟨by omega,r2,k+1,by omega,fun size big fuel acc => ?_⟩
  rw [show fuel+(k+1) = fuel+k+1 by omega,h3 size big,r3 size big]
  simp

/-- What Bald makes of a document once it has read its lines. -/
def Settled (root : Bool) (d : Document) (stub stub' : Stub) : Prop :=
  d.named = true ∧ ∃ live, Document.library_applies d = ok (some live) ∧
    (live = true ∧ (∃ v, alloc.vec.Vec.push stub.libraries d.library = ok v ∧ stub' = { stub with libraries := v }) ∨ live = false ∧ root = false ∧ stub' = stub)

theorem settled {S : Type} {d : Document} {stub : Stub} {root : Bool} {i n : Std.Usize} {x : ControlFlow S (core.result.Result Std.Usize Std.Usize × Stub)}
    (h : (do
      let live ← if d.named then Document.library_applies d else ok none
      match live with
      | none => ok (done (core.result.Result.Err i,stub))
      | some b2 =>
        if b2 then do
          let v ← alloc.vec.Vec.push stub.libraries d.library
          ok (done (core.result.Result.Ok n,{ stub with libraries := v }))
        else if root then ok (done (core.result.Result.Err i,stub)) else ok (done (core.result.Result.Ok n,stub))) = ok x) :
    ∃ y, x = done y ∧ ∀ r stub', y = (.Ok r,stub') → n = r ∧ Settled root d stub stub' := by
  peel h with live hl
  have err : ∀ {z}, (ok (done (core.result.Result.Err i,z)) : Result (ControlFlow S (core.result.Result Std.Usize Std.Usize × Stub))) = ok x →
      ∃ y, x = done y ∧ ∀ r stub', y = (.Ok r,stub') → n = r ∧ Settled root d stub stub' :=
    fun e => ⟨_,(ParseRun.same e).symm,fun _ _ k => by cases k⟩
  cases live with
  | none => exact err h
  | some live =>
  rcases ParseRun.tested hl with ⟨nd,hl⟩ | ⟨_,hl⟩
  rotate_left
  · cases ParseRun.same hl
  simp only at h
  rcases ParseRun.tested h with ⟨y,h⟩ | ⟨y,h⟩
  · peel h with v hv
    exact ⟨_,(ParseRun.same h).symm,fun _ _ k => by cases k; exact ⟨rfl,nd,live,hl,.inl ⟨y,v,hv,rfl⟩⟩⟩
  · rcases ParseRun.tested h with ⟨_,h⟩ | ⟨z,h⟩
    · exact err h
    · exact ⟨_,(ParseRun.same h).symm,fun _ _ k => by cases k; exact ⟨rfl,nd,live,hl,.inr ⟨by simpa using y,by simpa using z,rfl⟩⟩⟩

theorem past_twice (z : List Std.U8) : (z.dropWhile sp).dropWhile sp = z.dropWhile sp := by
  cases e : z.dropWhile sp with
  | nil => rfl
  | cons b r => rw [List.dropWhile_cons,show sp b = false from decide_eq_false (after_spaces e)]; rfl

/-- Where a document ends, and where the next one starts. -/
def Stop (t : Slice Std.U8) (q r : Std.Usize) : Prop :=
  (∃ z, t.val.drop q.val = 45#u8::45#u8::45#u8::z) ∧ r = q ∨
    ∃ z, t.val.drop q.val = 46#u8::46#u8::46#u8::z ∧ q.val < r.val ∧ r.val ≤ t.val.length ∧ ends (raw z) = some (raw (t.val.drop r.val))

/-- The lines of a document. -/
theorem lines_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) (versions : Versions σ) {want : targets.Want} {b : Before}
    {t : Str} (clean : Clean t.val) {root : Bool} {at_ r : Std.Usize} {stub' : Stub} :
    ∀ (m : Nat) (i : Std.Usize) (d : Document) (stub : Stub) (s : Stub.State), t.val.length-i.val < m → i.val ≤ t.val.length → Stands want b d stub s →
      loop (fun (x : Stub × Std.Usize × Document) => document_loop.body (σ := σ) keeper want want.implicit keep t at_ t root x.1 x.2.1 x.2.2) (stub,i,d) = ok (.Ok r,stub') →
      ∃ (es : List Stub.Event) (s' : Stub.State) (d' : Document) (stub1 : Stub) (q : Std.Usize), Many t i (es.flatMap Stub.Event.lines) q ∧ s.run (aim want asked) es = some s' ∧ Stands want b d' stub1 s' ∧ (∀ e ∈ es, e.fine) ∧
        Stop t q r ∧ Settled root d' stub1 stub' := by
  intro m
  induction m with
  | zero => intro i d stub s h; omega
  | succ m ih =>
    intro i d stub s small_ le h run
    rw [loop.eq_1] at run
    peel run with x bx
    unfold document_loop.body at bx
    peel bx with b1 hb1
    have y1 := starts_ok hb1
    rcases ParseRun.tested bx with ⟨c1,bx⟩ | ⟨c1,bx⟩
    · obtain ⟨y,rfl,se⟩ := settled bx
      obtain ⟨rfl,se⟩ := se _ _ (ParseRun.same run)
      exact ⟨[],s,d,stub,i,Many.start le,rfl,h,by simp,.inl ⟨y1.mp c1,rfl⟩,se⟩
    peel bx with b2 hb2
    have y2 := starts_ok hb2
    rcases ParseRun.tested bx with ⟨c2,bx⟩ | ⟨c2,bx⟩
    · obtain ⟨z,ez⟩ := y2.mp c2
      have room := room_ (s := [46#u8,46#u8,46#u8]) (r := z) ez (by simp)
      simp only [List.length_cons,List.length_nil] at room
      peel bx with j hj
      have j_ : j.val = i.val+3 := plus_ (t := t) (n := i) (k := 3#usize) hj (by show i.val+3 ≤ _; omega)
      have z_ : t.val.drop j.val = z := drop_past (s := [46#u8,46#u8,46#u8]) ez (by rw [j_]; rfl)
      obtain ⟨m',run',m1,m2,_,m3⟩ := spaces_run t j (by omega)
      simp only [run',bind_ok,bind_tc_ok] at bx
      have cz : Clean z := z_ ▸ clean.drop _
      rcases ParseRun.tested bx with ⟨c3,bx⟩ | ⟨c3,bx⟩
      · obtain ⟨y,rfl,se⟩ := settled bx
        obtain ⟨rfl,se⟩ := se _ _ (ParseRun.same run)
        have full : m'.val = t.val.length := by rw [c3]; simp [Slice.len]
        refine ⟨[],s,d,stub,i,Many.start le,rfl,h,by simp,.inr ⟨z,ez,by omega,m2,?_⟩,se⟩
        rw [z_,full,List.drop_length] at m3
        rw [ends_is cz,← m3,full,List.drop_length]
        rfl
      peel bx with o got
      cases o with
      | none => obtain rfl := ParseRun.same bx; cases ParseRun.same run
      | some n2 =>
        simp only at bx
        obtain ⟨n1,n3,n4⟩ := line_end_ok clean m2 got
        obtain ⟨y,rfl,se⟩ := settled bx
        obtain ⟨rfl,se⟩ := se _ _ (ParseRun.same run)
        refine ⟨[],s,d,stub,i,Many.start le,rfl,h,by simp,.inr ⟨z,ez,by omega,n3,?_⟩,se⟩
        rw [← n4,ends_is cz,ends_is (clean.drop _),m3,z_,past_twice]
    · peel bx with x1 hx
      obtain ⟨o,d2,stub2⟩ := x1
      cases o with
      | none => obtain rfl := ParseRun.same bx; cases ParseRun.same run
      | some n2 =>
        obtain rfl := ParseRun.same bx
        obtain ⟨es,s1,took,r1,st,fine⟩ := line_ok asks quiet versions h clean le hx
        obtain ⟨es',s',d',stub1,q,many,r2,st',fine',stop,se⟩ := ih n2 d2 stub2 s1 (by have t1 : i.val < n2.val := took.1; have t2 : n2.val ≤ t.val.length := took.2.1; omega) took.2.1 st run
        refine ⟨es++es',s',d',stub1,q,by rw [List.flatMap_append]; exact took.many many,?_,st',?_,stop,se⟩
        · unfold Stub.State.run at r1 r2 ⊢
          rw [List.foldlM_append,r1]; exact r2
        · intro e m
          rcases List.mem_append.mp m with m | m
          · exact fine e m
          · exact fine' e m

/-! The same document for the Lean linker -/

theorem line_length : ∀ (es : List Stub.Event), es.length ≤ (es.flatMap Stub.Event.lines).length
  | [] => Nat.le_refl _
  | e::es => by
    have := line_length es
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    have : 1 ≤ e.lines.length := by cases e <;> simp [Stub.Event.lines]
    omega

/-- The block that a document's lines make. -/
theorem block_ok {a : Stub.Aim} {ver root implicit} {es : List Stub.Event} {s' : Stub.State} (run : (Stub.State.new ver root implicit).run a es = some s') (fine : ∀ e ∈ es, e.fine) (some_ : es ≠ [])
    {node left} (h : readBlock (6*(es.flatMap Stub.Event.lines).length+7) (es.flatMap Stub.Event.lines) = .ok (node,left)) (e : left = []) :
    ∃ tree : Stub.Tree, node = .table tree.rows.reverse ∧ tree.Distinct ∧ Stub.Distinct tree.rows ∧ Stub.Says a s' tree := by
  subst e
  have long := line_length es
  obtain ⟨e,es',rfl⟩ := List.exists_cons_of_ne_nil some_
  -- The first line is a key of the library.
  have first : ∃ k v ls, ((e::es').flatMap Stub.Event.lines) = .row 0 k v::ls := by
    obtain ⟨s1,step,_⟩ := Option.bind_eq_some_iff.mp run
    cases e with
    | row k v => exact ⟨k,some v,_,rfl⟩
    | start k => exact ⟨k,none,_,rfl⟩
    | item => cases step
    | field => cases step
  obtain ⟨k,v,ls,l⟩ := first
  have h : readTable (6*((e::es').flatMap Stub.Event.lines).length+6) 0 [] ((e::es').flatMap Stub.Event.lines) = .ok (node,[]) := by
    rw [l] at h ⊢
    rw [readBlock] at h
    exact h
  have d0 : Stub.Tree.Distinct {} := ⟨⟨List.nodup_nil,fun _ m => by cases m⟩,trivial⟩
  obtain ⟨n,d1,d2,_⟩ := Stub.grow_ok (e::es') _ s' {} _ _ _ run ⟨rfl,rfl⟩ d0 fine (by omega) (Nat.le_refl _) (Nat.le_refl _) (show Stub.resume _ _ _ _ {} _ = _ from h)
  exact ⟨_,n,d1,d2,Stub.run_says _ _ _ _ (Stub.says_new a ver root implicit) fine run⟩

/-! What Bald has found so far -/

/-- What Bald's record of one library says, after these others. -/
structure Placed (lib : Library) (before : List Stub.State) (s : Stub.State) : Prop where
  name_ : s.name = some (CoreLink.named lib.install_name)
  current : Version lib.current_version s.current
  compatibility : Version lib.compatibility_version s.compatibility
  limited : lib.clients = s.limited
  exports : lib.exports.val = (before.flatMap (·.exports)).length
  weak : lib.weak_exports.val = (before.flatMap (·.weak)).length
  threads : lib.thread_local_exports.val = (before.flatMap (·.threads)).length
  reexports : lib.reexported.val = (before.flatMap (·.reexports)).length

/-- What Bald's record of a file says. -/
structure Kept (stub : Stub) (ss : List Stub.State) : Prop where
  exports : names_ stub.lists.exports = ss.flatMap (·.exports)
  weak : names_ stub.lists.weak_exports = ss.flatMap (·.weak)
  threads : names_ stub.lists.thread_local_exports = ss.flatMap (·.threads)
  reexports : stub.lists.reexported.val.map CoreLink.named = ss.flatMap (·.reexports)
  clients : stub.clients.val.map CoreLink.named = (ss.head?.map (·.clients)).getD []
  umbrella : stub.umbrella.map CoreLink.named = ss.head?.bind (·.umbrella)
  count : stub.libraries.val.length = ss.length
  libraries : ∀ i lib s, stub.libraries.val[i]? = some lib → ss[i]? = some s → Placed lib (ss.take i) s

/-- What a document starts with. -/
def beforeOf (stub : Stub) (ss : List Stub.State) : Before :=
  { exports := ss.flatMap (·.exports), weak := ss.flatMap (·.weak), threads := ss.flatMap (·.threads), reexports := ss.flatMap (·.reexports),
    clients := (ss.head?.map (·.clients)).getD [], umbrella := ss.head?.bind (·.umbrella), libraries := stub.libraries.val }

theorem new_ok {want : targets.Want} {stub : Stub} {ss : List Stub.State} (k : Kept stub ss) {ver : Std.U32} {root implicit : Bool} (r : root = ss.isEmpty) {d}
    (h : Document.new stub.lists ver root implicit = ok d) : Stands want (beforeOf stub ss) d stub (.new ver.val root implicit) := by
  unfold Document.new at h
  peel h with e he
  obtain rfl := ParseRun.same h
  have len {α β} {v : alloc.vec.Vec α} {f : α → β} {l : List β} (e : v.val.map f = l) : (alloc.vec.Vec.len v).val = l.length := by rw [← e]; simp [alloc.vec.Vec.len]
  refine { version := rfl, root := rfl, implicit := rfl, targets := trivial, platform := rfl, named := ⟨rfl,fun _ x => by cases x⟩, current := rfl, compatibility := rfl,
           exports := ?_, weak := ?_, threads := ?_, reexports := ?_, clients := ?_, umbrella := ?_, limited := rfl, fixed := rfl, section_ := rfl, opened := rfl,
           dash := (fun x => by cases x), column := (fun x => by cases x), first := rfl, live := rfl, counts := rfl,
           starts_ := ⟨len k.exports,len k.weak,len k.threads,len k.reexports⟩, libraries := rfl }
  · exact k.exports.trans (List.append_nil _).symm
  · exact k.weak.trans (List.append_nil _).symm
  · exact k.threads.trans (List.append_nil _).symm
  · exact k.reexports.trans (List.append_nil _).symm
  · exact k.clients.trans (List.append_nil _).symm
  · rw [k.umbrella]
    show _ = if root then none else _
    subst r
    cases ss <;> rfl

theorem kept_live {want : targets.Want} {stub stub1 : Stub} {ss : List Stub.State} (k : Kept stub ss) {d : Document} {s : Stub.State} (st : Stands want (beforeOf stub ss) d stub1 s)
    (r : s.root = ss.isEmpty) (nd : d.named = true) (cl : s.root = false → s.clients = []) {v} (push : alloc.vec.Vec.push stub1.libraries d.library = ok v) : Kept { stub1 with libraries := v } (ss++[s]) := by
  have v_ := pushed_ok push
  rw [st.libraries] at v_
  have v_ : v.val = stub.libraries.val++[d.library] := v_
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [List.flatMap_append,List.flatMap_singleton]; exact st.exports
  · rw [List.flatMap_append,List.flatMap_singleton]; exact st.weak
  · rw [List.flatMap_append,List.flatMap_singleton]; exact st.threads
  · rw [List.flatMap_append,List.flatMap_singleton]; exact st.reexports
  · refine st.clients.trans ?_
    cases ss with
    | nil => simp [beforeOf]
    | cons x xs => rw [cl (by rw [r]; rfl)]; simp [beforeOf]
  · refine st.umbrella.trans ?_
    rw [r]
    cases ss <;> simp [beforeOf]
  · show v.val.length = _
    rw [v_,List.length_append,List.length_append,k.count]; rfl
  · intro i lib s' h1 h2
    have h1 : v.val[i]? = some lib := h1
    rw [v_] at h1
    rcases Nat.lt_or_ge i ss.length with lt | ge
    · rw [List.getElem?_append_left (by rw [k.count]; exact lt)] at h1
      rw [List.getElem?_append_left lt] at h2
      rw [List.take_append_of_le_length (Nat.le_of_lt lt)]
      exact k.libraries i lib s' h1 h2
    · rw [List.getElem?_append_right (by rw [k.count]; exact ge),k.count] at h1
      rw [List.getElem?_append_right ge] at h2
      have i0 : i-ss.length = 0 := by
        have := (List.getElem?_eq_some_iff.mp h2).1
        simp at this; omega
      rw [i0] at h1 h2
      cases h1; cases h2
      rw [List.take_append_of_le_length (by omega),List.take_of_length_le ge]
      obtain ⟨w,e⟩ := Option.isSome_iff_exists.mp (st.named.1.symm.trans nd)
      exact ⟨by rw [e,st.named.2 w e],st.current,st.compatibility,st.limited,st.starts_.1,st.starts_.2.1,st.starts_.2.2.1,st.starts_.2.2.2⟩

theorem kept_dead {want : targets.Want} {stub stub1 : Stub} {ss : List Stub.State} (k : Kept stub ss) {d : Document} {s : Stub.State} (st : Stands want (beforeOf stub ss) d stub1 s)
    (r : s.root = false) (cl : s.clients = []) (no : s.exports = [] ∧ s.weak = [] ∧ s.threads = [] ∧ s.reexports = []) : Kept stub1 ss := by
  obtain ⟨n1,n2,n3,n4⟩ := no
  have e1 := st.exports; have e2 := st.weak; have e3 := st.threads; have e4 := st.reexports; have e5 := st.clients; have e6 := st.umbrella
  rw [n1,List.append_nil] at e1
  rw [n2,List.append_nil] at e2
  rw [n3,List.append_nil] at e3
  rw [n4,List.append_nil] at e4
  rw [cl,List.append_nil] at e5
  rw [r] at e6
  have l := st.libraries
  exact ⟨e1,e2,e3,e4,e5,e6,by rw [l]; exact k.count,by rw [l]; exact k.libraries⟩

/-! The text around a document -/

theorem separator {size f : Nat} {acc : List Line} {b z : Bytes} {x : UInt8} (e : b = x::x::x::z) (hx : x = 45 ∨ x = 46) : readLines size (f+1) acc b = .ok (acc.reverse,b) := by
  subst e
  rcases hx with rfl | rfl <;> · rw [readLines] <;> [rfl; (intro h; cases h)]

theorem opens {size f : Nat} (big : size > 0) {docs : List (String × Node)} {z : Bytes} :
    readDocuments_ size (f+1) none docs (45::45::45::z) = readDocuments_ size f (some (tagIn z)) docs ((z.dropWhile (· != 10)).drop 1) := by
  obtain ⟨k,rfl⟩ : ∃ k, size = k+1 := ⟨size-1,by omega⟩
  rw [readDocuments_,separator rfl (.inl rfl)]
  rfl

/-- A document from its first line on. -/
theorem document_text {t : Slice Std.U8} {i n q r : Std.Usize} {ver : Nat} {z} (at_ : t.val.drop i.val = 45#u8::45#u8::45#u8::z)
    (tag : tagIn (raw (t.val.drop (i.val+3))) = tagOf ver) (rest : ((raw (t.val.drop (i.val+3))).dropWhile (· != 10)).drop 1 = raw (t.val.drop n.val))
    {ls : List Line} (many : Many t n ls q) (some_ : ls ≠ []) (stop : Stop t q r) {size : Nat} (big : size > t.val.length) {f : Nat} {docs out}
    (h : readDocuments_ size (f+2) none docs (raw (t.val.drop i.val)) = .ok out) :
    ∃ f' ≥ f, ∃ node left, readBlock (6*ls.length+7) ls = .ok (node,left) ∧ left = [] ∧ readDocuments_ size f' none ((tagOf ver,node)::docs) (raw (t.val.drop r.val)) = .ok out := by
  have z_ : t.val.drop (i.val+3) = z := drop_past (s := [45#u8,45#u8,45#u8]) at_ rfl
  rw [z_] at tag rest
  rw [at_,show raw (45#u8::45#u8::45#u8::z) = 45::45::45::raw z from rfl,opens (by omega),tag,rest,readDocuments_] at h
  obtain ⟨_,q2,k,k1,many⟩ := many
  obtain ⟨g,hg⟩ : ∃ g, size = g+1+k := ⟨size-1-k,by omega⟩
  have lines_ : ∀ {x : UInt8} {y : Bytes}, raw (t.val.drop q.val) = x::x::x::y → (x = 45 ∨ x = 46) → readLines size size [] (raw (t.val.drop n.val)) = .ok (ls,raw (t.val.drop q.val)) := by
    intro x y e hx
    have := many size big (g+1) []
    rw [← hg] at this
    rw [this,separator e hx]
    simp
  have ne : ls.isEmpty = false := by cases ls <;> simp_all
  rcases stop with ⟨⟨y,e⟩,same_⟩ | ⟨y,e,_,_,goes⟩
  · have e : raw (t.val.drop q.val) = 45::45::45::raw y := by rw [e]; rfl
    rw [lines_ e (.inl rfl)] at h
    simp only [bind_ok_] at h
    rw [ne] at h
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨⟨node,left⟩,h1,h⟩ := Stub.ok_split h
    obtain ⟨_,h2,h⟩ := Stub.ok_split h
    refine ⟨f+1,by omega,node,left,h1,by simpa using Stub.ok_require h2,?_⟩
    rw [same_]
    rw [e] at h ⊢
    rw [opens (by omega)]
    exact h
  · have e : raw (t.val.drop q.val) = 46::46::46::raw y := by rw [e]; rfl
    rw [lines_ e (.inr rfl)] at h
    simp only [bind_ok_] at h
    rw [ne] at h
    simp only [Bool.false_eq_true,ite_false] at h
    obtain ⟨⟨node,left⟩,h1,h⟩ := Stub.ok_split h
    obtain ⟨_,h2,h⟩ := Stub.ok_split h
    refine ⟨f,Nat.le_refl _,node,left,h1,by simpa using Stub.ok_require h2,?_⟩
    rw [e] at h
    obtain ⟨docs',h3,h⟩ := Stub.ok_split h
    cases h3
    split at h
    · rename_i x; injection x with x _; exact absurd x (by decide)
    · rename_i x
      injection x with _ x; injection x with _ x; injection x with _ x
      subst x
      rw [goes] at h
      exact h
    · rename_i x; exact absurd rfl (x _ _ _ _)

/-- One document, for Bald and for the Lean linker. -/
structure Document_ (asked : String → Bool) (want : targets.Want) (ss : List Stub.State) (node : Node) (ver : Nat) (s : Stub.State) (tree : Stub.Tree) (live : Bool) : Prop where
  versions : ver = 1 ∨ ver = 2 ∨ ver = 3 ∨ ver = 4
  version : s.version = ver
  root : s.root = ss.isEmpty
  implicit : s.implicit = (want.implicit || !ss.isEmpty)
  node : node = .table tree.rows.reverse
  distinct : tree.Distinct ∧ Stub.Distinct tree.rows
  said : Stub.Says (aim want asked) s tree
  live : s.here (aim want asked) = some live

theorem document_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) (versions : Versions σ) {want : targets.Want}
    {t : Str} (clean : Clean t.val) {i r : Std.Usize} {stub stub' : Stub} {ss : List Stub.State} (k : Kept stub ss)
    (run : document (σ := σ) keeper stub want keep t i = ok (.Ok r,stub')) :
    i.val+3 < r.val ∧ r.val ≤ t.val.length ∧ ∃ ss', Kept stub' ss' ∧ ∀ size > t.val.length, ∀ f docs out, readDocuments_ size (f+2) none docs (raw (t.val.drop i.val)) = .ok out →
      ∃ f' ≥ f, ∃ node ver s tree live, Document_ asked want ss node ver s tree live ∧ ss' = (if live then ss++[s] else ss) ∧ (live = false → ss ≠ []) ∧
        readDocuments_ size f' none ((tagOf ver,node)::docs) (raw (t.val.drop r.val)) = .ok out := by
  unfold document at run
  peel run with tt et
  obtain rfl : t = tt := ParseRun.same et
  peel run with b1 hb
  have y1 := starts_ok hb
  rcases ParseRun.tested run with ⟨c1,run⟩ | ⟨_,run⟩
  rotate_left
  · cases ParseRun.same run
  obtain ⟨z,at_⟩ := y1.mp c1
  have room := room_ (s := [45#u8,45#u8,45#u8]) (r := z) at_ (by simp)
  simp only [List.length_cons,List.length_nil] at room
  peel run with o hh
  cases o with
  | none => cases ParseRun.same run
  | some p =>
  obtain ⟨ver,n⟩ := p
  obtain ⟨v_,n1,n2,tag,rest⟩ := header_ok clean (by omega) hh
  simp only at run
  peel run with root hr
  peel run with impl hi
  peel run with d hd
  have root_ : root = ss.isEmpty := by
    have := ParseRun.same hr
    rw [← this]
    have c := k.count
    show decide (stub.libraries.length = 0) = _
    rw [show stub.libraries.length = ss.length from c]
    cases ss <;> simp
  have impl_ : impl = (want.implicit || !ss.isEmpty) := by
    rcases ParseRun.tested hi with ⟨x,y⟩ | ⟨x,y⟩
    · rw [← ParseRun.same y,x]; rfl
    · rw [← ParseRun.same y,Bool.eq_false_iff.mpr x,← root_]; cases root <;> simp
  have st := new_ok (want := want) k root_ hd
  obtain ⟨es,s,d',stub1,q,many,rr,st',fine,stop,nd,live,hl,out_⟩ := lines_ok asks quiet versions clean (t.val.length-n.val+1) n d stub _ (by omega) n2 st run
  have some_ : es ≠ [] := by
    rintro rfl
    cases rr
    have := st'.named.1.symm.trans nd
    cases this
  have some_' : es.flatMap Stub.Event.lines ≠ [] := by
    intro e
    have := line_length es
    rw [e] at this
    exact some_ (List.eq_nil_of_length_eq_zero (by simpa using this))
  have said := Stub.run_says es _ s {} (Stub.says_new (aim want asked) ver.val root impl) fine rr
  obtain ⟨v1,v2,v3⟩ := Stub.run_same es _ s {} (Stub.says_new (aim want asked) ver.val root impl) fine rr
  have here_ : s.here (aim want asked) = some live := here_ok st' hl
  have root2 : s.root = ss.isEmpty := v2.trans root_
  have client_ : s.root = false → s.clients = [] := fun x => by rw [said.clients,x]; rfl
  have bound : i.val+3 < r.val ∧ r.val ≤ t.val.length := by
    obtain ⟨m1,m2,_⟩ := many
    rcases stop with ⟨_,rfl⟩ | ⟨_,_,s1,s2,_⟩ <;> omega
  refine ⟨bound.1,bound.2,if live then ss++[s] else ss,?_,?_⟩
  · rcases out_ with ⟨rfl,v,push,rfl⟩ | ⟨rfl,r0,rfl⟩
    · exact kept_live k st' root2 nd client_ push
    · have r1 : s.root = false := v2.trans r0
      exact kept_dead k st' r1 (client_ r1) (Stub.dead_says said (by rw [here_]; simp))
  · intro size big f docs out h
    obtain ⟨f',ge,node,left,b1,b2,h⟩ := document_text at_ tag rest many some_' stop big h
    obtain ⟨tree,nn,d1,d2,d3⟩ := block_ok rr fine some_ b1 b2
    refine ⟨f',ge,node,ver.val,s,tree,live,⟨v_,v1,root2,v3.trans impl_,nn,⟨d1,d2⟩,d3,here_⟩,rfl,fun x => ?_,h⟩
    rcases out_ with ⟨y,_⟩ | ⟨_,r0,_⟩
    · rw [x] at y; cases y
    · rw [root_] at r0; rintro rfl; cases r0

#print axioms new_ok
end bald_macho_tbd_lines
