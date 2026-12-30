import TbdDocument

/-! A whole text stub: Bald's reader of ordinary ones finds the same libraries as the Lean linker. -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ]

/-- The documents of a file, one after the other. The states are of the libraries that are for the link. -/
def Series (asked : String → Bool) (want : targets.Want) : List Stub.State → List (String × Node) → List Stub.State → Prop
  | ss, [], ss' => ss' = ss
  | ss, (tag,node)::ds, ss' => ∃ ver s tree live, Document_ asked want ss node ver s tree live ∧ tag = tagOf ver ∧ (live = false → ss ≠ []) ∧ Series asked want (if live then ss++[s] else ss) ds ss'

theorem read_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) (versions : Versions σ) {want : targets.Want}
    {t : Str} (clean : Clean t.val) {stub' : Stub} : ∀ (m : Nat) (i : Std.Usize) (stub : Stub) (ss : List Stub.State), t.val.length-i.val < m → i.val ≤ t.val.length → Kept stub ss →
      loop (fun (x : Stub × Std.Usize) => read_loop.body (σ := σ) keeper want t want.implicit keep t x.1 x.2) (stub,i) = ok (.Ok stub') →
      ∃ ss', Kept stub' ss' ∧ ∀ size > t.val.length, ∀ f > t.val.length-i.val, ∀ docs out, readDocuments_ size f none docs (raw (t.val.drop i.val)) = .ok out →
        ∃ ds, out = docs.reverse++ds ∧ Series asked want ss ds ss' := by
  intro m
  induction m with
  | zero => intro i stub ss h; omega
  | succ m ih =>
    intro i stub ss small_ le k run
    rw [loop.eq_1] at run
    peel run with x bx
    unfold read_loop.body at bx
    rcases ParseRun.tested bx with ⟨c,bx⟩ | ⟨c,bx⟩
    · have c : i.val < t.val.length := by have c : i.val < (Slice.len t).val := c; simpa [Slice.len] using c
      peel bx with y hy
      obtain ⟨r,stub1⟩ := y
      cases r with
      | Err => obtain rfl := ParseRun.same bx; cases ParseRun.same run
      | Ok n =>
        obtain rfl := ParseRun.same bx
        obtain ⟨n1,n2,ss1,k1,lean⟩ := document_ok asks quiet versions clean k hy
        have n1 : i.val+3 < n.val := n1
        obtain ⟨ss2,k2,lean2⟩ := ih n stub1 ss1 (by omega) n2 k1 run
        refine ⟨ss2,k2,fun size big f hf docs out h => ?_⟩
        obtain ⟨g,rfl⟩ : ∃ g, f = g+2 := ⟨f-2,by omega⟩
        obtain ⟨f',ge,node,ver,s,tree,live,doc,s1,nl,h⟩ := lean size big g docs out h
        obtain ⟨ds,e,ser⟩ := lean2 size big f' (by omega) _ out h
        exact ⟨(tagOf ver,node)::ds,by rw [e]; simp,ver,s,tree,live,doc,rfl,nl,s1 ▸ ser⟩
    · have c : ¬ i.val < t.val.length := by have c : ¬ i.val < (Slice.len t).val := c; simpa [Slice.len] using c
      obtain rfl := ParseRun.same bx
      cases ParseRun.same run
      refine ⟨ss,k,fun size big f hf docs out h => ⟨[],?_,rfl⟩⟩
      obtain ⟨g,rfl⟩ : ∃ g, f = g+1 := ⟨f-1,by omega⟩
      rw [List.drop_eq_nil_of_le (by omega),readDocuments_,show raw [] = [] from rfl,readLines] at h
      cases h
      simp

/-! What it means for the libraries -/

/-- The link that Bald reads for is the one that the Lean linker reads for. -/
structure Aimed (want : targets.Want) (link : MachoLink.Wanted) : Prop where
  cpu : S want.cpu = MachoLink.Read.archName link.arch
  platform : MachoLink.Read.platformNames.lookup (S want.platform) = some link.platform

theorem choose_ok {asked want link} (aimed : Aimed want link) {ss node ver s tree live} (d : Document_ asked want ss node ver s tree live) {st : MachoLink.Read.Stub}
    (run : MachoLink.Read.readTagged (tagOf ver,node) = .ok st) (path : String) :
    (live = true ↔ (st.choose path link s.implicit).isSome = true) ∧ ∀ l, st.choose path link s.implicit = some l → Stub.Agrees (aim want asked) s l := by
  have fit : Stub.Fitting link (aim want asked) := ⟨aimed.cpu,aimed.platform⟩
  have live_ : (live = true) = (s.here (aim want asked) = some true) := by rw [d.live]; simp
  rw [live_]
  have node_ := d.node
  subst node_
  have v := d.version
  rcases d.versions with rfl | rfl | rfl | rfl
  · exact Stub.choose_old fit d.said d.distinct.1 d.distinct.2 (by rw [v]; simp) (by rw [v]; exact run) path
  · exact Stub.choose_old fit d.said d.distinct.1 d.distinct.2 (by rw [v]; simp) (by rw [v]; exact run) path
  · exact Stub.choose_old fit d.said d.distinct.1 d.distinct.2 (by rw [v]; simp) (by rw [v]; exact run) path
  · have run : (match (Node.table tree.rows.reverse).get? "tbd-version" with
      | some (.text "4") => MachoLink.Read.readFour (.table tree.rows.reverse)
      | _ => throw "expected version 4 of a stub") = .ok st := run
    split at run
    · rename_i e
      exact Stub.choose_four fit d.said d.distinct.1 d.distinct.2 v (by rw [← Stub.look_reverse d.distinct.2]; exact e) run path
    · cases run

/-- The Lean linker keeps the libraries that Bald keeps. -/
theorem series_ok {asked want link} (aimed : Aimed want link) (path : String) : ∀ {ds : List (String × Node)} {ss ss' : List Stub.State} {sts}, Series asked want ss ds ss' → ss ≠ [] →
    ds.mapM MachoLink.Read.readTagged = Except.ok sts → ∃ more, ss' = ss++more ∧ List.Forall₂ (Stub.Agrees (aim want asked)) more (sts.filterMap (·.choose path link true)) := by
  intro ds
  induction ds with
  | nil => intro ss ss' sts h _ run; cases h; cases run; exact ⟨[],by simp,.nil⟩
  | cons d ds ih =>
    intro ss ss' sts h some_ run
    obtain ⟨tag,node⟩ := d
    obtain ⟨ver,s,tree,live,doc,rfl,_,ser⟩ := h
    obtain ⟨st,sts',e1,e2,rfl⟩ := Stub.mapM_cons_ok run
    obtain ⟨c1,c2⟩ := choose_ok aimed doc e1 path
    have impl : s.implicit = true := by rw [doc.implicit]; cases ss <;> simp_all
    rw [impl] at c1 c2
    cases live with
    | true =>
      obtain ⟨l,hl⟩ := Option.isSome_iff_exists.mp (c1.mp rfl)
      obtain ⟨more,e,all⟩ := ih ser (by simp) e2
      refine ⟨s::more,by rw [e]; simp,?_⟩
      rw [List.filterMap_cons,hl]
      exact .cons (c2 l hl) all
    | false =>
      obtain ⟨more,e,all⟩ := ih ser some_ e2
      refine ⟨more,e,?_⟩
      have : st.choose path link true = none := by
        cases x : st.choose path link true with
        | none => rfl
        | some => rw [x] at c1; exact absurd (c1.mpr rfl) (by simp)
      rw [List.filterMap_cons,this]
      exact all

/-! The result -/

/-- The part of a list from `i` up to the next library's. -/
def owned (names : List String) (starts : Library → Std.Usize) (stub : Stub) (i : Nat) (lib : Library) : List String :=
  part names (starts lib).val ((stub.libraries.val[i+1]?.map fun l => (starts l).val).getD names.length)

/-- Bald and the Lean linker say the same about a library. Bald only keeps the `asked` names. -/
structure SameLibrary (asked : String → Bool) (stub : Stub) (i : Nat) (lib : Library) (l : MachoLink.Library) : Prop where
  name_ : CoreLink.named lib.install_name = l.installName
  current : lib.current_version.val = l.current
  compatibility : lib.compatibility_version.val = l.compatibility
  exports : ∀ x, x ∈ owned (names_ stub.lists.exports) (·.exports) stub i lib ↔ asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x
  weak : ∀ x, x ∈ owned (names_ stub.lists.weak_exports) (·.weak_exports) stub i lib ↔ ∃ y ∈ l.exports.toList, y.name = x ∧ y.weak = true
  threads : ∀ x, x ∈ owned (names_ stub.lists.thread_local_exports) (·.thread_local_exports) stub i lib ↔ asked x = true ∧ ∃ y ∈ l.exports.toList, y.name = x ∧ y.threadLocal = true
  reexports : ∀ x, x ∈ owned (stub.lists.reexported.val.map CoreLink.named) (·.reexported) stub i lib ↔ x ∈ l.reexports
  clients : l.clients ≠ [] → lib.clients = true

/-- They say the same about a file. The clients and the umbrella are those of its first library. -/
structure SameFile (asked : String → Bool) (stub : Stub) (ls : List MachoLink.Library) : Prop where
  count : stub.libraries.val.length = ls.length
  libraries : ∀ i lib l, stub.libraries.val[i]? = some lib → ls[i]? = some l → SameLibrary asked stub i lib l
  clients : ∀ l ∈ ls.head?, ∀ x, x ∈ stub.clients.val.map CoreLink.named ↔ x ∈ l.clients
  umbrella : ∀ l ∈ ls.head?, stub.umbrella.map CoreLink.named = l.umbrella

theorem part_flat {f : Stub.State → List String} {ss : List Stub.State} {i : Nat} {s} (h : ss[i]? = some s) {j} (e : j = ((ss.take (i+1)).flatMap f).length) :
    part (ss.flatMap f) ((ss.take i).flatMap f).length j = f s := by
  obtain ⟨lt,hs⟩ := List.getElem?_eq_some_iff.mp h
  subst e
  have t1 : (ss.take (i+1)).flatMap f = (ss.take i).flatMap f++f s := by rw [List.take_succ_eq_append_getElem lt,hs]; simp
  have : ss.flatMap f = (ss.take i).flatMap f++(f s++(ss.drop (i+1)).flatMap f) := by
    rw [← List.append_assoc,← t1,← List.flatMap_append,List.take_append_drop]
  rw [t1,this]
  unfold part
  rw [List.length_append,List.drop_left,Nat.add_sub_cancel_left,List.take_left]

theorem kept_same {asked want} {stub : Stub} {ss : List Stub.State} (k : Kept stub ss) (r : ∀ s ∈ ss.head?, s.root = true) {ls : List MachoLink.Library}
    (all : List.Forall₂ (Stub.Agrees (aim want asked)) ss ls) : SameFile asked stub ls := by
  have next_ {f : Stub.State → List String} {g : Library → Std.Usize} {names : List String} (e : names = ss.flatMap f) (place : ∀ lib before s, Placed lib before s → (g lib).val = (before.flatMap f).length)
      {i lib s} (h1 : stub.libraries.val[i]? = some lib) (h2 : ss[i]? = some s) : owned names g stub i lib = f s := by
    unfold owned
    rw [place lib _ s (k.libraries i lib s h1 h2),e]
    refine part_flat h2 ?_
    cases x : stub.libraries.val[i+1]? with
    | none =>
      have : ss.length ≤ i+1 := by rw [← k.count]; exact List.getElem?_eq_none_iff.mp x
      rw [List.take_of_length_le this]; rfl
    | some lib' =>
      have lt : i+1 < ss.length := by rw [← k.count]; exact (List.getElem?_eq_some_iff.mp x).1
      exact place lib' _ _ (k.libraries _ lib' _ x (List.getElem?_eq_getElem lt))
  refine ⟨k.count.trans all.length_eq,?_,?_,?_⟩
  · intro i lib l h1 h2
    have lt : i < ss.length := by rw [all.length_eq]; exact (List.getElem?_eq_some_iff.mp h2).1
    have h3 : ss[i]? = some ss[i] := List.getElem?_eq_getElem lt
    have p := k.libraries i lib _ h1 h3
    have ag : Stub.Agrees (aim want asked) ss[i] l := by
      have := all.get (i := i) lt (by rw [← all.length_eq]; exact lt)
      rw [show l = ls[i]'(by rw [← all.length_eq]; exact lt) from (List.getElem?_eq_some_iff.mp h2).2.symm]
      exact this
    have ver {v : Std.U32} {o n} (a : Version v o) (b : Stub.Given o n) : v.val = n := by
      cases o with
      | none => exact Eq.trans a (Eq.symm b)
      | some w => exact a n b
    refine ⟨Option.some.inj (p.name_.symm.trans ag.name_),ver p.current ag.current,ver p.compatibility ag.compatibility,?_,?_,?_,?_,fun x => p.limited.trans (ag.limited x)⟩
    · rw [next_ k.exports (fun _ _ _ p => p.exports) h1 h3]; exact ag.exports
    · rw [next_ k.weak (fun _ _ _ p => p.weak) h1 h3]; exact ag.weak
    · rw [next_ k.threads (fun _ _ _ p => p.threads) h1 h3]; exact ag.threads
    · rw [next_ k.reexports (fun _ _ _ p => p.reexports) h1 h3]; exact ag.reexports
  · intro l m
    cases all with
    | nil => cases m
    | cons a _ => cases m; rw [k.clients]; exact a.clients (r _ rfl)
  · intro l m
    cases all with
    | nil => cases m
    | cons a _ => cases m; rw [k.umbrella]; exact a.umbrella (r _ rfl)

/-! From the bytes of a file -/

theorem memchr3_none {x y z : Std.U8} {s : Slice Std.U8} (h : memchr_1.memchr.memchr3 x y z s = ok none) : ∀ b ∈ s.val, b ≠ x ∧ b ≠ y ∧ b ≠ z := by
  unfold memchr_1.memchr.memchr3 at h
  split at h
  · simp at h
  · rename_i no
    have no : s.val.findIdx (fun b => b == x || b == y || b == z) = s.val.length := Nat.le_antisymm List.findIdx_le_length (by omega)
    intro b m
    simpa [and_assoc] using List.findIdx_eq_length.mp no b m

theorem default_ok {stub : Stub} (h : Stub.Insts.CoreDefaultDefault.default = ok stub) : Kept stub [] := by
  have : Stub.Insts.CoreDefaultDefault.default = ok { lists := { exports := alloc.vec.Vec.new _, weak_exports := alloc.vec.Vec.new _, thread_local_exports := alloc.vec.Vec.new _, reexported := alloc.vec.Vec.new _ }, libraries := alloc.vec.Vec.new _, clients := alloc.vec.Vec.new _, umbrella := none } := by
    simp [Stub.Insts.CoreDefaultDefault.default,Lists.Insts.CoreDefaultDefault.default,alloc.vec.Vec.Insts.CoreDefaultDefault.default,core.option.Option.Insts.CoreDefaultDefault.default]
  obtain rfl := ParseRun.same (this.symm.trans h)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun i lib s x => by simp [alloc.vec.Vec.new] at x⟩

theorem starts_dash {K : Type} {keeper : Keep K} {keep : K} {want : targets.Want} {t : Str} {stub stub' : Stub}
    (run : loop (fun (x : Stub × Std.Usize) => read_loop.body (σ := σ) keeper want t want.implicit keep t x.1 x.2) (stub,0#usize) = ok (.Ok stub')) : t.val = [] ∨ ∃ r, t.val = 45#u8::r := by
  rw [loop.eq_1] at run
  peel run with x bx
  unfold read_loop.body at bx
  rcases ParseRun.tested bx with ⟨_,bx⟩ | ⟨c,_⟩
  · peel bx with y hy
    obtain ⟨r,stub1⟩ := y
    cases r with
    | Err => obtain rfl := ParseRun.same bx; cases ParseRun.same run
    | Ok n =>
      unfold document at hy
      peel hy with tt et
      obtain rfl : t = tt := ParseRun.same et
      peel hy with b1 hb
      rcases ParseRun.tested hy with ⟨c1,_⟩ | ⟨_,hy⟩
      · obtain ⟨r,e⟩ := (starts_ok hb).mp c1
        exact .inr ⟨_,e⟩
      · cases ParseRun.same hy
  · have c : ¬ 0 < (Slice.len t).val := c
    exact .inl (List.eq_nil_of_length_eq_zero (by simpa [Slice.len] using c))

/-- The libraries of a file that the Lean linker keeps. -/
theorem chosen_ok {path : String} {link : MachoLink.Wanted} {b : ByteArray} {implicit : Bool} {libs} (lean : MachoLink.Library.readStub path link b implicit = .ok libs) :
    ∃ st sts l, MachoLink.Read.readStubs b = .ok (st::sts) ∧ st.choose path link implicit = some l ∧ libs.toList = l::sts.filterMap (·.choose path link true) := by
  have lean : (do
      let main::others ← MachoLink.Read.readStubs b | throw "empty stub"
      let some main := main.choose path link implicit | throw s!"{main.installName} is not for {MachoLink.Read.archName link.arch} on platform {link.platform}"
      return #[main]++(others.filterMap (·.choose path link true)).toArray : CoreLink.Result (Array MachoLink.Library)) = .ok libs := by
    unfold MachoLink.Library.readStub CoreLink.label at lean
    generalize (do
      let main::others ← MachoLink.Read.readStubs b | throw "empty stub"
      let some main := main.choose path link implicit | throw s!"{main.installName} is not for {MachoLink.Read.archName link.arch} on platform {link.platform}"
      return #[main]++(others.filterMap (·.choose path link true)).toArray : CoreLink.Result (Array MachoLink.Library)) = x at lean ⊢
    cases x with
    | ok => exact lean
    | error => cases lean
  obtain ⟨sts,h1,lean⟩ := Stub.ok_split lean
  cases sts with
  | nil => cases lean
  | cons st sts =>
  cases x : st.choose path link implicit with
  | none => simp only [x] at lean; cases lean
  | some l =>
  simp only [x] at lean
  cases lean
  exact ⟨st,sts,l,h1,x,by simp⟩

/-- Bald and the Lean linker find the same libraries in a text stub, if Bald's reader of ordinary ones takes it and the Lean linker does too. -/
theorem stub_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) (versions : Versions σ) {want : targets.Want} {link : MachoLink.Wanted}
    (aimed : Aimed want link) {t : Str} {stub : Stub} (run : read (σ := σ) keeper t want keep = ok (.Ok stub)) {b : ByteArray} (text : b.data.toList = raw t.val) (path : String) {libs}
    (lean : MachoLink.Library.readStub path link b want.implicit = .ok libs) : SameFile asked stub libs.toList := by
  unfold read at run
  peel run with tt et
  obtain rfl : t = tt := ParseRun.same et
  peel run with o ho
  cases o with
  | some => cases ParseRun.same run
  | none =>
  simp only at run
  peel run with stub0 h0
  have clean : Clean t.val := fun b m => by
    obtain ⟨x,y,z⟩ := memchr3_none ho b m
    exact ⟨y,x,z⟩
  have dash := starts_dash run
  obtain ⟨ss,k,all⟩ := read_ok asks quiet versions clean (t.val.length+1) 0#usize stub0 [] (by omega) (Nat.zero_le _) (default_ok h0) run
  obtain ⟨st,sts',l,h1,x,e_⟩ := chosen_ok lean
  -- It isn't JSON.
  have open_ : (MachoLink.Read.opening b == '{') = false := by
    unfold MachoLink.Read.opening
    rw [text]
    rcases dash with e | ⟨r,e⟩
    · rw [e]; decide
    · rw [e,raw_cons,List.map_cons,List.dropWhile_cons,show (Char.ofNat (toU 45#u8).toNat).isWhitespace = false by decide]; simp only [Bool.false_eq_true,ite_false,List.headD_cons]; decide
  unfold MachoLink.Read.readStubs at h1
  rw [open_] at h1
  simp only [Bool.false_eq_true,ite_false] at h1
  obtain ⟨docs,h2,h1⟩ := Stub.ok_split h1
  unfold readDocuments at h2
  have cr : (raw t.val).contains 13 = false := by
    cases x : (raw t.val).contains 13 with
    | false => rfl
    | true =>
      obtain ⟨y,m,e⟩ := List.mem_map.mp (show 13 ∈ t.val.map toU from List.contains_iff_mem.mp x)
      exact absurd (toU_inj (show toU y = toU 13#u8 from e)) (clean y m).2.2
  rw [text] at h2
  simp only [cr,Bool.false_eq_true,ite_false] at h2
  obtain ⟨_,_,h2⟩ := Stub.ok_split h2
  have len : (raw t.val).length = t.val.length := by simp [raw]
  obtain ⟨ds,e,ser⟩ := all _ (by rw [len]; omega) _ (by rw [len]; omega) [] docs h2
  obtain rfl : docs = ds := by simpa using e
  cases docs with
  | nil => cases h1
  | cons d ds =>
  obtain ⟨tag,node⟩ := d
  obtain ⟨ver,s,tree,live,doc,rfl,some_,ser⟩ := ser
  obtain ⟨_,_,e1,e2,e3⟩ := Stub.mapM_cons_ok h1
  cases e3
  have impl : s.implicit = want.implicit := by rw [doc.implicit]; simp
  obtain ⟨c1,c2⟩ := choose_ok aimed doc e1 path
  rw [impl,x] at c1 c2
  obtain rfl := c1.mpr rfl
  obtain ⟨more,e,all2⟩ := series_ok aimed path ser (by simp) e2
  have ss_ : ss = s::more := by rw [e]; simp
  subst ss_
  rw [e_]
  exact kept_same k (fun s' m => by cases m; exact doc.root) (.cons (c2 l rfl) all2)
#print axioms stub_ok
end bald_macho_tbd_lines
