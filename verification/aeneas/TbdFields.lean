import TbdWords

/-! One line of a text stub: Bald's reader does what its model does (`Stub.State.step`). -/
open Aeneas Aeneas.Std Result ControlFlow
namespace bald_macho_tbd_lines
open SliceScan RustText MachoLink.Yaml MachoLink.Bald
open bald_macho_tbd_syntax.schema (SymbolKey Section)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000

def sectionName : Section → String
  | .Root => ""
  | .Exports => "exports"
  | .Reexports => "reexports"
  | .Undefineds => "undefineds"
  | .AllowableClients => "allowable-clients"
  | .ReexportedLibraries => "reexported-libraries"
  | .ParentUmbrella => "parent-umbrella"
  | .Uuids => "uuids"

/-- What the documents before this one have added. -/
structure Before where
  exports : List String
  weak : List String
  threads : List String
  reexports : List String
  clients : List String
  umbrella : Option String
  libraries : List bald_macho_tbd_lines.Library

/-- What a list of targets is for. -/
def Found (want : targets.Want) (implicit : Bool) (m : targets.Match) (ws : List String) : Prop :=
  m.any = !ws.isEmpty ∧ m.cpu = ws.any (hasCpu (S want.cpu)) ∧ m.exact = ws.any (isExact (S want.cpu) (S want.platform) implicit)

/-- A version, which is 1.0 unless the text has one. -/
def Version (v : Std.U32) : Option String → Prop
  | none => v.val = 0x10000
  | some w => ∀ n, MachoLink.Read.readVersion w = .ok n → v.val = n

/-- Bald's record of a document, and what the model has. -/
structure Stands (want : targets.Want) (b : Before) (d : Document) (stub : Stub) (s : Stub.State) : Prop where
  version : d.version.val = s.version
  root : d.root = s.root
  implicit : d.implicit = s.implicit
  targets : match d.targets, s.targets with
    | none, none => True
    | some m, some ws => Found want s.implicit m ws
    | _, _ => False
  platform : d.platform = s.platform.all (isPlatform (S want.cpu) (S want.platform) s.implicit)
  named : d.named = s.name.isSome ∧ ∀ w, s.name = some w → CoreLink.named d.library.install_name = w
  current : Version d.library.current_version s.current
  compatibility : Version d.library.compatibility_version s.compatibility
  exports : names_ stub.lists.exports = b.exports ++ s.exports
  weak : names_ stub.lists.weak_exports = b.weak ++ s.weak
  threads : names_ stub.lists.thread_local_exports = b.threads ++ s.threads
  reexports : stub.lists.reexported.val.map CoreLink.named = b.reexports ++ s.reexports
  clients : stub.clients.val.map CoreLink.named = b.clients ++ s.clients
  umbrella : stub.umbrella.map CoreLink.named = if s.root then s.umbrella else b.umbrella
  limited : d.library.clients = s.limited
  fixed : d.fixed = s.fixed
  section_ : d.section.map sectionName = s.section_
  opened : d.open = s.opened
  dash : s.opened = true → d.dash.val = s.dash
  column : s.opened = true → d.column.val = s.column
  first : d.first = s.first
  live : d.live = s.live
  counts : d.clients = s.counts
  /-- Where what this document adds starts. -/
  starts_ : d.library.exports.val = b.exports.length ∧ d.library.weak_exports.val = b.weak.length ∧ d.library.thread_local_exports.val = b.threads.length ∧
    d.library.reexported.val = b.reexports.length
  libraries : stub.libraries.val = b.libraries

def aim (want : targets.Want) (asked : String → Bool) : Stub.Aim := ⟨S want.cpu,S want.platform,asked⟩

theorem S_deref {w : String} {s : Str} (h : alloc.string.String.Insts.CoreOpsDerefDerefStr.deref w = ok s) : S s = CoreLink.named w := by
  have := alloc.string.String.bytes_of_borrow h
  unfold S
  rw [← this,← bytes_named]
  unfold alloc.string.String.bytes
  rfl

theorem applies_ok {want : targets.Want} {b : Before} {d : Document} {stub : Stub} {s : Stub.State} {asked} (h : Stands want b d stub s) {m : targets.Match} {ws : List String}
    (f : Found want s.implicit m ws) {o} (run : Document.applies d m = ok o) : s.applies (aim want asked) ws = o := by
  unfold Document.applies at run
  unfold Stub.State.applies
  rw [f.2.2,f.2.1] at run
  show (if ws.any (isExact (S want.cpu) (S want.platform) s.implicit) then _ else if !ws.any (hasCpu (S want.cpu)) then _ else _) = o
  cases e1 : ws.any (isExact (S want.cpu) (S want.platform) s.implicit) with
  | true => rw [e1] at run; exact ParseRun.same run
  | false =>
  cases e2 : ws.any (hasCpu (S want.cpu)) with
  | false => rw [e1,e2] at run; exact ParseRun.same run
  | true =>
  rw [e1,e2,h.named.1] at run
  simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_true] at run ⊢
  cases e : s.name with
  | none => rw [e] at run; exact ParseRun.same run
  | some w =>
    rw [e] at run
    simp only [Option.isSome_some,ite_true] at run
    peel run with n hn
    rw [exempt_ok,S_deref hn,h.named.2 w e] at run
    simp only [bind_ok,bind_tc_ok] at run
    exact ParseRun.same run

theorem here_ok {want : targets.Want} {b : Before} {d : Document} {stub : Stub} {s : Stub.State} {asked} (h : Stands want b d stub s) {o} (run : Document.library_applies d = ok (some o)) :
    s.here (aim want asked) = some o := by
  unfold Document.library_applies at run
  have t := h.targets
  cases e1 : d.targets with
  | none => rw [e1] at run; simp [core.option.Try.branch,core.option.FromResidual.from_residual] at run
  | some m =>
  cases e2 : s.targets with
  | none => rw [e1,e2] at t; exact t.elim
  | some ws =>
  rw [e1,e2] at t
  rw [e1] at run
  simp only [core.option.Try.branch,bind_ok,bind_tc_ok] at run
  peel run with p hp
  have hp : p = (ws.any (isExact (S want.cpu) (S want.platform) s.implicit) && s.platform.all (isPlatform (S want.cpu) (S want.platform) s.implicit)) := by
    rw [← h.platform,← t.2.2]
    cases k : m.exact with
    | true => rw [k] at hp; exact (ParseRun.same hp).symm
    | false => rw [k] at hp; exact (ParseRun.same hp).symm
  unfold Document.applies at run
  unfold Stub.State.here
  rw [e2]
  show (if (ws.any (isExact (S want.cpu) (S want.platform) s.implicit) && s.platform.all (isPlatform (S want.cpu) (S want.platform) s.implicit)) = true then _
    else if !ws.any (hasCpu (S want.cpu)) then _ else _) = _
  rw [← hp]
  cases p with
  | true => exact ParseRun.same run
  | false =>
  simp only [Bool.false_eq_true,ite_false] at run ⊢
  rw [t.2.1] at run
  cases e2 : ws.any (hasCpu (S want.cpu)) with
  | false => rw [e2] at run; exact ParseRun.same run
  | true =>
  rw [e2,h.named.1] at run
  simp only [Bool.false_eq_true,ite_false,ite_true,Bool.not_true] at run ⊢
  cases e : s.name with
  | none => rw [e] at run; simp at run
  | some w =>
    rw [e] at run
    simp only [Option.isSome_some,ite_true] at run
    peel run with n hn
    rw [exempt_ok,S_deref hn,h.named.2 w e] at run
    simp only [bind_ok,bind_tc_ok] at run
    exact ParseRun.same run

/-- What a key of an exports entry lists. -/
theorem symbol_key {v : Std.U32} {k : Str} {kind : SymbolKey} (h : bald_macho_tbd_syntax.schema.symbol v k = ok (some kind))
    (n1 : S k ≠ "targets") (n2 : S k ≠ "archs") (n3 : S k ≠ "re-exports") (n4 : S k ≠ "allowed-clients") (n5 : S k ≠ "allowable-clients") :
    Stub.kindOf v.val (S k) = some (kindOf kind) := by
  unfold bald_macho_tbd_syntax.schema.symbol at h
  repeat rw [is_lit _ _ _ (by decide +kernel)] at h
  simp only [bind_ok,bind_tc_ok,beq_iff_eq,n1,n2,n3,n4,n5,ite_false] at h
  unfold Stub.kindOf
  have four : v = 4#u32 ↔ v.val = 4 := ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  have less_ : v < 4#u32 ↔ v.val < 4 := Iff.rfl
  have three : v ≥ 3#u32 ↔ 3 ≤ v.val := Iff.rfl
  simp only [four,less_,three] at h
  repeat' split at h
  all_goals first
    | (simp at h; done)
    | (cases ParseRun.same h; simp_all [kindOf])

/-- The value of a key. -/
theorem whole_texts {t : Slice Std.U8} {i n : Std.Usize} {ws : List String} (_ : Whole t i (.list (ws.map .text)) n) : Stub.texts (.list (ws.map .text)) = some ws := Stub.texts_list ws

/-- A caller asks for no names of the Objective-C runtime if it says so. -/
def Quiet (rt : Bool) (asked : String → Bool) : Prop := rt = false → ∀ kind version w, (runtimeNames kind version w).filter asked = []

theorem runtime_all {rt : Bool} {asked : String → Bool} (q : Quiet rt asked) (kind : SymbolKey) (version : Nat) (ws : List String) :
    (if rt then (ws.flatMap (runtimeNames kind version)).filter asked else []) = (ws.flatMap (runtimeNames kind version)).filter asked := by
  cases rt with
  | true => rfl
  | false =>
    symm
    simp only [Bool.false_eq_true,ite_false]
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.flatMap_cons,List.filter_append,ih,q rfl]; rfl

/-- The targets of an entry. -/
theorem entry_targets {want : targets.Want} {b : Before} {d d' : Document} {stub stub' : Stub} {s : Stub.State} {asked} (h : Stands want b d stub s) {t : Str} (clean : Clean t.val)
    {j n : Std.Usize} (fits : j.val ≤ t.val.length) (run : (if d.first then do
        let o1 ← targets.matches t j want d.implicit
        let cf1 ← core.option.Try.branch o1
        match cf1 with
        | .Continue val1 =>
          let (found, next) := val1
          if d.live then do
            let o2 ← Document.applies { d with first := false, clients := found.any } found
            let cf2 ← core.option.Try.branch o2
            match cf2 with
            | .Continue val2 => ok (some next,{ d with first := false, live := val2, clients := found.any },stub)
            | .Break residual => do
              let o3 ← core.option.FromResidual.from_residual Std.Usize residual
              ok (o3,{ d with first := false, clients := found.any },stub)
          else ok (some next,{ d with first := false, clients := found.any },stub)
        | .Break residual => do
          let o2 ← core.option.FromResidual.from_residual Std.Usize residual
          ok (o2,{ d with first := false },stub)
      else ok (none,d,stub)) = ok (some n,d',stub')) :
    s.first = true ∧ ∃ ws live, Whole t j (.list (ws.map .text)) n ∧ (if s.live then ({ s with first := false } : Stub.State).applies (aim want asked) ws else some false) = some live ∧
      Stands want b d' stub' { s with first := false, counts := !ws.isEmpty, live } := by
  rw [h.first] at run
  cases f : s.first with
  | false => rw [f] at run; simp at run
  | true =>
  rw [f] at run
  simp only [ite_true] at run
  refine ⟨rfl,?_⟩
  peel run with o got
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨⟨m,n'⟩,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  simp only at run
  rw [h.implicit] at got
  obtain ⟨ws,w,found⟩ := matches_ok clean fits got
  rw [h.live] at run
  cases l : s.live with
  | false =>
    rw [l] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    exact ⟨ws,false,w,by simp,{ h with first := rfl, counts := found.1, live := rfl }⟩
  | true =>
    rw [l] at run
    simp only [ite_true] at run
    peel run with o2 ha
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨live,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have h1 : Stands want b { d with first := false, clients := m.any } stub { s with first := false, counts := !ws.isEmpty } := { h with first := rfl, counts := found.1 }
    exact ⟨ws,live,w,by simp only [ite_true]; exact applies_ok (asked := asked) h1 found ha,{ h with first := rfl, counts := found.1, live := rfl }⟩

set_option maxHeartbeats 2000000 in
/-- A key of an entry. -/
theorem field_ok {K : Type} {keeper : Keep K} {keep : K} {asked rt} (asks : Asks keeper keep asked rt) (quiet : Quiet rt asked) {want : targets.Want} {b : Before} {d d' : Document} {stub stub' : Stub} {s : Stub.State}
    (h : Stands want b d stub s) {t : Str} (clean : Clean t.val) {i n : Std.Usize} (le : i.val ≤ t.val.length) {sec : Section}
    (run : Document.field keeper d stub want keep sec t i = ok (some n,d',stub')) :
    ∃ c k v s', scan.key t i = ok (some c) ∧ S k = spelled (raw (part t.val i.val c.val)) ∧ (∀ j : Std.Usize, j.val = c.val+1 → Whole t j v n) ∧
      s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
  unfold Document.field at run
  peel run with tt et
  obtain rfl : t = tt := ParseRun.same et
  peel run with o got
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨c,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  simp only at run
  peel run with k hk
  peel run with j hj
  obtain ⟨c1,c2,_,_⟩ := key_ok le got
  have j1 : j.val = c.val+1 := one (t := t) hj (by omega)
  have fits : j.val ≤ t.val.length := by omega
  refine ⟨c,k,?_⟩
  suffices ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' by
    obtain ⟨v,s',w,f,st⟩ := this
    exact ⟨v,s',got,by unfold S; rw [(cut_ok hk).2.1],fun j' e => by rw [UScalar.eq_of_val_eq (e.trans j1.symm)]; exact w,f,st⟩
  peel run with kn hkn
  rcases ParseRun.tested run with ⟨_,run⟩ | ⟨_,run⟩
  swap; · simp at run
  have h1 : Stands want b { d with first := false } stub { s with first := false } := { h with first := rfl }
  peel run with other ho
  have ho : other = (sectionName sec == "uuids" || sectionName sec == "undefineds") := by
    cases sec <;> exact (ParseRun.same ho).symm.trans (by decide)
  cases o1 : (sectionName sec == "uuids" || sectionName sec == "undefineds") with
  | true =>
    rw [ho,o1] at run
    simp only [ite_true] at run
    peel run with o2 hs
    have e := ParseRun.same run
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨v,w⟩ := skip_ok clean fits hs
    refine ⟨v,_,w,?_,h1⟩
    have : sectionName sec = "uuids" ∨ sectionName sec = "undefineds" := by simpa using o1
    unfold Stub.State.field
    simp only [this,ite_true]
  | false =>
  have ns : ¬ (sectionName sec = "uuids" ∨ sectionName sec = "undefineds") := by simpa using o1
  rw [ho,o1,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have target_ (k1 : S k = "targets" ∨ S k = "archs") (r : s.first = true ∧ ∃ ws live, Whole t j (.list (ws.map .text)) n ∧
      (if s.live then ({ s with first := false } : Stub.State).applies (aim want asked) ws else some false) = some live ∧
      Stands want b d' stub' { s with first := false, counts := !ws.isEmpty, live }) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    obtain ⟨f,ws,live,w,a,st⟩ := r
    refine ⟨_,_,w,?_,st⟩
    unfold Stub.State.field
    simp only [ns,k1,f,ite_false,ite_true,Bool.not_true,Bool.false_eq_true,Stub.texts_list,Option.bind_eq_bind,Option.bind_some]
    cases l : s.live with
    | true => rw [l] at a; simp only [ite_true] at a ⊢; rw [a]; rfl
    | false => rw [l] at a; cases a; rfl
  cases k1 : (S k == "targets") with
  | true =>
    rw [k1] at run
    simp only [ite_true] at run
    exact target_ (.inl (by simpa using k1)) (entry_targets h clean fits run)
  | false =>
  rw [k1,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k2 : (S k == "archs") with
  | true =>
    rw [k2] at run
    simp only [ite_true] at run
    exact target_ (.inr (by simpa using k2)) (entry_targets h clean fits run)
  | false =>
  rw [k2] at run
  simp only [Bool.false_eq_true,ite_false] at run
  have nt : ¬ (S k = "targets" ∨ S k = "archs") := by simp only [beq_eq_false_iff_ne] at k1 k2; simp [k1,k2]
  peel run with up hu
  have hu : up = (sectionName sec == "parent-umbrella") := by
    cases sec <;> exact (ParseRun.same hu).symm.trans (by decide)
  cases o2 : (sectionName sec == "parent-umbrella") with
  | true =>
    have o2 : sectionName sec = "parent-umbrella" := by simpa using o2
    rw [hu,o2] at run
    simp only [beq_self_eq_true,ite_true] at run
    peel run with o hs
    peel run with cf cfe
    rcases ParseRun.tried.mp cfe with ⟨p,rfl,rfl⟩ | ⟨_,rfl⟩
    swap
    · simp [core.option.FromResidual.from_residual] at run
    obtain ⟨_,w⟩ := scalar_ok clean fits hs
    have model : s.field (aim want asked) (sectionName sec) (S k) (.text (word t p)) =
        some (if s.root && s.live && s.umbrella.isNone then { s with first := false, umbrella := some (word t p) } else { s with first := false }) := by
      unfold Stub.State.field
      simp [ns,nt,o2]
    have pass (e : ok (some p.next,{ d with first := false },stub) = ok (some n,d',stub')) (no : (s.root && s.live && s.umbrella.isNone) = false) :
        ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
      have e := ParseRun.same e
      simp only [Prod.mk.injEq,Option.some.injEq] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      exact ⟨_,_,w,by rw [model,no]; rfl,h1⟩
    rcases ParseRun.tested run with ⟨r1,run⟩ | ⟨r1,run⟩
    swap
    · exact pass run (by rw [← h.root,Bool.eq_false_iff.mpr r1]; rfl)
    rcases ParseRun.tested run with ⟨r2,run⟩ | ⟨r2,run⟩
    swap
    · exact pass run (by rw [← h.live,Bool.eq_false_iff.mpr r2]; simp)
    have same_ := h.umbrella
    rw [← h.root,ite_eq_left r1] at same_
    rcases ParseRun.tested run with ⟨r3,run⟩ | ⟨r3,run⟩
    swap
    · refine pass run ?_
      have : s.umbrella.isNone = false := by
        rw [← same_]
        cases e : stub.umbrella with
        | none => rw [e] at r3; exact absurd rfl r3
        | some => rfl
      rw [this]; simp
    peel run with s1 e1
    peel run with s2 e2
    have e := ParseRun.same run
    simp only [Prod.mk.injEq,Option.some.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    have : s.umbrella.isNone = true := by
      rw [← same_]
      cases e : stub.umbrella with
      | none => rfl
      | some => rw [e] at r3; exact absurd r3 (by simp [core.option.Option.is_none])
    refine ⟨_,{ s with first := false, umbrella := some (word t p) },w,?_,{ h1 with umbrella := ?_ }⟩
    · rw [model,ite_eq_left (by rw [← h.root,← h.live,r1,r2,this]; rfl)]
    simp only [← h.root,r1,ite_true,Option.map_some]
    rw [owned_ok e2,(cut_ok e1).2.1]
    rfl
  | false =>
  have no : sectionName sec ≠ "parent-umbrella" := by simpa using o2
  rw [hu,o2,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have library_ (k3 : S k = "libraries" ∨ S k = "re-exports") (r : (do
        let (o1, v) ← names.strings t j d.live stub.lists.reexported
        ok (o1, { d with first := false }, { stub with lists := { stub.lists with reexported := v } })) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    peel r with x hx
    obtain ⟨o1,v⟩ := x
    have e := ParseRun.same r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ws,w,add⟩ := strings_ok clean fits hx
    refine ⟨_,if s.live then { s with first := false, reexports := s.reexports ++ ws } else { s with first := false },w,?_,?_⟩
    · unfold Stub.State.field
      simp only [ns,nt,no,k3,ite_false,ite_true,Stub.texts_list,Option.bind_eq_bind,Option.bind_some]
    · rw [h.live] at add
      by_cases l : s.live = true
      · rw [ite_eq_left l] at add ⊢
        exact { h1 with reexports := by rw [add,h.reexports,List.append_assoc] }
      · rw [ite_eq_right l] at add ⊢
        exact { h1 with reexports := by rw [add,h.reexports,List.append_nil] }
  cases k3 : (S k == "libraries") with
  | true =>
    rw [k3] at run
    exact library_ (.inl (by simpa using k3)) run
  | false =>
  rw [k3,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k4 : (S k == "re-exports") with
  | true =>
    rw [k4] at run
    exact library_ (.inr (by simpa using k4)) run
  | false =>
  rw [k4,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  have nl : ¬ (S k = "libraries" ∨ S k = "re-exports") := by simp only [beq_eq_false_iff_ne] at k3 k4; simp [k3,k4]
  have client_ (k5 : S k = "clients" ∨ S k = "allowable-clients" ∨ S k = "allowed-clients") (r : (do
        let b8 ← if d.library.clients then ok true else ok d.clients
        let b9 ← if d.root then ok d.clients else ok false
        let (o1, v) ← names.strings t j b9 stub.clients
        ok (o1, { d with library := { d.library with clients := b8 }, first := false }, { stub with clients := v })) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    peel r with b8 h8
    peel r with b9 h9
    peel r with x hx
    obtain ⟨o1,v⟩ := x
    have e := ParseRun.same r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ws,w,add⟩ := strings_ok clean fits hx
    have h8 : b8 = (s.limited || s.counts) := by
      rw [← h.limited,← h.counts]
      cases e : d.library.clients <;> rw [e] at h8 <;> exact (ParseRun.same h8).symm
    have h9 : b9 = (s.root && s.counts) := by
      rw [← h.root,← h.counts]
      cases e : d.root <;> rw [e] at h9 <;> exact (ParseRun.same h9).symm
    refine ⟨_,{ s with first := false, limited := s.limited || s.counts, clients := if s.root && s.counts then s.clients ++ ws else s.clients },w,?_,
      { h1 with limited := h8, clients := ?_ }⟩
    · unfold Stub.State.field
      simp only [ns,nt,no,nl,k5,ite_false,ite_true,Stub.texts_list,Option.bind_eq_bind,Option.bind_some]
    · rw [h9] at add
      simp only
      rw [add,h.clients]
      cases s.root && s.counts <;> simp
  cases k5 : (S k == "clients") with
  | true =>
    rw [k5] at run
    exact client_ (.inl (by simpa using k5)) run
  | false =>
  rw [k5,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k6 : (S k == "allowable-clients") with
  | true =>
    rw [k6] at run
    exact client_ (.inr (.inl (by simpa using k6))) run
  | false =>
  rw [k6,is_lit _ _ _ (by decide +kernel)] at run
  simp only [Bool.false_eq_true,ite_false,bind_ok,bind_tc_ok] at run
  cases k7 : (S k == "allowed-clients") with
  | true =>
    rw [k7] at run
    exact client_ (.inr (.inr (by simpa using k7))) run
  | false =>
  rw [k7] at run
  simp only [Bool.false_eq_true,ite_false] at run
  have nc : ¬ (S k = "clients" ∨ S k = "allowable-clients" ∨ S k = "allowed-clients") := by simp only [beq_eq_false_iff_ne] at k5 k6 k7; simp [k5,k6,k7]
  peel run with o hs
  peel run with cf cfe
  rcases ParseRun.tried.mp cfe with ⟨kind,rfl,rfl⟩ | ⟨_,rfl⟩
  swap
  · simp [core.option.FromResidual.from_residual] at run
  have kk := symbol_key hs (fun e => nt (.inl e)) (fun e => nt (.inr e)) (fun e => nl (.inr e)) (fun e => nc (.inr (.inr e))) (fun e => nc (.inr (.inl e)))
  rw [h.version] at kk
  have lists_ {l : Lists} {ws : List String} (w : Whole t j (.list (ws.map .text)) n)
      (e1 : names_ l.exports = names_ stub.lists.exports ++ if s.live then (ws.flatMap ((kindOf kind).names s.version)).filter asked else [])
      (e2 : names_ l.weak_exports = names_ stub.lists.weak_exports ++ if s.live then (if kindOf kind = .weak then ws else []) else [])
      (e3 : names_ l.thread_local_exports = names_ stub.lists.thread_local_exports ++ if s.live then (if kindOf kind = .thread then ws.filter asked else []) else [])
      (e4 : l.reexported = stub.lists.reexported) (hd : d' = { d with first := false }) (hs : stub' = { stub with lists := l }) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    subst hd hs
    refine ⟨_,if s.live then { s with
      first := false
      exports := s.exports ++ (ws.flatMap ((kindOf kind).names s.version)).filter asked
      weak := if kindOf kind = .weak then s.weak ++ ws else s.weak
      threads := if kindOf kind = .thread then s.threads ++ ws.filter asked else s.threads } else { s with first := false },w,?_,?_⟩
    · unfold Stub.State.field
      simp only [ns,nt,no,nl,nc,ite_false,Stub.texts_list,Option.bind_eq_bind,Option.bind_some,kk]
      cases s.live <;> rfl
    · by_cases l : s.live = true
      · rw [ite_eq_left l] at e1 e2 e3 ⊢
        refine { h1 with exports := (by rw [e1,h.exports,List.append_assoc]), weak := ?_, threads := ?_, reexports := (by rw [e4]; exact h.reexports) }
        · rw [e2,h.weak]; simp only; split <;> simp
        · rw [e3,h.threads]; simp only; split <;> simp
      · rw [ite_eq_right l] at e1 e2 e3 ⊢
        exact { h1 with
          exports := by rw [e1,h.exports,List.append_nil]
          weak := by rw [e2,h.weak,List.append_nil]
          threads := by rw [e3,h.threads,List.append_nil]
          reexports := by rw [e4]; exact h.reexports }
  have flat (ws : List String) (f : String → List String) (hf : ∀ w, f w = [w]) : ws.flatMap f = ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih => rw [List.flatMap_cons,ih,hf]; rfl
  have symbol_ {kd : SymbolKey} (same_ : kd = kind) (known : isWeak kd = true ∨ isTls kd = true ∨ kindOf kd = .plain) (r : (do
        let (o2, l) ← names.symbols keeper t j d.live keep stub.lists kd
        ok (o2, { d with first := false }, { stub with lists := l })) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    subst same_
    peel r with x hx
    obtain ⟨o1,l⟩ := x
    have e := ParseRun.same r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ws,w,add⟩ := symbols_ok asks clean fits hx
    have fl : ws.flatMap ((kindOf kd).names s.version) = ws := flat ws _ (by intro w; cases kd <;> first | rfl | (simp [isWeak,isTls,kindOf] at known))
    refine lists_ w ?_ ?_ ?_ add.reexported rfl rfl
    · rw [add.exports,h.live,fl]; cases s.live <;> rfl
    · rw [add.weak,h.live]
      have : (kindOf kd = .weak) ↔ isWeak kd = true := by cases kd <;> simp [kindOf,isWeak]
      cases s.live <;> simp [this]
    · rw [add.threads,h.live]
      have : (kindOf kd = .thread) ↔ isTls kd = true := by cases kd <;> simp [kindOf,isTls]
      cases s.live <;> simp [this]
  have runtime_ {kd : SymbolKey} (same_ : kd = kind) (known : isWeak kd = false ∧ isTls kd = false ∧ kindOf kd ≠ .plain) (r : (do
        let (o2, v) ← names.runtime_names keeper t j d.live keep stub.lists.exports kd d.version
        ok (o2, { d with first := false }, { stub with lists := { stub.lists with exports := v } })) = ok (some n,d',stub')) :
      ∃ v s', Whole t j v n ∧ s.field (aim want asked) (sectionName sec) (S k) v = some s' ∧ Stands want b d' stub' s' := by
    subst same_
    peel r with x hx
    obtain ⟨o1,l⟩ := x
    have e := ParseRun.same r
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl,rfl,rfl⟩ := e
    obtain ⟨ws,w,add⟩ := runtime_ok asks clean fits hx
    have e1 : (kindOf kd).names = runtimeNames kd := by cases kd <;> first | rfl | (simp [isWeak,isTls,kindOf] at known)
    have ne1 : kindOf kd ≠ .weak := by cases kd <;> first | decide | (simp [isWeak] at known)
    have ne2 : kindOf kd ≠ .thread := by cases kd <;> first | decide | (simp [isTls] at known)
    refine lists_ (l := { stub.lists with exports := l }) w ?_ (by simp [ne1]) (by simp [ne2]) rfl rfl rfl
    simp only
    rw [add,h.live,h.version,e1]
    cases s.live with
    | false => rfl
    | true => simp only [Bool.true_and,ite_true]; rw [runtime_all quiet]
  cases kind with
  | Weak => exact symbol_ rfl (by simp [isWeak]) run
  | Symbols => exact symbol_ rfl (by simp [kindOf]) run
  | Tls => exact symbol_ rfl (by simp [isTls]) run
  | _ => exact runtime_ rfl (by simp [isWeak,isTls,kindOf]) run
#print axioms field_ok
end bald_macho_tbd_lines
