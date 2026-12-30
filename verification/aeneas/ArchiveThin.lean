import ArchiveMembers
import ArchiveThinSteps

/-! **The members of a thin archive.** It has no contents of theirs, and leads to other files. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_archive_walk
open CoreLink.Archive (step steps value ascii Digits Blank Spelt Short8 longName bsdIndex Inner)
open ArchiveFields ArchiveEntry ArchiveLongNames ArchiveMembers
open Stub (field)
namespace ArchiveThin
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem align_ok {p q : Std.Usize} (h : bald_ar.align2 p = ok (some q)) : q.val = p.val + p.val % 2 := by
  unfold bald_ar.align2 at h
  peel h with o1 total1
  cases o1 with
  | none => cases same h
  | some t =>
  have t_ := added total1
  simp only [core.option.Option.map,bald_ar.align2.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeUsize.call_once] at h
  peel h with r run
  cases same h
  peel run with m e
  cases same e
  rw [← same run,even_ok t,t_]
  have one : (1#usize : Std.Usize).val = 1 := rfl
  omega

/-- What the Lean linker says of a member. -/
structure Points (d : List Std.U8) (names : Option ByteArray) (p : Nat) (y : CoreLink.Archive.Entry) : Prop where
  fits : p+60 ≤ d.length
  place : y.offset = p
  outside : y.data = none
  named : (name16 d p)[0]? = some 47 → ∃ t, names = some t ∧ longName t (value ((name16 d p).drop 1)) = .ok y.name
  origin : (name16 d p)[0]? = some 47 → Inner (name16 d p) y.inner
  other : (name16 d p)[0]? ≠ some 47 → y.inner = none

/-- An entry of the archive's own starts with a slash that no digit follows. -/
def Own (d : List Std.U8) (p : Nat) : Prop := (name16 d p)[0]? = some 47 ∧ ∀ c, (name16 d p)[1]? = some c → ¬(48 ≤ c ∧ c < 58)

theorem thin_step {d : Slice Std.U8} {p : Std.Usize} {short : Bool} {e : bald_archive_walk.Entry} {s : CoreLink.Archive.Step} {names} (h : bald_archive_walk.entry d p true short = ok (.Ok e))
    (lean : step true (bytes d.val) names p.val = .ok s) (even : p.val % 2 = 0) (odd : p.val = 8 → ¬Short8 (name16 d.val p.val)) :
    match e.kind with
      | .Member => (e.next.val = s.next ∧ s.next = p.val+60 ∧ ¬Own d.val p.val ∧ s.names = names ∧ ∃ y, s.entry = some y ∧ Points d.val names p.val y) ∨ Bad d (p,e.size)
      | .Index => e.next.val = s.next ∧ Own d.val p.val ∧ (∃ size, Digits (nums (field d.val (p.val+48) 10)) size ∧ s.next = p.val+60+size+size%2) ∧ s.entry = none ∧ s.names = names
      | .LongNames => e.next.val = s.next ∧ Own d.val p.val ∧ (∃ size, Digits (nums (field d.val (p.val+48) 10)) size ∧ s.next = p.val+60+size+size%2) ∧ s.entry = none ∧ s.names = some (bytes e.body.val) ∧ ascii "// " <+: name16 d.val p.val := by
  obtain ⟨fits,_,size,number,said⟩ := CoreLink.Archive.thin_says lean
  have d_ : (bytes d.val).size = d.val.length := by simp
  rw [d_] at fits
  rw [slice_bytes] at number
  have nm : CoreLink.Archive.slice (bytes d.val) p.val 16 = name16 d.val p.val := slice_bytes _ _ _
  unfold bald_archive_walk.entry at h
  peel h with r e1
  cases r with
  | Err x => exfalso; try dsimp only at h
             cases x <;> cases same h
  | Ok hd =>
  obtain ⟨_,hb,hs⟩ := header_ok e1
  try dsimp only at h
  peel h with sf e2
  peel h with o e3
  cases o with
  | none => cases same h
  | some sz =>
  obtain ⟨sz_,_⟩ := decimal_ok e3
  rw [size_field_ok e2,hb,field_field _ _ _ _ _ (by omega)] at sz_
  have size_ : sz.val = size := by obtain ⟨_,_,_,_,_,_,v⟩ := number; rw [sz_,v]
  try dsimp only at h
  peel h with start e4
  unfold bald_ar.Header.impl.body_start at e4
  have start_ : start.val = p.val+60 := by rw [← same e4]; exact hs
  peel h with nf e5
  have nf_ : nums nf.val = name16 d.val p.val := member_name (by rw [name_field_ok e5,hb])
  peel h with k e6
  simp only [ite_true] at h
  have kinds := kind_ok e6
  rw [nf_] at kinds
  -- Which entries are the archive's own.
  have mine : k ≠ .Member → Own d.val p.val ∧ ((name16 d.val p.val)[1]? = some 47 ↔ k = .LongNames) := by
    intro no
    have quiet (v : Nat) (is : (name16 d.val p.val)[1]? = some v) (far : ¬(48 ≤ v ∧ v < 58)) : ∀ c, (name16 d.val p.val)[1]? = some c → ¬(48 ≤ c ∧ c < 58) := fun c e => by rw [is] at e; cases e; exact far
    rcases kinds with ⟨rfl,pre⟩ | ⟨pre,b,told,rfl⟩
    · exact ⟨⟨at_ pre rfl,quiet 47 (at_ pre rfl) (by omega)⟩,fun _ => rfl,fun _ => at_ pre rfl⟩
    cases b with
    | false => exact absurd rfl no
    | true =>
      rcases told.yes rfl with pre | pre | ⟨here,⟨bsd,_⟩ | ⟨x,mem,pre⟩⟩
      · have is : (name16 d.val p.val)[1]? = some 32 := at_ pre rfl
        exact ⟨⟨at_ pre rfl,quiet _ is (by omega)⟩,fun e => (by rw [is] at e; cases e),fun e => (by cases e)⟩
      · have is : (name16 d.val p.val)[1]? = some 83 := at_ pre rfl
        exact ⟨⟨at_ pre rfl,quiet _ is (by omega)⟩,fun e => (by rw [is] at e; cases e),fun e => (by cases e)⟩
      · exfalso
        cases said with
        | own _ _ _ table =>
          obtain ⟨front,ws,whole,_,fronts,_⟩ := table
          have zero := at_front bsd (i := 0) (c := 35) (by omega) rfl
          rw [nm] at whole
          rw [whole] at zero
          rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩ <;> cases zero
        | long _ kind => rw [nm,at_front bsd (i := 0) (c := 35) (by omega) rfl] at kind; cases kind
        | short _ _ other => rw [nm] at other; exact other bsd
      · refine absurd (List.IsPrefix.trans ?_ pre) (odd here)
        simp only [shortNames,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl <;> decide +kernel
  -- Their contents are here.
  have own_ : k ≠ .Member → ∀ body : Slice Std.U8, ∀ q : Std.Usize, bald_ar.member_body d start sz = ok (some body) → bald_ar.next_member start sz = ok (some q) →
      q.val = s.next ∧ s.next = p.val+60+size+size%2 ∧ s.entry = none ∧ (k = .LongNames → s.names = some (bytes body.val)) ∧ (k = .Index → s.names = names) := by
    intro no body q e7 e8
    obtain ⟨⟨zero,digit⟩,table_⟩ := mine no
    have q_ := next_ok e8
    cases said with
    | own room after none_ table =>
      obtain ⟨front,ws,whole,blank,fronts,names_⟩ := table
      refine ⟨by omega,after,none_,?_⟩
      have data : (bytes d.val).extract (p.val+60) (p.val+60+size) = bytes body.val := by
        have := LinkFields.bytes_extract d.val (p.val+60) size
        rw [this,(body_ok e7).2,start_,size_]
      rw [names_,data]
      rw [nm] at whole
      rw [whole] at table_
      rcases fronts with rfl | rfl | rfl | ⟨rest,rfl⟩
      · refine ⟨fun e => ?_,fun _ => ite_eq_right (by decide)⟩
        have := blank 47 (List.mem_of_getElem? (i := 0) (by simpa [ascii] using table_.mpr e))
        omega
      · exact ⟨fun _ => ite_eq_left rfl,fun e => (by rw [table_.mp rfl] at e; cases e)⟩
      · exact ⟨fun e => (by cases table_.mpr e),fun _ => ite_eq_right (by decide)⟩
      · exact ⟨fun e => (by cases table_.mpr e),fun _ => ite_eq_right (fun e => by have := congrArg (·[1]?) e; simp [ascii] at this)⟩
    | long _ _ d1 => obtain ⟨c,e,yes⟩ := d1; rw [nm] at e; exact absurd yes (digit c e)
    | short _ kind => rw [nm] at kind; exact absurd zero kind
  cases k with
  | Member =>
    try dsimp only at h
    peel h with o1 e7
    cases o1 with
    | none => cases same h
    | some q =>
    try dsimp only at h
    peel h with sl e8
    have q_ := align_ok e7
    have h := same h
    cases h
    show (_ ∧ _) ∨ _
    rcases kinds with ⟨no,_⟩ | ⟨_,b,told,is⟩
    · cases no
    cases b with
    | true => cases is
    | false =>
    obtain ⟨_,no2,_,_⟩ := told.no rfl
    cases said with
    | own _ _ _ table =>
      obtain ⟨front,ws,whole,blank,fronts,_⟩ := table
      exact .inr (own_bad fits ⟨front,ws,by rw [← nm]; exact whole,blank,fronts⟩ no2)
    | long after kind digit same_ title told_ inner origin entry =>
      rw [nm] at kind digit told_ origin
      obtain ⟨c,e,yes⟩ := digit
      exact .inl ⟨by show q.val = _; omega,after,fun own => own.2 c e yes,same_,_,entry,fits,rfl,rfl,fun _ => told_,fun _ => origin,fun no => absurd kind no⟩
    | short after kind _ same_ title entry =>
      rw [nm] at kind
      exact .inl ⟨by show q.val = _; omega,after,fun own => kind own.1,same_,_,entry,fits,rfl,rfl,fun yes => absurd yes kind,fun yes => absurd yes kind,fun _ => rfl⟩
  | Index =>
    try dsimp only at h
    peel h with o1 e7
    cases o1 with
    | none => cases same h
    | some body =>
    try dsimp only at h
    peel h with o2 e8
    cases o2 with
    | none => cases same h
    | some q =>
    have h := same h
    cases h
    obtain ⟨a,b,c,e1,e2⟩ := own_ (by simp) body q e7 e8
    exact ⟨a,(mine (by simp)).1,⟨size,number,b⟩,c,e2 rfl⟩
  | LongNames =>
    try dsimp only at h
    peel h with o1 e7
    cases o1 with
    | none => cases same h
    | some body =>
    try dsimp only at h
    peel h with o2 e8
    cases o2 with
    | none => cases same h
    | some q =>
    have h := same h
    cases h
    obtain ⟨a,b,c,e1,e2⟩ := own_ (by simp) body q e7 e8
    refine ⟨a,(mine (by simp)).1,⟨size,number,b⟩,c,e1 rfl,?_⟩
    rcases kinds with ⟨_,pre⟩ | ⟨_,b,_,is⟩
    · exact pre
    · cases b <;> cases is

/-- The next header comes later. -/
theorem entry_later {d : Slice Std.U8} {p : Std.Usize} {short : Bool} {e : bald_archive_walk.Entry} (h : bald_archive_walk.entry d p true short = ok (.Ok e)) : p.val < e.next.val := by
  unfold bald_archive_walk.entry at h
  peel h with r e1
  cases r with
  | Err x => exfalso; try dsimp only at h
             cases x <;> cases same h
  | Ok hd =>
  obtain ⟨_,_,hs⟩ := header_ok e1
  try dsimp only at h
  peel h with sf e2
  peel h with o e3
  cases o with
  | none => cases same h
  | some sz =>
  try dsimp only at h
  peel h with start e4
  unfold bald_ar.Header.impl.body_start at e4
  have start_ : start.val = p.val+60 := by rw [← same e4]; exact hs
  peel h with nf e5
  peel h with k e6
  simp only [ite_true] at h
  cases k with
  | Member =>
    try dsimp only at h
    peel h with o1 e7
    cases o1 with
    | none => cases same h
    | some q =>
    try dsimp only at h
    peel h with sl e8
    have := align_ok e7
    cases same h
    dsimp only; omega
  | _ =>
    try dsimp only at h
    peel h with o1 e7
    cases o1 with
    | none => cases same h
    | some body =>
    try dsimp only at h
    peel h with o2 e8
    cases o2 with
    | none => cases same h
    | some q =>
    have := next_ok e8
    cases same h
    dsimp only; omega

/-! ## The whole archive -/

/-- Where the headers of a thin archive are. -/
inductive Header (d : List Std.U8) : Nat → Prop
  | first : Header d 8
  | own {p size : Nat} : Header d p → Own d p → Digits (nums (field d (p+48) 10)) size → Header d (p+60+size+size%2)
  | member {p : Nat} : Header d p → ¬Own d p → Header d (p+60)

/-- The archive has at most one table of names. -/
def OneTable (d : List Std.U8) : Prop := ∀ p q, Header d p → Header d q → ascii "// " <+: name16 d p → ascii "// " <+: name16 d q → p = q

/-- One member in both linkers, whose name is in the table `t`. -/
def Named (d : List Std.U8) (names : Option ByteArray) (t : List Std.U8) (m : Std.Usize × Std.Usize) (e : CoreLink.Archive.Entry) : Prop :=
  m.1.val+60 ≤ d.length ∧ e.offset = m.1.val ∧ e.data = none ∧ ((name16 d m.1.val)[0]? = some 47 → Inner (name16 d m.1.val) e.inner) ∧ ((name16 d m.1.val)[0]? ≠ some 47 → e.inner = none) ∧
    (OneTable d → (name16 d m.1.val)[0]? = some 47 → names ≠ none ∧ longName (bytes t) (value ((name16 d m.1.val).drop 1)) = .ok e.name)

structure Halfway (d : List Std.U8) (found : List CoreLink.Archive.Entry) (members : List (Std.Usize × Std.Usize)) (long : List Std.U8) (p : Nat) : Prop where
  even : p % 2 = 0
  past : 8 ≤ p
  header : Header d p
  left : ∃ names out, steps true (bytes d) names p out = .ok found ∧ (names = none ∨ names = some (bytes long) ∧ ∃ q < p, Header d q ∧ ascii "// " <+: name16 d q) ∧ List.Forall₂ (Named d names long) members out.reverse

theorem walk_ok {d : Slice Std.U8} {short : Bool} {w} {found} (h : walk d true short = ok (.Ok w)) (lean : steps true (bytes d.val) none 8 [] = .ok found) (odd : ¬Short8 (name16 d.val 8)) :
    (∃ names, List.Forall₂ (Named d.val names w.long_names.val) w.members.val found.reverse) ∨ ∃ m ∈ w.members.val, Bad d m := by
  unfold walk at h
  peel h with l e1
  unfold walk_loop at h
  refine loop_ok (Inv := fun x => Halfway d.val found x.1.val x.2.2.1.val x.2.2.2.val ∨ ∃ m ∈ x.1.val, Bad d m) (left := fun x => d.val.length - x.2.2.2.val)
    (Post := fun z => ∀ w, z = .Ok w → ((∃ names, List.Forall₂ (Named d.val names w.long_names.val) w.members.val found.reverse) ∨ ∃ m ∈ w.members.val, Bad d m)) ?_ ?_ _ _ ?_ h w rfl
  · rintro ⟨members,indexes,long,p⟩ ⟨members',indexes',long',p'⟩ inv run
    dsimp only at inv run ⊢
    unfold walk_loop.body at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    have lt : p.val < d.val.length := lt
    peel run with r e2
    cases r with
    | Err x => cases same run
    | Ok e =>
    try dsimp only at run
    have later := entry_later e2
    rcases inv with ⟨even,past,header,names,out,rest,tie,sofar⟩ | bad
    rotate_left
    · obtain ⟨m,mem,bad⟩ := bad
      split at run
      · peel run with v e3
        cases same run
        exact ⟨.inr ⟨m,by rw [pushed e3]; simp [mem],bad⟩,by omega⟩
      · peel run with v e3
        cases same run
        exact ⟨.inr ⟨m,mem,bad⟩,by omega⟩
      · cases same run
        exact ⟨.inr ⟨m,mem,bad⟩,by omega⟩
    unfold steps at rest
    rw [ite_eq_left (by simpa using lt)] at rest
    split at rest
    · cases rest
    rename_i s step_
    split at rest
    rotate_left
    · cases rest
    have what := thin_step e2 step_ even (fun here => by rw [here]; exact odd)
    split at run
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      peel run with v e3
      cases same run
      have v_ := pushed e3
      refine ⟨?_,by omega⟩
      rcases what with ⟨next_,after,own,same_,y,y_,point⟩ | bad
      rotate_left
      · exact .inr ⟨_,by rw [v_]; simp,bad⟩
      left
      rw [y_,same_] at rest
      refine ⟨by omega,by omega,by rw [next_,after]; exact .member header own,names,_,by rw [next_]; exact rest,tie.imp_right fun ⟨a,q,b,c⟩ => ⟨a,q,by omega,c⟩,?_⟩
      rw [v_]
      simp only [Option.toList_some,List.singleton_append,List.reverse_cons]
      refine List.rel_append sofar (.cons ⟨point.fits,point.place,point.outside,point.origin,point.other,fun _ slash => ?_⟩ .nil)
      obtain ⟨t,t_,name_⟩ := point.named slash
      rcases tie with none_ | ⟨is,_⟩
      · rw [none_] at t_; cases t_
      · rw [is] at t_ ⊢
        cases t_
        exact ⟨by simp,name_⟩
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      peel run with v e3
      cases same run
      obtain ⟨next_,own,⟨size,number,after⟩,none_,same_⟩ := what
      rw [none_,same_] at rest
      exact ⟨.inl ⟨by omega,by omega,by rw [next_,after]; exact .own header own number,names,_,by rw [next_]; exact rest,tie.imp_right fun ⟨a,q,b,c⟩ => ⟨a,q,by omega,c⟩,sofar⟩,by omega⟩
    · rename_i kind_
      rw [kind_] at what
      dsimp only at what
      cases same run
      obtain ⟨next_,own,⟨size,number,after⟩,none_,table,pre⟩ := what
      rw [none_,table] at rest
      refine ⟨.inl ⟨by omega,by omega,by rw [next_,after]; exact .own header own number,_,_,by rw [next_]; exact rest,.inr ⟨rfl,p.val,by omega,header,pre⟩,?_⟩,by omega⟩
      -- No name was in a table before.
      refine sofar.imp fun m e ⟨a,b,c,c',e',told⟩ => ⟨a,b,c,c',e',fun one slash => absurd ?_ (told one slash).1⟩
      rcases tie with none_ | ⟨_,q,before,head_,pre'⟩
      · exact none_
      · have := one _ _ head_ header pre' pre; omega
  · rintro ⟨members,indexes,long,p⟩ z inv run w rfl
    dsimp only at inv run
    unfold walk_loop.body at run
    rcases tested run with ⟨_,run⟩ | ⟨ge,run⟩
    · peel run with r e2
      cases r with
      | Err x => cases same run
      | Ok e =>
        try dsimp only at run
        split at run
        · peel run with v e3; cases same run
        · peel run with v e3; cases same run
        · cases same run
    have ge : ¬p.val < d.val.length := ge
    cases same run
    rcases inv with ⟨_,_,_,names,out,rest,_,sofar⟩ | bad
    · unfold steps at rest
      rw [ite_eq_right (by simpa using ge)] at rest
      cases rest
      exact .inl ⟨names,sofar⟩
    · exact .inr bad
  · have eight : (Slice.len bald_ar.ARCHIVE_MAGIC).val = 8 := by rw [magic]; rfl
    exact .inl ⟨by dsimp only; rw [eight],by dsimp only; rw [eight],by dsimp only; rw [eight]; exact .first,none,[],by dsimp only; rw [eight]; exact lean,.inl rfl,.nil⟩

#print axioms thin_step
end ArchiveThin
