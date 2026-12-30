import PeScanInv

/-! The turn of Bald's walk for GNU ld in which the first entry of the queue is taken. -/
open Aeneas Aeneas.Std Result bald_pe_extract_scan
open PeScan (World Now Named Key Look Held Next Past Firsts)
namespace PeScanRust
set_option linter.unusedSimpArgs false
variable {σ : Type} [Foreign σ] [Calls σ]
variable {F S D C R A : Type}
variable {x : Answers} {w : World} {when_ : Nat → Look} {s0 : Now} {log : F → List PeScan.Member} {ri : core.ops.function.FnMut R (Std.Usize × (Std.Usize × Std.U64)) (Option (Std.Usize × Std.U64))}
variable {st t : bald_archive_extract.IdState} {r : events.Reads} {l l' : F} {m n q : bald_archive_extract.member_order.ScheduledMembers} {now : Now} {last : Option Look} {e : Entry}

/-- Files without names of their own are passed over. -/
theorem Inv.skip (fine : w.Fine) (firsts : Firsts w s0 when_) (right : Right x w when_ ri) (inv : Inv x w when_ s0 log st r l m now last) (event : Nat)
    (defs : ∀ p ∈ r.definitions.val, event < p.1.val) (refs : ∀ p ∈ r.references.val, event < p.1.val) (first : ∀ e ∈ waits m, event ≤ e.1.val) :
    ∃ now' last', Inv x w when_ s0 log st r l m now' last' ∧ now'.loaded = now.loaded ∧ ∀ f, w.named[now'.read]? = some f → event < f.event :=
  read_ok fine firsts right inv event (defs := []) (refs := []) (new := []) (by simp) (by simp) defs (by simp) refs (by simp) first (by simp) (.nil _) (.nil _) (.nil _ _) (by simp) inv.good rfl

/-- An earlier look is not at a later place in the queue. -/
theorem look_order (fine : w.Fine) {a b : Entry} (h : ¬Below b a) : ¬(w.look (key b)).Lt (w.look (key a)) := by
  refine fine.up (key a) (key b) ?_
  unfold Below at h
  simp only [key]
  omega

/-- **An entry goes** if its name has a definition. -/
theorem Inv.gone (inv : Inv x w when_ s0 log st r l m now last) (perm : (waits m).Perm (e :: waits n)) (good : Good n) (pulled : n.pulled = m.pulled) (gone : isDefined st e.2.2.2.2.val = true) :
    Inv x w when_ s0 log st r l n now last := by
  have mem (e') (h : e' ∈ waits n) : e' ∈ waits m := perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  refine ⟨inv.defined,inv.asked,good,by rw [pulled]; exact inv.pulled,by rw [pulled]; exact inv.count,inv.log,inv.lists,?_,fun e' h => inv.due e' (mem e' h),fun e' h => inv.few e' (mem e' h)⟩
  have h := inv.held.same (r := item e :: (waits n).map item) fun e' => by
    simp only [List.mem_map,perm.mem_iff,List.mem_cons]
    constructor
    · rintro ⟨a,rfl | h,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a,h,rfl⟩
    · rintro (rfl | ⟨a,h,rfl⟩)
      · exact ⟨e,.inl rfl,rfl⟩
      · exact ⟨a,.inr h,rfl⟩
  refine h.drop fun o => ?_
  rw [inv.defined] at gone
  have := o.2
  rw [this] at gone; cases gone

/-- The queue without its first entry. -/
theorem Inv.front (inv : Inv x w when_ s0 log st r l m now last) (perm : (waits m).Perm (e :: waits n)) : Held w s0 when_ now last ((key e,e.2.2.2.2.val) :: (waits n).map item) :=
  inv.held.same fun e' => by
    simp only [List.mem_map,perm.mem_iff,List.mem_cons]
    constructor
    · rintro ⟨a,rfl | h,rfl⟩
      · exact .inl rfl
      · exact .inr ⟨a,h,rfl⟩
    · rintro (rfl | ⟨a,h,rfl⟩)
      · exact ⟨e,.inl rfl,rfl⟩
      · exact ⟨a,.inr h,rfl⟩

theorem again_pass {event : Std.U64} {pass : Std.Usize} {a : Std.Usize × Std.U64} {o id} (h : again x event pass a o id e) : e.2.1.val ≤ pass.val + 1 := by
  obtain ⟨k,_,_,p,_⟩ := h
  rw [p]; split <;> (try split) <;> omega

theorem asks_pass {event : Std.U64} {pass : Std.Usize} {a : Std.Usize × Std.U64} {id} (h : asks x event pass a id e) : e.2.1.val ≤ pass.val + 1 := by
  obtain ⟨k,_,_,p,_⟩ := h
  rw [p]; split <;> (try split) <;> omega

theorem again_id {event : Std.U64} {pass : Std.Usize} {a : Std.Usize × Std.U64} {o id} (h : again x event pass a o id e) : e.2.2.2.2 = id := by
  obtain ⟨k,_,_,_,p⟩ := h
  rw [p]
theorem asks_id {event : Std.U64} {pass : Std.Usize} {a : Std.Usize × Std.U64} {id} (h : asks x event pass a id e) : e.2.2.2.2 = id := by
  obtain ⟨k,_,_,_,p⟩ := h
  rw [p]

/-- **An entry moves on** if its file is loaded and the name still has no definition. -/
theorem Inv.again (fine : w.Fine) (right : Right x w when_ ri) (inv : Inv x w when_ s0 log st r l m now last) (perm : (waits m).Perm (e :: waits n)) (good : Good q) (pulled : q.pulled = m.pulled)
    (open_ : isDefined st e.2.2.2.2.val = false) (old : target e ∈ m.pulled.keys) (bits : t.bits = st.bits) {f f' : R} {o : Option (Std.Usize × Std.U64)} {new : List Entry}
    (ran : ri.call_mut f (e.2.2.2.2,target e) = ok (o,f')) (perm' : (waits q).Perm (waits n ++ new))
    (is : o = none ∧ new = [] ∨ ∃ e', new = [e'] ∧ PeScanRust.again x e.1 e.2.1 (target e) o e.2.2.2.2 e') : Inv x w when_ s0 log t r l q now last := by
  have me : e ∈ waits m := perm.mem_iff.mpr List.mem_cons_self
  have front := inv.front perm
  have loaded := (inv.pulled _).mp old
  have o' : now.open_ e.2.2.2.2.val := ⟨front.asked _ List.mem_cons_self,by rw [← inv.defined]; exact open_⟩
  have next := fun past => right.retry f f' o e.1 e.2.1 (target e) e.2.2.2.2 now.loaded ran loaded (inv.due e me) past
  have held : Held w s0 when_ now last ((waits q).map item) := by
    rcases is with ⟨rfl,rfl⟩ | ⟨e',rfl,ag⟩
    · refine (front.again fine o' loaded none fun past => (next past).1 rfl).same fun a => ?_
      simp only [Option.toList_none,List.map_nil,List.nil_append,List.mem_map,perm'.mem_iff,List.append_nil]
    · refine (front.again fine o' loaded (some (key e')) fun past => ((next past).2 e' ag).1).same fun a => ?_
      have : (key e',e.2.2.2.2.val) = item e' := by unfold item; rw [again_id ag]
      simp only [Option.toList_some,List.map_cons,List.map_nil,List.mem_append,List.mem_singleton,List.mem_map,perm'.mem_iff,this]
      constructor
      · rintro (rfl | ⟨b,h,rfl⟩)
        · exact ⟨e',.inr rfl,rfl⟩
        · exact ⟨b,.inl h,rfl⟩
      · rintro ⟨b,h | rfl,rfl⟩
        · exact .inr ⟨b,h,rfl⟩
        · exact .inl rfl
  have past := front.past _ List.mem_cons_self o'
  have new_ (e') (h : e' ∈ new) : PeScanRust.again x e.1 e.2.1 (target e) o e.2.2.2.2 e' := by
    rcases is with ⟨_,rfl⟩ | ⟨e'',rfl,ag⟩
    · cases h
    · cases List.mem_singleton.mp h; exact ag
  have mem (e') (h : e' ∈ waits n) : e' ∈ waits m := perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have same_ (a) : isDefined t a = isDefined st a ∧ isAsked t a = isAsked st a := by unfold isDefined isAsked; rw [bits]; exact ⟨rfl,rfl⟩
  refine ⟨fun a => (same_ a).1.trans (inv.defined a),fun a => (same_ a).2.trans (inv.asked a),good,by rw [pulled]; exact inv.pulled,by rw [pulled]; exact inv.count,inv.log,inv.lists,held,fun e' h => ?_,fun e' h => ?_⟩
  · rcases List.mem_append.mp (perm'.mem_iff.mp h) with h | h
    · exact inv.due e' (mem e' h)
    · exact ((next past).2 e' (new_ e' h)).2.1
  · rcases List.mem_append.mp (perm'.mem_iff.mp h) with h | h
    · exact inv.few e' (mem e' h)
    · have := again_pass (new_ e' h)
      have few := (inv.few e me).2 loaded
      exact ⟨by omega,fun l => absurd l ((next past).2 e' (new_ e' h)).2.2⟩

theorem asks_key {event : Std.U64} {pass : Std.Usize} {a : Std.Usize × Std.U64} {id} {e e' : Entry} (h : asks x event pass a id e) (k : asks x event pass a id e') : key e = key e' := by
  obtain ⟨n,pn,v,p,q⟩ := h
  obtain ⟨n',pn',v',p',q'⟩ := k
  rw [pn] at pn'; cases pn'
  unfold key
  rw [v,v',p,p',q,q']

/-- **The entry's file is loaded.** `ds` and `us` are the names that it defines and asks for. -/
theorem Inv.load (fine : w.Fine) (firsts : Firsts w s0 when_) (right : Right x w when_ ri) (inv : Inv x w when_ s0 log st r l m now last) (perm : (waits m).Perm (e :: waits n)) (good : Good q)
    (first : ∀ e' ∈ waits n, ¬Below e' e) (files : ∀ f, w.named[now.read]? = some f → e.1.val < f.event)
    (keys : ∀ p, p ∈ q.pulled.keys ↔ p = target e ∨ p ∈ m.pulled.keys) (count : q.pulled.keys.length = m.pulled.keys.length + 1)
    (open_ : isDefined st e.2.2.2.2.val = false) (new : target e ∉ m.pulled.keys) {ds us : List Std.Usize} {su sv : bald_archive_extract.IdState}
    (defines : names ds = w.defines now.loaded (plain (target e))) (needs : names us = w.needs now.loaded (plain (target e))) (noted : log l' = now.loaded ++ [plain (target e)])
    (marked : Marked st.bits.val su.bits.val (names ds)) (ask : Asked su t us) {es retried : List Entry} (placed : Placed su us (asks x e.1 e.2.1 (target e)) (fun id => (x.pick id).isSome) es)
    (perm' : (waits q).Perm ((waits n ++ retried) ++ es))
    (is : (isDefined su e.2.2.2.2.val = true ∧ retried = []) ∨ isDefined su e.2.2.2.2.val = false ∧ ∃ f f' o, ri.call_mut f (e.2.2.2.2,target e) = ok (o,f') ∧
      (o = none ∧ retried = [] ∨ ∃ e', retried = [e'] ∧ PeScanRust.again x e.1 e.2.1 (target e) o e.2.2.2.2 e')) : ∃ now' last', Inv x w when_ s0 log t r l' q now' last' := by
  classical
  have me : e ∈ waits m := perm.mem_iff.mpr List.mem_cons_self
  have front := inv.front perm
  have fresh : plain (target e) ∉ now.loaded := fun h => new ((inv.pulled _).mpr h)
  have o' : now.open_ e.2.2.2.2.val := ⟨front.asked _ List.mem_cons_self,by rw [← inv.defined]; exact open_⟩
  have defined_ (a : Nat) : isDefined su a = (now.member w (plain (target e))).defined a := by
    have := (marked a).1
    rw [defines] at this
    unfold isDefined
    rw [this,show decide (bits st.bits.val a &&& 1 ≠ 0) = now.defined a from inv.defined a,Bool.or_comm]; rfl
  have asked_old (a : Nat) : isAsked su a = now.asked a := by
    rw [← inv.asked a]; unfold isAsked; exact (marked a).2
  have asked_ (a : Nat) : isAsked t a = (now.member w (plain (target e))).asked a := by
    rw [ask.asked,asked_old,Bool.or_comm,needs]; rfl
  let place (a : Nat) : Option Key := if h : ∃ e' ∈ es, e'.2.2.2.2.val = a then some (key h.choose) else none
  have fresh_id (e') (h : e' ∈ es) : Fresh su us e'.2.2.2.2 ∧ asks x e.1 e.2.1 (target e) e'.2.2.2.2 e' := by
    obtain ⟨id,f,a⟩ := placed.just e' h
    rw [asks_id a]; exact ⟨f,a⟩
  have place_is (e') (h : e' ∈ es) : place e'.2.2.2.2.val = some (key e') := by
    have ex : ∃ e'' ∈ es, e''.2.2.2.2.val = e'.2.2.2.2.val := ⟨e',h,rfl⟩
    simp only [place,dite_eq_left ex]
    have same_ := UScalar.eq_of_val_eq ex.choose_spec.2
    have a := (fresh_id _ ex.choose_spec.1).2
    rw [same_] at a
    rw [asks_key a (fresh_id _ h).2]
  have place_from (a k) (h : place a = some k) : ∃ e' ∈ es, item e' = (k,a) := by
    simp only [place] at h
    split at h
    · rename_i ex; cases h; exact ⟨_,ex.choose_spec.1,by unfold item; rw [ex.choose_spec.2]⟩
    · cases h
  have past := front.past _ List.mem_cons_self o'
  have retry (f f' : R) (o) (ran : ri.call_mut f (e.2.2.2.2,target e) = ok (o,f')) := right.retry f f' o e.1 e.2.1 (target e) e.2.2.2.2 (now.member w (plain (target e))).loaded ran
    (by simp [Now.member]) (inv.due e me) (past.more _)
  obtain ⟨o,next,still,back⟩ : ∃ o : Option Key, ((now.member w (plain (target e))).open_ e.2.2.2.2.val → Next w (now.member w (plain (target e))).loaded (w.look (key e)) e.2.2.2.2.val o) ∧
      (∀ k, o = some k → (k,e.2.2.2.2.val) ∈ retried.map item) ∧ ∀ e' ∈ retried, e'.2.2.2.2 = e.2.2.2.2 ∧ (now.member w (plain (target e))).open_ e.2.2.2.2.val ∧ o = some (key e') ∧ Due x e' ∧ e'.2.1.val ≤ e.2.1.val + 1 := by
    rcases is with ⟨gone,rfl⟩ | ⟨un,f,f',o,ran,⟨rfl,rfl⟩ | ⟨e',rfl,ag⟩⟩
    · refine ⟨none,fun a => ?_,by simp,by simp⟩
      rw [defined_] at gone; rw [a.2] at gone; cases gone
    · exact ⟨none,fun _ => (retry f f' none ran).1 rfl,by simp,by simp⟩
    · have a := (retry f f' o ran).2 e' ag
      refine ⟨some (key e'),fun _ => a.1,fun k h => ?_,fun e'' h => ?_⟩
      · cases h; simp only [List.map_cons,List.map_nil,List.mem_singleton]; unfold item; rw [again_id ag]
      · cases List.mem_singleton.mp h
        exact ⟨again_id ag,⟨by simp [Now.member,Now.take,o'.1],by rw [← defined_]; exact un⟩,rfl,a.2.1,again_pass ag⟩
  have unasked (a : Nat) (no : now.asked a = false) (m : a ∈ w.needs now.loaded (plain (target e))) (op : (now.member w (plain (target e))).open_ a) : ∃ id : Std.Usize, id.val = a ∧ Fresh su us id := by
    rw [← needs] at m
    obtain ⟨id,mid,rfl⟩ := List.mem_map.mp m
    exact ⟨id,rfl,mid,by rw [asked_old]; exact no,by rw [defined_]; exact op.2⟩
  have held := front.load fine firsts o' fresh (fun a h => ?_) files ((retried ++ es).map item) place o (fun a m no op when_a => ?_) (fun op _ => next op)
    (fun a m no op k pk => ?_) (fun _ k h => ?_) (fun a h => ?_)
  rotate_left
  · obtain ⟨e',h',rfl⟩ := List.mem_map.mp h
    exact look_order fine (first e' h')
  · obtain ⟨id,rfl,f⟩ := unasked a no m op
    have r := right.member e.1 e.2.1 (target e) id when_a
    cases pk : x.pick id with
    | none =>
      have : place id.val = none := by
        cases h : place id.val with
        | none => rfl
        | some k =>
          obtain ⟨e',h,i⟩ := place_from _ _ h
          obtain ⟨n',pn,_⟩ := (fresh_id e' h).2
          have : e'.2.2.2.2 = id := UScalar.eq_of_val_eq (congrArg Prod.snd i)
          rw [this,pk] at pn; cases pn
      rw [this]; exact r.1 pk
    | some n' =>
      obtain ⟨e',h,a⟩ := placed.all id f (by simp [pk])
      have := place_is e' h
      rw [asks_id a] at this
      rw [this]; exact (r.2 e' a).1
  · obtain ⟨e',h,i⟩ := place_from _ _ pk
    exact List.mem_map.mpr ⟨e',List.mem_append_right _ h,i⟩
  · rw [List.map_append]; exact List.mem_append_left _ (still k h)
  · obtain ⟨e',h',rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp h' with h | h
    · obtain ⟨i,op,k,_⟩ := back e' h
      exact .inr ⟨congrArg (fun i : Std.Usize => i.val) i,op,k⟩
    · obtain ⟨⟨mid,no,un⟩,a⟩ := fresh_id e' h
      have mid : e'.2.2.2.2.val ∈ w.needs now.loaded (plain (target e)) := by rw [← needs]; exact List.mem_map.mpr ⟨_,mid,rfl⟩
      exact .inl ⟨mid,by rw [← asked_old]; exact no,⟨by simp [Now.member,Now.take]; exact .inr mid,(defined_ _).symm.trans un⟩,place_is e' h⟩
  have mem (e') (h : e' ∈ waits n) : e' ∈ waits m := perm.mem_iff.mpr (List.mem_cons_of_mem _ h)
  have cases_ (e') (h : e' ∈ waits q) : e' ∈ waits n ∨ e' ∈ retried ∨ e' ∈ es := by
    have := perm'.mem_iff.mp h
    simpa only [List.mem_append,or_assoc] using this
  refine ⟨now.member w (plain (target e)),some (w.look (key e)),fun a => (ask.defined a).trans (defined_ a),asked_,good,fun p => ?_,by rw [count,inv.count]; simp [Now.member],noted,?_,?_,fun e' h => ?_,fun e' h => ?_⟩
  · rw [keys]
    simp only [Now.member,List.mem_append,List.mem_singleton,inv.pulled p]
    constructor
    · rintro (rfl | h)
      · exact .inr rfl
      · exact .inl h
    · rintro (h | h)
      · exact .inr h
      · exact .inl (plain_same h)
  · have l := inv.lists
    refine ⟨l.definitions,l.references,l.defines,l.needs,fun i g a le hg m => (l.needed i g a le hg m).imp (fun h => ?_) id,fun i g a lt hg m => ?_⟩
    · simp [Now.member,Now.take,h]
    · simp [Now.member,Now.take,l.before i g a lt hg m]
  · refine held.same fun a => ?_
    simp only [List.map_append,List.mem_append,List.mem_map,perm'.mem_iff]
    constructor
    · rintro ((⟨b,h,rfl⟩ | ⟨b,h,rfl⟩) | ⟨b,h,rfl⟩)
      · exact ⟨b,.inl (.inr h),rfl⟩
      · exact ⟨b,.inr h,rfl⟩
      · exact ⟨b,.inl (.inl h),rfl⟩
    · rintro ⟨b,(h | h) | h,rfl⟩
      · exact .inr ⟨b,h,rfl⟩
      · exact .inl (.inl ⟨b,h,rfl⟩)
      · exact .inl (.inr ⟨b,h,rfl⟩)
  · rcases cases_ e' h with h | h | h
    · exact inv.due e' (mem e' h)
    · exact (back e' h).2.2.2.1
    · obtain ⟨⟨mid,no,_⟩,a⟩ := fresh_id e' h
      have when_new := (front.turn_load fine firsts o' fresh (fun a h => by obtain ⟨e',h',rfl⟩ := List.mem_map.mp h; exact look_order fine (first e' h')) files).2.2
      have now_ := when_new e'.2.2.2.2.val (by rw [key_member,← needs]; exact List.mem_map.mpr ⟨_,mid,rfl⟩) (by rw [← asked_old]; exact no)
      exact ((right.member e.1 e.2.1 (target e) e'.2.2.2.2 now_).2 e' a).2
  · have few := (inv.few e me).1
    have more : (now.member w (plain (target e))).loaded.length = now.loaded.length + 1 := by simp [Now.member]
    rw [more]
    rcases cases_ e' h with h | h | h
    · have := (inv.few e' (mem e' h)).1; exact ⟨by omega,fun _ => by omega⟩
    · have := (back e' h).2.2.2.2; exact ⟨by omega,fun _ => by omega⟩
    · have := asks_pass (fresh_id e' h).2; exact ⟨by omega,fun _ => by omega⟩

end PeScanRust
