import BindGroups
import LinkReferenceGroupRows

/-! The edits of the reference keep the COMDAT groups of an object. The editor writes the tables of relocations again, and some
of them belong to groups. No symbol lies in one, so it does not matter which numbers they get. -/
namespace bald_resolve_comdat
open LinkResolve (Group losers)
open LinkObjects (key groupName groupHeaders readGroup readGroupAs orderedBindings)
open LinkReference.Edited (Moved Regrouped lasting base)
open Relr.Elf.Objects (FileInfo Section readInfoAs)

/-! ## Groups that agree on some sections -/

/-- Two groups with one signature, which agree on the sections of `P`. -/
def Alike (P : Nat → Prop) (a b : Group) : Prop := a.signature = b.signature ∧ ∀ x, P x → (x ∈ a.sections ↔ x ∈ b.sections)

theorem losers_alike {P : Nat → Prop} {gs hs : List Group} (alike : List.Forall₂ (Alike P) gs hs) :
    ∀ seen, ∀ x, P x → (x ∈ losers seen gs ↔ x ∈ losers seen hs) := by
  induction alike with
  | nil => intro _ _ _; exact Iff.rfl
  | cons one _ ih =>
    intro seen x p
    simp only [losers,one.1]
    split
    · rw [List.mem_append,List.mem_append,one.2 x p,ih _ x p]
    · exact ih _ x p

/-! ## The groups of an edited object -/

private theorem reads_each {α β : Type} {f : α → LinkObjects.ResultOf β} : ∀ {xs : List α} {ys : List β}, xs.mapM f = .ok ys →
    List.Forall₂ (fun x y => f x = .ok y) xs ys := by
  intro xs
  induction xs with
  | nil => intro ys ok; cases ok; exact .nil
  | cons x xs ih =>
    intro ys ok
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := LinkObjects.bind_read ok
    obtain ⟨zs,rest,ok⟩ := LinkObjects.bind_read ok
    cases ok
    exact .cons one (ih rest)

private theorem group_lasts {s : Section} (some_ : s.index ≠ 0) (kind : s.kind = 17) : lasting s = true := by
  simp [lasting,kind,some_,Relr.Elf.Objects.Section.relocations,Relr.Elf.Objects.crelKind,LinkEdit.hint]

variable {b new : ByteArray} {f g : FileInfo} {place symbol : Nat → Nat}

private theorem in_order {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) : f.sections.toList.Pairwise fun s t => s.index < t.index := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  have at_ {k} (hk : k < f.sections.toList.length) : (f.sections.toList[k]).index = k :=
    LinkReference.Edited.read_sections read (by rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem hk)
  rw [at_ hi,at_ hj]; exact lt

private theorem header_facts {b : ByteArray} {f : FileInfo} (read : readInfoAs 8 1 b = .ok f) {c : Bool} {s : Section} (m : s ∈ groupHeaders b f c) :
    s ∈ f.sections.toList ∧ s.kind = 17 ∧ (Relr.Elf.number b s.start 4 == 1) = c ∧ lasting s = true := by
  obtain ⟨m,q⟩ := List.mem_filter.mp m
  simp only [Bool.and_eq_true,beq_iff_eq] at q
  refine ⟨m,q.1,q.2,group_lasts (fun none_ => ?_) q.1⟩
  have := LinkReference.Targets.read_null read s m none_
  rw [q.1] at this; cases this

/-- The headers of the groups stay in order. -/
private theorem headers_moved (readf : readInfoAs 8 1 b = .ok f) (readg : readInfoAs 8 1 new = .ok g) (moved : Moved [] b new f g place symbol)
    (comdat : Bool) : List.Forall₂ (fun s t => g.sections[place s.index]? = some t ∧ Regrouped [] b new f g place s t)
      (groupHeaders b f comdat) (groupHeaders new g comdat) := by
  have forth {s} (m : s ∈ groupHeaders b f comdat) : ∃ t ∈ groupHeaders new g comdat, t.index = place s.index ∧
      g.sections[place s.index]? = some t ∧ Regrouped [] b new f g place s t := by
    obtain ⟨m,kind,flag,ls⟩ := header_facts readf m
    obtain ⟨t,at_,index,keep⟩ := moved.kept s m ls
    have re := moved.groups s m ls kind t at_
    have kind' : t.kind = 17 := by
      simp only [LinkReference.Edited.keeps,Bool.and_eq_true,beq_iff_eq] at keep
      rw [← kind]; exact keep.1.1.1.1.2
    refine ⟨t,List.mem_filter.mpr ⟨by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_,?_⟩,index,at_,re⟩
    rw [kind',re.flags,flag]; simp
  have back {t} (m : t ∈ groupHeaders new g comdat) : ∃ s ∈ groupHeaders b f comdat, t.index = place s.index := by
    obtain ⟨m,kind,flag,ls⟩ := header_facts readg m
    obtain ⟨s,ms,lss,index⟩ := moved.onto t m ls
    obtain ⟨t',at_,index',keep⟩ := moved.kept s ms lss
    have same : t' = t := LinkReference.Edited.read_single readg (by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_) m (index'.trans index.symm)
    subst same
    have kind' : s.kind = 17 := by
      simp only [LinkReference.Edited.keeps,Bool.and_eq_true,beq_iff_eq] at keep
      rw [← kind]; exact keep.1.1.1.1.2.symm
    have re := moved.groups s ms lss kind' t' at_
    refine ⟨s,List.mem_filter.mpr ⟨ms,?_⟩,index⟩
    rw [kind',← re.flags,flag]; simp
  have numbers : (groupHeaders b f comdat).map (fun s => place s.index) = (groupHeaders new g comdat).map (·.index) := by
    refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ h h' => absurd h (by omega)) ?_ ?_ ?_
    · rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ ((in_order readf).filter _)
      intro s t ms mt lt
      obtain ⟨ms,_,_,ls⟩ := header_facts readf ms
      obtain ⟨mt,_,_,lt'⟩ := header_facts readf mt
      exact moved.order s ms t mt ls lt' lt
    · rw [List.pairwise_map]; exact (in_order readg).filter _
    · refine (List.perm_ext_iff_of_nodup ?_ ?_).mpr fun n => ⟨fun m => ?_,fun m => ?_⟩
      · refine List.Pairwise.imp (R := (· < ·)) (fun h => by omega) ?_
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ ((in_order readf).filter _)
        intro s t ms mt lt
        obtain ⟨ms,_,_,ls⟩ := header_facts readf ms
        obtain ⟨mt,_,_,lt'⟩ := header_facts readf mt
        exact moved.order s ms t mt ls lt' lt
      · refine List.Pairwise.imp (R := (· < ·)) (fun h => by omega) ?_
        rw [List.pairwise_map]; exact (in_order readg).filter _
      · obtain ⟨s,ms,rfl⟩ := List.mem_map.mp m
        obtain ⟨t,mt,index,_⟩ := forth ms
        exact List.mem_map.mpr ⟨t,mt,index⟩
      · obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
        obtain ⟨s,ms,index⟩ := back mt
        exact List.mem_map.mpr ⟨s,ms,index.symm⟩
  have len : (groupHeaders b f comdat).length = (groupHeaders new g comdat).length := by simpa using congrArg List.length numbers
  rw [List.forall₂_iff_get]
  refine ⟨len,fun i hs ht => ?_⟩
  obtain ⟨t,mt,index,at_,re⟩ := forth (List.getElem_mem hs)
  have index' : (groupHeaders new g comdat)[i].index = place (groupHeaders b f comdat)[i].index := by
    have := congrArg (·[i]?) numbers
    simpa [hs,ht] using this.symm
  have same : t = (groupHeaders new g comdat)[i] :=
    LinkReference.Edited.read_single readg (header_facts readg mt).1 (header_facts readg (List.getElem_mem ht)).1 (index.trans index'.symm)
  rw [List.get_eq_getElem,List.get_eq_getElem,← same]
  exact ⟨at_,re⟩

/-- What is still assumed about the groups of an object that a compiler wrote. -/
structure OwnGroups (b new : ByteArray) (f g : FileInfo) : Prop where
  ordered : orderedBindings f = true
  /-- A group has sections with contents and their relocations, and no tables of symbols or names. -/
  housed : ∀ s ∈ groupHeaders b f true, ∀ j < s.size/4 - 1, ∃ c, f.sections[Relr.Elf.number b (s.start+4+j*4) 4]? = some c ∧
    (lasting c = true ∨ c.relocations = true)
  /-- No signature has a symbol version. The edits can change it. -/
  unversioned : (∀ s ∈ groupHeaders b f true, ∀ sym n, f.symbols[s.info]? = some sym → groupName b f sym = .ok n → 64 ∉ n ∧ ∀ x ∈ n, x < 256) ∧
    ∀ t ∈ groupHeaders new g true, ∀ sym n, g.symbols[t.info]? = some sym → groupName new g sym = .ok n → 64 ∉ n

/-- The sections with contents of a file, with their new numbers. -/
def Placed (f : FileInfo) (place : Nat → Nat) (idx x : Nat) : Prop :=
  ∃ j c, f.sections[j]? = some c ∧ lasting c = true ∧ x = place j + LinkIndex.stride * idx

private theorem group_facts {flags idx : Nat} {b : ByteArray} {f : FileInfo} {s : Section} {G : Group} (ok : readGroupAs flags idx b f s = .ok G) :
    8 ≤ s.size ∧ Relr.Elf.number b s.start 4 = flags ∧ ∃ sym n, f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok n ∧
      G = ⟨key n,(List.range (s.size/4 - 1)).map fun j => Relr.Elf.number b (s.start+4+j*4) 4 + LinkIndex.stride * idx⟩ := by
  unfold readGroupAs at ok
  obtain ⟨_,shape,ok⟩ := LinkObjects.bind_read ok
  have shape := LinkObjects.checked shape
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_iff] at shape
  split at ok
  case h_2 => cases ok
  rename_i sym at_
  obtain ⟨n,sign,ok⟩ := LinkObjects.bind_read ok
  obtain ⟨_,_,ok⟩ := LinkObjects.bind_read ok
  cases ok
  exact ⟨shape.1.1.2,shape.2,sym,n,at_,sign,by simp [List.map_map,Function.comp_def]⟩

theorem read_numbers {idx : Nat} {b : ByteArray} {f : FileInfo} {ss : List Section} {gs : List Group} (ok : ss.mapM (readGroup idx b f) = .ok gs) :
    ∀ G ∈ gs, ∀ x ∈ G.sections, ∃ p, x = Relr.Elf.number b p 4 + LinkIndex.stride * idx := by
  intro G mG x mx
  obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem mG
  have each := reads_each ok
  obtain ⟨_,_,_,_,_,_,eq⟩ := group_facts ((List.forall₂_iff_get.mp each).2 i (each.length_eq ▸ hi) hi)
  rw [List.get_eq_getElem] at eq
  rw [eq] at mx
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mx
  exact ⟨_,rfl⟩

private theorem plain_base {n : List Nat} (no : 64 ∉ n) : base n = n := by
  induction n with
  | nil => rfl
  | cons x n ih =>
    have ⟨ne,no⟩ : x ≠ 64 ∧ 64 ∉ n := by simpa [eq_comm] using no
    have := ih no
    unfold base at this ⊢
    simp [ne,this]

private theorem not_both {c : Section} (one : lasting c = true) (two : c.relocations = true) : False := by
  simp [lasting,two] at one

/-- The groups that the reference reads after its edits agree with those of the object, except for tables of relocations. -/
theorem edited_groups {idx : Nat} {gs os : List Group} (readf : readInfoAs 8 1 b = .ok f) (readg : readInfoAs 8 1 new = .ok g)
    (moved : Moved [] b new f g place symbol) (groups : (groupHeaders new g true).mapM (readGroup idx new g) = .ok gs)
    (ordinary : (groupHeaders new g false).mapM (readGroupAs 0 idx new g) = .ok os) (own : OwnGroups b new f g) :
    ∃ ideal, KeepsGroups b f place idx ideal ∧ List.Forall₂ (Alike (Placed f place idx)) ideal gs := by
  have heads := headers_moved readf readg moved true
  have named {s t} (ms : s ∈ groupHeaders b f true) (mt : t ∈ groupHeaders new g true) (re : Regrouped [] b new f g place s t) {sym' n'}
      (sy' : g.symbols[t.info]? = some sym') (na' : groupName new g sym' = .ok n') :
      ∃ sym, f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok n' := by
    have same := re.signature rfl
    simp only [LinkReference.Edited.signature,sy',na',Option.bind_some] at same
    cases sy : f.symbols[s.info]? with
    | none => simp [sy] at same
    | some sym =>
      rw [sy,Option.bind_some] at same
      cases na : groupName b f sym with
      | error _ => simp [na] at same
      | ok n =>
        simp only [na,Option.some.injEq] at same
        rw [plain_base (own.unversioned.2 t mt sym' n' sy' na'),plain_base (own.unversioned.1 s ms sym n sy na).1] at same
        exact ⟨sym,rfl,by rw [same,na]⟩
  have each := reads_each groups
  -- The header, its new copy and the group that the reference reads there.
  have three {s} (ms : s ∈ groupHeaders b f true) : ∃ t ∈ groupHeaders new g true, Regrouped [] b new f g place s t ∧ ∃ G, readGroup idx new g t = .ok G := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ms
    have ht : i < (groupHeaders new g true).length := heads.length_eq ▸ hi
    have hg : i < gs.length := each.length_eq ▸ ht
    exact ⟨_,List.getElem_mem ht,((List.forall₂_iff_get.mp heads).2 i hi ht).2,_,(List.forall₂_iff_get.mp each).2 i ht hg⟩
  refine ⟨_,⟨fun s m kind => ?_,fun s ms => ?_,own.ordered,rfl⟩,?_⟩
  · cases c : Relr.Elf.number b s.start 4 == 1 with
    | true =>
      obtain ⟨t,_,re,G,ok⟩ := three (List.mem_filter.mpr ⟨m,by simp [kind,c]⟩)
      have := (group_facts ok).1
      rw [re.size] at this
      exact ⟨this,by rw [beq_iff_eq.mp c]⟩
    | false =>
      have ms : s ∈ groupHeaders b f false := List.mem_filter.mpr ⟨m,by simp [kind,c]⟩
      obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem ms
      have heads := headers_moved readf readg moved false
      have each := reads_each ordinary
      have ht : i < (groupHeaders new g false).length := heads.length_eq ▸ hi
      have hg : i < os.length := each.length_eq ▸ ht
      have re := ((List.forall₂_iff_get.mp heads).2 i hi ht).2
      obtain ⟨size,flag,_⟩ := group_facts ((List.forall₂_iff_get.mp each).2 i ht hg)
      simp only [List.get_eq_getElem] at re size flag
      rw [re.size] at size
      rw [re.flags] at flag
      exact ⟨size,by rw [flag]; omega⟩
  · obtain ⟨t,mt,re,G,ok⟩ := three ms
    obtain ⟨_,_,sym',n',sy',na',_⟩ := group_facts ok
    obtain ⟨sym,sy,na⟩ := named ms mt re sy' na'
    exact ⟨sym,n',sy,na,(own.unversioned.1 s ms sym n' sy na).2⟩
  · rw [List.forall₂_map_left_iff]
    rw [List.forall₂_iff_get]
    refine ⟨heads.length_eq.trans each.length_eq,fun i hi hg => ?_⟩
    have ht : i < (groupHeaders new g true).length := heads.length_eq ▸ hi
    have ms := List.getElem_mem hi
    have mt := List.getElem_mem ht
    have re := ((List.forall₂_iff_get.mp heads).2 i hi ht).2
    have ok := (List.forall₂_iff_get.mp each).2 i ht hg
    simp only [List.get_eq_getElem] at re ok ⊢
    generalize (groupHeaders b f true)[i] = s at ms re ⊢
    generalize (groupHeaders new g true)[i] = t at mt re ok
    generalize gs[i] = G at ok ⊢
    obtain ⟨_,_,sym',n',sy',na',rfl⟩ := group_facts ok
    obtain ⟨sym,sy,na⟩ := named ms mt re sy' na'
    refine ⟨by simp [signatureOf,sy,na],fun x placed => ?_⟩
    obtain ⟨j,c,at_,ls,rfl⟩ := placed
    have here : c ∈ f.sections.toList := by rw [← Array.getElem?_toList] at at_; exact List.mem_of_getElem? at_
    have index := LinkReference.Edited.read_sections readf at_
    simp only [List.mem_map,List.mem_range,Nat.add_right_cancel_iff,re.size]
    refine exists_congr fun k => and_congr_right fun lt => ?_
    obtain ⟨d,there,kind⟩ := own.housed s ms k lt
    have member := re.members k lt
    have index' := LinkReference.Edited.read_sections readf there
    rcases kind with ls' | rel
    · rw [member.1 d there index' ls']
    · obtain ⟨t',new_,rel',_⟩ := member.2 d there rel
      constructor
      · intro eq
        have := moved.own c here ls (Relr.Elf.number b (s.start+4+k*4) 4) (by rw [index]; exact eq)
        rw [this,index,at_,Option.some.injEq] at there
        subst there
        exact (not_both ls rel).elim
      · intro eq
        obtain ⟨t'',kept,_,keep⟩ := moved.kept c here ls
        rw [index,← eq,new_,Option.some.injEq] at kept
        subst kept
        simp only [LinkReference.Edited.keeps,Bool.and_eq_true] at keep
        exact (not_both keep.1.1.1.1.1 rel').elim
#print axioms losers_alike
#print axioms edited_groups
end bald_resolve_comdat
