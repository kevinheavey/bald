import BindGroups
import Followers
import SystemLinkGroups

/-! Bald and the Lean linker drop the same sections with COMDAT groups, for every kind of output. `BindGroups` says this about the older rules for freestanding links. Here the sections
that describe a lost one with SHF_LINK_ORDER go too, as `drop_followers` does it. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat
open bald_input_types (ObjectFile)
open Relr.Elf.Objects (FileInfo Section)
open LinkResolve (Group losers Masked)
open LinkObjects (key groupHeaders)
open SystemLink (Entered)
open SystemLink.Groups (Lost Signed title)
variable {σ τ : Type} [Foreign σ] [bald_output_apply_types.Foreign τ]

/-- The groups of a file, with a number for the file in those of the sections. -/
private def rows (b : ByteArray) (f : FileInfo) (p : Nat) : List Group := (SystemLink.Groups.groups b f).map fun g => ⟨key g.1,g.2.map (· + LinkIndex.stride * p)⟩

private theorem word_low (b : ByteArray) (p : Nat) : Relr.Elf.number b p 4 < 2^32 := by
  have small : ∀ xs : List Nat, (∀ x ∈ xs, x < 256) → Relr.value xs < 256 ^ xs.length := by
    intro xs
    induction xs with
    | nil => simp [Relr.value]
    | cons x xs ih =>
      intro h
      have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
      have := h x List.mem_cons_self
      simp only [Relr.value,List.length_cons,Nat.pow_succ]
      omega
  have := small (Relr.Store.read (Relr.Elf.bytes b) p 4) fun x mem => by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    unfold Relr.Elf.bytes
    split
    · exact UInt8.toNat_lt _
    · omega
  simpa [Relr.Elf.number,Relr.Store.read] using this

private theorem listed_small {b : ByteArray} {f : FileInfo} {g} (mem : g ∈ SystemLink.Groups.groups b f) : ∀ j ∈ g.2, j < 2^32 := by
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp mem
  intro j mj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp mj
  exact word_low _ _

/-- What the parser made of the groups and headers of a file, as the walks over groups and followers get it. -/
structure ReadGroups (look : BaldStage.Lookup) (v : ObjectFile (σ := σ)) (u : BaldStage.Parsed τ) (b : ByteArray) (f : FileInfo) : Prop where
  indexed : BaldStage.Indexed look u b f
  carried : u.file.comdat_groups.val = v.comdat_groups.val.map grouped
  short : v.comdat_groups.val.length ≤ 2^32
  /-- No group is empty, and the flags are those of the ABI. -/
  shape : ∀ s ∈ f.sections.toList, s.kind = 17 → 8 ≤ s.size ∧ Relr.Elf.number b s.start 4 ≤ 1
  signed : Signed b f
  ordered : LinkObjects.orderedBindings f = true
  heads : v.sections.val.map (fun h => (h.sh_flags.val,h.sh_link.val)) = f.sections.toList.map fun s => (s.flags,s.link)
  /-- The first section is none, and no group lists it. -/
  first : (∀ s, f.sections[0]? = some s → s.flags = 0) ∧ ∀ g ∈ SystemLink.Groups.groups b f, 0 ∉ g.2
  /-- Groups list sections of the file. The Lean linker refuses others. -/
  inside : ∀ g ∈ SystemLink.Groups.groups b f, ∀ j ∈ g.2, j < f.sections.size

/-- **The files of a link**, in Bald's numbers. File `a` is the file `entry a` of those that the Lean linker loaded, whose bytes and tables are `B` and `F`. -/
structure AllGroups (τ : Type) [bald_output_apply_types.Foreign τ] (look : BaldStage.Lookup) (files : Slice (ObjectFile (σ := σ))) (walk : List Std.Usize) (es : List Entered) (entry : Nat → Nat)
    (B : Nat → ByteArray) (F : Nat → FileInfo) : Prop where
  few : files.val.length ≤ Std.U32.max
  file : ∀ (a : Nat) v, files.val[a]? = some v → (∃ o tidy lost, es[entry a]? = some (Entered.object o tidy lost)) ∧ ∃ u : BaldStage.Parsed τ, ReadGroups look v u (B (entry a)) (F (entry a))
  once : ∀ a b, a < files.val.length → b < files.val.length → entry a = entry b → a = b
  every : ∀ p f tidy lost, es[p]? = some (Entered.object f tidy lost) → ∃ a < files.val.length, entry a = p
  /-- The walk takes each file once, and those with COMDAT groups in the order of loading. -/
  perm : (walk.map (·.val)).Perm (List.range files.val.length)
  turns : ((walk.map (·.val)).filter fun a => !(SystemLink.Groups.groups (B (entry a)) (F (entry a))).isEmpty).Pairwise fun a b => entry a < entry b
  /-- Two signatures with one hash and length are equal. -/
  distinct : ∀ a b, a < files.val.length → b < files.val.length → ∀ g ∈ SystemLink.Groups.groups (B (entry a)) (F (entry a)), ∀ h ∈ SystemLink.Groups.groups (B (entry b)) (F (entry b)),
    look.hash g.1 = look.hash h.1 → g.1.length = h.1.length → g.1 = h.1

variable {look : BaldStage.Lookup} {files : Slice (ObjectFile (σ := σ))} {walk : List Std.Usize} {es : List Entered} {entry : Nat → Nat} {B : Nat → ByteArray} {F : Nat → FileInfo}

/-- The signature of a file's group with this number. -/
private def nameOf (b : ByteArray) (f : FileInfo) (k : Nat) : List Nat := ((f.sections.toList.filter fun s => s.kind == 17)[k]?).elim [] (signatureOf b f)

private theorem ReadGroups.same {v : ObjectFile (σ := σ)} {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo} (h : ReadGroups look v u b f) (p : Nat) :
    SameGroups look v (nameOf b f) id p (rows b f p) := by
  refine same_groups h.indexed h.carried ⟨h.shape,h.signed,h.ordered,?_⟩
  unfold rows SystemLink.Groups.groups
  rw [List.map_map]
  refine List.map_congr_left fun s _ => ?_
  simp only [Function.comp,SystemLink.Groups.listed,List.map_map,Group.mk.injEq]
  exact ⟨rfl,List.map_congr_left fun j _ => by simp [Nat.mul_comm 4 j]⟩

/-- The walk's lists of groups, for `masks_exact`. -/
private theorem AllGroups.order (h : AllGroups τ look files walk es entry B F) :
    SameOrder files walk look (fun a => nameOf (B (entry a)) (F (entry a))) (fun _ => id) ((List.range files.val.length).map entry)
      (walk.flatMap fun fi => rows (B (entry fi.val)) (F (entry fi.val)) (entry fi.val)) := by
  have signs {a v} (at_ : files.val[a]? = some v) {k} (mk : k ∈ comdats v) : ∃ g ∈ SystemLink.Groups.groups (B (entry a)) (F (entry a)), g.1 = nameOf (B (entry a)) (F (entry a)) k := by
    obtain ⟨_,u,read⟩ := h.file a v at_
    have same := (read.same (entry a))
    have : (⟨key (nameOf (B (entry a)) (F (entry a)) k),(sectionsOf v k).map fun j => id j + LinkIndex.stride * entry a⟩ : Group) ∈ rows (B (entry a)) (F (entry a)) (entry a) := by
      rw [same.groups]; exact List.mem_map_of_mem mk
    obtain ⟨g,mg,eq⟩ := List.mem_map.mp this
    refine ⟨g,mg,LinkObjects.key_unique ?_ (same.spelled k mk) (congrArg Group.signature eq)⟩
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    obtain ⟨sym,n,at_,named,small⟩ := read.signed s ms
    simpa [title,at_,named] using small
  refine ⟨h.few,fun fi m => ?_,fun v m => ?_,?_,by simp,⟨fun a => rows (B (entry a)) (F (entry a)) (entry a),rfl,fun a v n at_ slot => ?_⟩,fun a b v w hv hw k mk l ml e1 e2 => ?_⟩
  · exact List.mem_range.mp (h.perm.mem_iff.mp (List.mem_map_of_mem m))
  · obtain ⟨a,at_⟩ := List.getElem?_of_mem m
    obtain ⟨_,u,read⟩ := h.file a v at_
    exact read.short
  · exact List.Nodup.map_on (fun a ma b mb e => h.once a b (List.mem_range.mp ma) (List.mem_range.mp mb) e) List.nodup_range
  · have lt := (List.getElem?_eq_some_iff.mp at_).1
    rw [List.getElem?_map,List.getElem?_range lt] at slot
    cases slot
    obtain ⟨_,u,read⟩ := h.file a v at_
    exact read.same (entry a)
  · obtain ⟨g,mg,eg⟩ := signs hv mk
    obtain ⟨g',mg',eg'⟩ := signs hw ml
    rw [← eg,← eg'] at e1 e2 ⊢
    exact h.distinct a b (List.getElem?_eq_some_iff.mp hv).1 (List.getElem?_eq_some_iff.mp hw).1 g mg g' mg' e1 e2

/-- Bald's walk has a losing group with a section exactly if the Lean linker has one. -/
private theorem AllGroups.loses (h : AllGroups τ look files walk es entry B F) {a : Nat} (la : a < files.val.length) {j : Nat} (small : j < 2^32) :
    Masked [] (walk.flatMap fun fi => rows (B (entry fi.val)) (F (entry fi.val)) (entry fi.val)) (j + LinkIndex.stride * entry a) ↔
      ∃ g, Lost es B F (entry a) g ∧ j ∈ g.2 := by
  have own {i : Nat} (li : i < files.val.length) : ∃ v, files.val[i]? = some v := ⟨_,List.getElem?_eq_getElem li⟩
  have there {fi} (m : fi ∈ walk) : fi.val < files.val.length := List.mem_range.mp (h.perm.mem_iff.mp (List.mem_map_of_mem m))
  have letters_ {i : Nat} (li : i < files.val.length) {g} (mg : g ∈ SystemLink.Groups.groups (B (entry i)) (F (entry i))) : ∀ x ∈ g.1, x < 256 := by
    obtain ⟨v,at_⟩ := own li
    obtain ⟨_,u,read⟩ := h.file i v at_
    obtain ⟨s,ms,rfl⟩ := List.mem_map.mp mg
    obtain ⟨sym,n,at_,named,small⟩ := read.signed s ms
    simpa [title,at_,named] using small
  have none_ : Masked [] (walk.flatMap fun fi => rows (B (entry fi.val)) (F (entry fi.val)) (entry fi.val)) (j + LinkIndex.stride * entry a) ↔
      ∃ before g after, (walk.flatMap fun fi => rows (B (entry fi.val)) (F (entry fi.val)) (entry fi.val)) = before ++ g :: after ∧ j + LinkIndex.stride * entry a ∈ g.sections ∧
        ∃ x ∈ before, x.signature = g.signature := by
    unfold Masked
    simp only [List.not_mem_nil,false_or]
  refine none_.trans ((SystemLink.Groups.by_parts (R := fun fi : Std.Usize => rows (B (entry fi.val)) (F (entry fi.val)) (entry fi.val)) (P := fun g => j + LinkIndex.stride * entry a ∈ g.sections)
    (Q := fun x g => x.signature = g.signature)).trans ?_)
  -- The files with groups come in the order of loading.
  have sorted : ∀ {w1 x w2}, walk = w1 ++ x :: w2 → SystemLink.Groups.groups (B (entry x.val)) (F (entry x.val)) ≠ [] → ∀ y, SystemLink.Groups.groups (B (entry y.val)) (F (entry y.val)) ≠ [] →
      (y ∈ w1 → entry y.val < entry x.val) ∧ (y ∈ w2 → entry x.val < entry y.val) := by
    intro w1 x w2 cut has y hy
    have t := h.turns
    rw [cut,List.map_append,List.map_cons,List.filter_append,List.filter_cons_of_pos (by simpa using has),List.pairwise_append] at t
    refine ⟨fun m => t.2.2 _ (List.mem_filter.mpr ⟨List.mem_map_of_mem m,by simpa using hy⟩) _ List.mem_cons_self,fun m => ?_⟩
    exact (List.pairwise_cons.mp t.2.1).1 _ (List.mem_filter.mpr ⟨List.mem_map_of_mem m,by simpa using hy⟩)
  constructor
  · rintro ⟨w1,x,w2,cut,before,g,after,eq,mem,seen⟩
    have mx : x ∈ walk := by rw [cut]; simp
    obtain ⟨l1,l2,e1,rfl,e2⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨k,l3,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp e2
    have mk : k ∈ SystemLink.Groups.groups (B (entry x.val)) (F (entry x.val)) := by rw [e1]; simp
    obtain ⟨i,mi,num⟩ := List.mem_map.mp mem
    have si := listed_small mk i mi
    have both : entry x.val = entry a ∧ i = j := by unfold LinkIndex.stride at num; omega
    have is := h.once _ _ (there mx) la both.1
    obtain rfl := both.2
    rw [is] at e1 mk
    refine ⟨k,⟨l1,l3,e1,?_⟩,mi⟩
    rcases seen with ⟨y,my,same⟩ | ⟨y,my,z,mz,same⟩
    · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp my
      have mm' : m ∈ SystemLink.Groups.groups (B (entry a)) (F (entry a)) := by rw [e1]; exact List.mem_append_left _ mm
      exact .inl (List.mem_map.mpr ⟨m,mm,LinkObjects.key_unique (letters_ la mm') (letters_ la mk) same⟩)
    · obtain ⟨m,mm,rfl⟩ := List.mem_map.mp mz
      have ly := there (show y ∈ walk by rw [cut]; simp [my])
      obtain ⟨v,at_⟩ := own ly
      obtain ⟨⟨o,t,l,entered⟩,_⟩ := h.file _ v at_
      have less := (sorted cut (by rw [is]; exact List.ne_nil_of_mem mk) y (List.ne_nil_of_mem mm)).1 my
      rw [is] at less
      exact .inr ⟨_,less,o,t,l,entered,List.mem_map.mpr ⟨m,mm,LinkObjects.key_unique (letters_ ly mm) (letters_ la mk) same⟩⟩
  · rintro ⟨g,⟨before,after,e1,seen⟩,mem⟩
    have mg : g ∈ SystemLink.Groups.groups (B (entry a)) (F (entry a)) := by rw [e1]; simp
    obtain ⟨x,mx,is⟩ := List.mem_map.mp (h.perm.mem_iff.mpr (List.mem_range.mpr la))
    obtain ⟨w1,w2,cut⟩ := List.append_of_mem mx
    refine ⟨w1,x,w2,cut,_,⟨key g.1,g.2.map (· + LinkIndex.stride * entry a)⟩,_,by rw [is,rows,e1,List.map_append,List.map_cons],List.mem_map.mpr ⟨j,mem,rfl⟩,?_⟩
    rcases seen with old | ⟨q,less,o,t,l,entered,old⟩
    · obtain ⟨m,mm,same⟩ := List.mem_map.mp old
      exact .inl ⟨_,List.mem_map_of_mem mm,congrArg key same⟩
    · obtain ⟨m,mm,same⟩ := List.mem_map.mp old
      obtain ⟨c,lc,rfl⟩ := h.every q o t l entered
      obtain ⟨y,my,iy⟩ := List.mem_map.mp (h.perm.mem_iff.mpr (List.mem_range.mpr lc))
      subst iy
      refine .inr ⟨y,?_,_,List.mem_map_of_mem mm,congrArg key same⟩
      have := sorted cut (by rw [is]; exact List.ne_nil_of_mem mg) y (List.ne_nil_of_mem mm)
      rw [cut] at my
      rcases List.mem_append.mp my with my | my
      · exact my
      · rcases List.mem_cons.mp my with rfl | my
        · rw [is] at less; omega
        · have := this.2 my; rw [is] at this; omega

/-! ## The sections that follow -/

/-- What `drop_link_order_dependents` makes of a mask. Only files that lost a section and may have followers get the walk. -/
def Trailed (v : ObjectFile (σ := σ)) : Option (alloc.vec.Vec Bool) → Option (alloc.vec.Vec Bool) → Prop
  | none, none => True
  | some m, some m' => m'.val = m.val ∧ (∀ h ∈ v.sections.val, h.sh_flags.val &&& 128 = 0) ∨
      ∃ dropped s dropped', drop_followers v.link_order_sections v.sections v.sec_class m.deref dropped = ok (s,dropped') ∧ m'.val = s.val ∧ Listed v.link_order_sections v.sections ∧
        ∀ b : Std.U64, dropped = some b → b.val + room m.val v.sections.val ≤ Std.U64.max
  | _, _ => False

/-- **A file's mask marks exactly the sections that the Lean linker drops from it**: those of the COMDAT groups that lost, and the ones that describe them with SHF_LINK_ORDER. `lost` has
the groups that lost in each of the 16 shards, and `first` is the mask before `drop_followers`. -/
theorem system_masks (h : AllGroups τ look files walk es entry B F) (tables : SystemLink.Groups.Tables es B F) {base needs} {c : SystemLink.Choosing} (history : c.History base needs es)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (v : ObjectFile) (at_ : files.val[nat file]? = some v) {first mask : Option (alloc.vec.Vec Bool)}
    (marks : Marks v.comdat_groups v.sections.val.length (own lost file) first) (followed : Trailed v first mask)
    {o tidy : SystemLink.ObjectFile} {gone : Std.HashSet Nat} (entered : es[entry (nat file)]? = some (Entered.object o tidy gone)) (few : v.sections.val.length ≤ 2^32) :
    ∀ sec < v.sections.val.length, gone.contains sec = mask.any (·.val.getD sec false) := by
  have la := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_,u,read⟩ := h.file _ v at_
  have slot : ((List.range files.val.length).map entry)[nat file]? = some (entry (nat file)) := by rw [List.getElem?_map,List.getElem?_range la]; rfl
  -- The mask before the followers.
  have lost_ : ∀ j < v.sections.val.length, (first.any fun m => m.val.getD j false) = true ↔ ∃ g, Lost es B F (entry (nat file)) g ∧ j ∈ g.2 := by
    intro j lj
    rw [masks_exact h.order sharded read.indexed.shards (fun _ _ => id) lost count each file v at_ _ first marks slot j lj (lt_of_lt_of_le lj few) (fun _ e => e),
      List.contains_iff_mem,LinkResolve.losers_exact]
    exact h.loses la (lt_of_lt_of_le lj few)
  have header {n : Nat} {x} (hx : v.sections.val[n]? = some x) : ∃ s, (F (entry (nat file))).sections[n]? = some s ∧ s.flags = x.sh_flags.val ∧ s.link = x.sh_link.val := by
    have eq := congrArg (·[n]?) read.heads
    simp only [List.getElem?_map,hx,Option.map_some,Array.getElem?_toList] at eq
    obtain ⟨s,hs,e⟩ := Option.map_eq_some_iff.mp eq.symm
    exact ⟨s,hs,congrArg Prod.fst e,congrArg Prod.snd e⟩
  have wide : v.sections.val.length = (F (entry (nat file))).sections.size := by simpa using congrArg List.length read.heads
  have linked {n owner : Nat} : (n,owner) ∈ SystemLink.linkedSections (F (entry (nat file))).sections.toList ↔
      ∃ x, v.sections.val[n]? = some x ∧ x.sh_flags.val &&& 128 ≠ 0 ∧ x.sh_link.val = owner := by
    unfold SystemLink.linkedSections
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨⟨s,i⟩,m,eq⟩
      dsimp only at eq
      split at eq
      · cases eq
        have hs := List.mem_zipIdx_iff_getElem?.mp m
        rw [Array.getElem?_toList] at hs
        have ln : n < v.sections.val.length := by rw [wide]; exact (Array.getElem?_eq_some_iff.mp hs).1
        obtain ⟨s',hs',e1,e2⟩ := header (List.getElem?_eq_getElem ln)
        cases Option.some.inj (hs'.symm.trans hs)
        rename_i flag
        exact ⟨_,List.getElem?_eq_getElem ln,by rw [← e1]; simpa using flag,e2.symm⟩
      · cases eq
    · rintro ⟨x,hx,flag,rfl⟩
      obtain ⟨s,hs,e1,e2⟩ := header hx
      exact ⟨(s,n),List.mem_zipIdx_iff_getElem?.mpr (by rw [Array.getElem?_toList]; exact hs),by dsimp only; rw [ite_eq_left (by rw [e1]; simpa using flag),e2]⟩
  -- Section zero never goes.
  have zero {g} (l : Lost es B F (entry (nat file)) g) : ¬SystemLink.Goes (SystemLink.linkedSections (F (entry (nat file))).sections.toList) g.2 0 := by
    intro goes
    cases goes with
    | member m =>
      obtain ⟨before,after,e,_⟩ := l
      exact read.first.2 g (by rw [e]; simp) m
    | describes link _ =>
      obtain ⟨x,hx,flag,_⟩ := linked.mp link
      obtain ⟨s,hs,e,_⟩ := header hx
      rw [read.first.1 s hs] at e
      rw [← e] at flag
      exact flag rfl
  have own_ {g} (l : Lost es B F (entry (nat file)) g) : g ∈ SystemLink.Groups.groups (B (entry (nat file))) (F (entry (nat file))) := by
    obtain ⟨before,after,e,_⟩ := l; rw [e]; simp
  have some_ : ∀ {ms : List Nat} {n}, SystemLink.Goes (SystemLink.linkedSections (F (entry (nat file))).sections.toList) ms n → ∃ j, j ∈ ms := by
    intro ms n goes
    induction goes with
    | member m => exact ⟨_,m⟩
    | describes _ _ ih => exact ih
  intro sec lsec
  rw [Bool.eq_iff_iff,SystemLink.Groups.dropped_exact history tables entered sec]
  cases first with
  | none =>
    cases mask with
    | some => exact followed.elim
    | none =>
      refine ⟨fun ⟨g,l,goes⟩ => ?_,fun e => by cases e⟩
      obtain ⟨j,mj⟩ := some_ goes
      exact absurd ((lost_ j (by rw [wide]; exact read.inside g (own_ l) j mj)).mpr ⟨g,l,mj⟩) (by simp)
  | some m =>
    cases mask with
    | none => exact followed.elim
    | some m' =>
      have size : m.val.length = v.sections.val.length := marks.2.1
      have bit {xs : List Bool} {n : Nat} : xs.getD n false = true ↔ xs[n]? = some true := by
        rw [List.getD_eq_getElem?_getD]
        cases xs[n]? with
        | none => simp
        | some x => cases x <;> simp
      simp only [Option.any_some] at lost_ ⊢
      rw [bit]
      have began {n : Nat} : m.val[n]? = some true ↔ ∃ g, Lost es B F (entry (nat file)) g ∧ n ∈ g.2 := by
        constructor
        · intro on
          exact (lost_ n (by rw [← size]; exact (List.getElem?_eq_some_iff.mp on).1)).mp (bit.mpr on)
        · rintro ⟨g,l,mem⟩
          exact bit.mp ((lost_ n (by rw [wide]; exact read.inside g (own_ l) n mem)).mpr ⟨g,l,mem⟩)
      rcases followed with ⟨same,none_⟩ | ⟨dropped,s,dropped',ran,same,all,fits⟩
      · rw [same,began]
        refine exists_congr fun g => and_congr_right fun _ => ⟨fun goes => ?_,.member⟩
        cases goes with
        | member mem => exact mem
        | describes link _ =>
          obtain ⟨x,hx,flag,_⟩ := linked.mp link
          exact absurd (none_ x (List.mem_of_getElem? hx)) flag
      · have plain : m.deref.val = m.val := by unfold alloc.vec.Vec.deref; exact Slice.from_val _ _
        obtain ⟨s',d',ran',_,goes⟩ := followers_exact v.link_order_sections v.sections v.sec_class m.deref dropped (plain ▸ size) all (plain ▸ fits)
        have : s = s' := by
          have := ran.symm.trans ran'
          simp only [ok.injEq,Prod.mk.injEq] at this
          exact this.1
        subst this
        rw [same,goes sec,plain]
        clear lsec
        constructor
        · rintro ⟨g,l,going⟩
          induction going with
          | member mem => exact .lost (began.mpr ⟨g,l,mem⟩)
          | @describes n owner link up ih =>
            obtain ⟨x,hx,flag,rfl⟩ := linked.mp link
            exact .follows hx flag (fun e => zero l (e ▸ up)) ih
        · intro going
          induction going with
          | lost on => obtain ⟨g,l,mem⟩ := began.mp on; exact ⟨g,l,.member mem⟩
          | follows hx flag _ _ ih =>
            obtain ⟨g,l,up⟩ := ih
            exact ⟨g,l,.describes (linked.mpr ⟨_,hx,flag,rfl⟩) up⟩

#print axioms system_masks
end bald_resolve_comdat
