import ComdatOwners
import BaldStage

/-! Bald and the reference drop the same COMDAT groups of the same objects. Bald numbers sections by file. The reference uses
one number for all, and the numbers of the objects after its edits. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat
open bald_input_types (ObjectFile ComdatGroup)
open LinkResolve (Group losers)
open LinkObjects (key)
variable {σ : Type} [Foreign σ]

/-- The numbers of the COMDAT groups of a file. The others only keep their sections together. -/
def comdats (v : ObjectFile (σ := σ)) : List Nat := (List.range v.comdat_groups.val.length).filter fun k => (v.comdat_groups.val[k]?).any (·.comdat)

/-- The sections of a group. -/
def sectionsOf (v : ObjectFile (σ := σ)) (k : Nat) : List Nat := ((v.comdat_groups.val[k]?).map fun g => g.members.val.map nat).getD []

/-- Both linkers have the same COMDAT groups in one file. `names` are the signatures, and `place` gives the numbers that the
sections have after the edits of the reference, which has this file under the number `idx`. -/
structure SameGroups (look : BaldStage.Lookup) (v : ObjectFile (σ := σ)) (names : Nat → List Nat) (place : Nat → Nat) (idx : Nat) (groups : List Group) : Prop where
  signature : ∀ k g, v.comdat_groups.val[k]? = some g → g.comdat = true →
    g.confirm.val = look.hash (names k) ∧ g.sig_len.val = (names k).length ∧ g.shard.val = look.route (names k)
  spelled : ∀ k ∈ comdats v, ∀ b ∈ names k, b < 256
  groups : groups = (comdats v).map fun k => ⟨key (names k),(sectionsOf v k).map fun j => place j + LinkIndex.stride * idx⟩

private theorem losers_map (move : Nat → Nat) : ∀ (gs : List Group) (seen : List Nat),
    losers seen (gs.map fun g => ⟨g.signature,g.sections.map move⟩) = (losers seen gs).map move := by
  intro gs
  induction gs with
  | nil => intro seen; rfl
  | cons g gs ih =>
    intro seen
    simp only [List.map_cons,losers]
    split <;> simp [ih]

/-- The group with the number `k` of file `a`, with Bald's numbers of sections. -/
private def groupAt (v : ObjectFile (σ := σ)) (names : Nat → Nat → List Nat) (a k : Nat) : Group :=
  ⟨key (names a k),(sectionsOf v k).map (Nat.pair a)⟩

private def rowAt (files : Slice (ObjectFile (σ := σ))) (names : Nat → Nat → List Nat) (e : Entry) : Group :=
  ⟨key (names (nat e.2.2.file) (nat e.2.2.group)),
    ((files.val[nat e.2.2.file]?).elim [] fun v => members v.comdat_groups e.2.2).map (Nat.pair (nat e.2.2.file))⟩

private abbrev word (k : Nat) : Std.U32 := ⟨BitVec.ofNat 32 k⟩

private theorem small32 {n : Nat} (h : n < 2^32) : nat (⟨BitVec.ofNat 32 n⟩ : Std.U32) = n := by
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]

private theorem entry_of {files : Slice (ObjectFile (σ := σ))} {walk : List Std.Usize} (few : files.val.length ≤ Std.U32.max)
    (short : ∀ v ∈ files.val, v.comdat_groups.val.length ≤ 2^32) {e : Entry} (m : e ∈ entries files walk) :
    ∃ v g, files.val[nat e.2.2.file]? = some v ∧ nat e.2.2.group ∈ comdats v ∧ v.comdat_groups.val[nat e.2.2.group]? = some g ∧ g.comdat = true ∧
      e.1 = g.shard.val ∧ e.2.1 = (g.confirm,g.sig_len) := by
  obtain ⟨fi,_,m⟩ := List.mem_flatMap.mp m
  cases at_ : files.val[fi.val]? with
  | none => simp [at_] at m
  | some v =>
    simp only [at_] at m
    obtain ⟨k,mk,m⟩ := List.mem_flatMap.mp m
    obtain ⟨c,held,rfl⟩ := List.mem_map.mp m
    have lt := List.mem_range.mp mk
    have lk : k < 2^32 := lt_of_lt_of_le lt (short v (List.mem_of_getElem? at_))
    have num := small32 lk
    unfold claim at held
    have there : v.comdat_groups.val[k]? = some v.comdat_groups.val[k] := List.getElem?_eq_getElem lt
    change c ∈ (match v.comdat_groups.val[nat (⟨BitVec.ofNat 32 k⟩ : Std.U32)]? with | some g => _ | none => _) at held
    rw [num,there] at held
    simp only at held
    split at held
    case isFalse => cases held
    rename_i yes
    rw [List.mem_singleton.mp held]
    have file : nat (UScalar.cast .U32 fi : Std.U32) = fi.val := by
      have here := (List.getElem?_eq_some_iff.mp at_).1
      have top : Std.U32.max = 4294967295 := by rw [U32.max_eq]
      rw [nat,UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      change fi.val < 2^32
      omega
    refine ⟨v,_,by dsimp only; rw [file]; exact at_,?_,?_,yes,?_,rfl⟩
    · dsimp only; change nat (⟨BitVec.ofNat 32 k⟩ : Std.U32) ∈ _
      rw [num]; exact List.mem_filter.mpr ⟨mk,by rw [there]; exact yes⟩
    · dsimp only; change v.comdat_groups.val[nat (⟨BitVec.ofNat 32 k⟩ : Std.U32)]? = _
      rw [num]; exact there
    · simp [shardOf,there]

private theorem same_sections (v : ObjectFile (σ := σ)) (l : LostGroup) : members v.comdat_groups l = sectionsOf v (nat l.group) := rfl

/-- Bald's groups of one file, as rows of the reference. -/
private theorem rows_of {files : Slice (ObjectFile (σ := σ))} (few : files.val.length ≤ Std.U32.max) {names : Nat → Nat → List Nat} {fi : Std.Usize} {v}
    (at_ : files.val[fi.val]? = some v) (short : v.comdat_groups.val.length ≤ 2^32) :
    (groupsOf v fi).map (rowAt files names) = (comdats v).map (groupAt v names fi.val) := by
  have file : nat (UScalar.cast .U32 fi : Std.U32) = fi.val := by
    have here := (List.getElem?_eq_some_iff.mp at_).1
    have top : Std.U32.max = 4294967295 := by rw [U32.max_eq]
    rw [nat,UScalar.cast_val_eq]
    refine Nat.mod_eq_of_lt ?_
    change fi.val < 2^32
    omega
  rw [groupsOf,comdats,List.map_flatMap]
  have inside : ∀ k ∈ List.range v.comdat_groups.val.length, k < v.comdat_groups.val.length := fun k m => List.mem_range.mp m
  revert inside
  generalize List.range v.comdat_groups.val.length = ks
  intro inside
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have lt := inside k List.mem_cons_self
    have num : nat (⟨BitVec.ofNat 32 k⟩ : Std.U32) = k := small32 (lt_of_lt_of_le lt short)
    have there : v.comdat_groups.val[k]? = some v.comdat_groups.val[k] := List.getElem?_eq_getElem lt
    rw [List.flatMap_cons,ih fun k m => inside k (List.mem_cons_of_mem _ m),List.filter_cons]
    have one : (claim v fi (word k)) = if v.comdat_groups.val[k].comdat then
        [((v.comdat_groups.val[k].confirm,v.comdat_groups.val[k].sig_len),⟨(UScalar.cast .U32 fi : Std.U32),
          (v.comdat_bytes.val[nat (word k)]?).getD bald_input_types.COMDAT_BYTES_UNKNOWN,word k⟩)] else [] := by
      unfold claim
      have : v.comdat_groups.val[nat (word k)]? = some v.comdat_groups.val[k] := by
        rw [show nat (word k) = k from num]; exact there
      rw [this]
    refine (congrArg (· ++ _) (congrArg (List.map (rowAt files names)) (congrArg (List.map _) one))).trans ?_
    rw [there]
    cases yes : v.comdat_groups.val[k].comdat with
    | false => simp [yes]
    | true =>
      simp only [yes,ite_true,Option.any_some,List.map_cons,List.map_nil,List.singleton_append]
      congr 1
      have num' : nat (word k) = k := num
      simp only [rowAt,groupAt,file,num',at_,Option.elim_some,same_sections]

/-- The files of Bald in the order in which it takes their groups, and those of the reference in the order of loading. -/
structure SameOrder (files : Slice (ObjectFile (σ := σ))) (walk : List Std.Usize) (look : BaldStage.Lookup) (names : Nat → Nat → List Nat)
    (place : Nat → Nat → Nat) (slots : List Nat) (competing : List Group) : Prop where
  few : files.val.length ≤ Std.U32.max
  inside : ∀ fi ∈ walk, fi.val < files.val.length
  short : ∀ v ∈ files.val, v.comdat_groups.val.length ≤ 2^32
  once : slots.Nodup
  length : slots.length = files.val.length
  /-- The groups of each file, one after the other. -/
  groups : ∃ groups : Nat → List Group, competing = walk.flatMap (fun fi => groups fi.val) ∧
    ∀ (a : Nat) v n, files.val[a]? = some v → slots[a]? = some n → SameGroups look v (names a) (place a) n (groups a)
  /-- Two signatures with one hash and length are equal. -/
  distinct : ∀ a b v w, files.val[a]? = some v → files.val[b]? = some w → ∀ k ∈ comdats v, ∀ l ∈ comdats w,
    look.hash (names a k) = look.hash (names b l) → (names a k).length = (names b l).length → names a k = names b l

private theorem reference {files : Slice (ObjectFile (σ := σ))} {walk look names place slots competing}
    (h : SameOrder files walk look names place slots competing) : Reference files walk (rowAt files names) Nat.pair := by
  obtain ⟨groups,_,each⟩ := h.groups
  have pick {a v} (at_ : files.val[a]? = some v) : ∃ n, slots[a]? = some n :=
    ⟨_,List.getElem?_eq_getElem (h.length ▸ (List.getElem?_eq_some_iff.mp at_).1)⟩
  refine ⟨fun a ma b mb => ?_,fun e _ f at_ => by simp only [rowAt,at_,Option.elim_some],fun a b c d eq => Nat.pair_eq_pair.mp eq⟩
  obtain ⟨v,g,fv,kv,gv,cv,sv,ev⟩ := entry_of h.few h.short ma
  obtain ⟨w,i,fw,kw,gw,cw,sw,ew⟩ := entry_of h.few h.short mb
  obtain ⟨_,slotv⟩ := pick fv
  obtain ⟨_,slotw⟩ := pick fw
  have one := each _ _ _ fv slotv
  have two := each _ _ _ fw slotw
  obtain ⟨hv,lv,rv⟩ := one.signature _ _ gv cv
  obtain ⟨hw,lw,rw_⟩ := two.signature _ _ gw cw
  change key _ = key _ ↔ _
  rw [sv,sw,ev,ew,Prod.mk.injEq]
  constructor
  · intro same
    have same := LinkObjects.key_unique (one.spelled _ kv) (two.spelled _ kw) same
    exact ⟨by rw [rv,rw_,same],UScalar.eq_of_val_eq (by rw [hv,hw,same]),UScalar.eq_of_val_eq (by rw [lv,lw,same])⟩
  · rintro ⟨_,c,l⟩
    exact congrArg key (h.distinct _ _ _ _ fv fw _ kv _ kw (by rw [← hv,← hw,c]) (by rw [← lv,← lw,l]))

/-- The number that the reference gives to a section of Bald. -/
private def moved (place : Nat → Nat → Nat) (slots : List Nat) (p : Nat) : Nat :=
  place p.unpair.1 p.unpair.2 + LinkIndex.stride * slots.getD p.unpair.1 0

private theorem competing_rows {files : Slice (ObjectFile (σ := σ))} {walk look names place slots competing}
    (h : SameOrder files walk look names place slots competing) :
    competing = ((entries files walk).map (rowAt files names)).map fun g => ⟨g.signature,g.sections.map (moved place slots)⟩ := by
  obtain ⟨groups,eq,each⟩ := h.groups
  rw [eq,entries,List.map_flatMap,List.map_flatMap]
  refine List.flatMap_congr fun fi m => ?_
  have lt := h.inside fi m
  have at_ : files.val[fi.val]? = some files.val[fi.val] := List.getElem?_eq_getElem lt
  have slot : slots[fi.val]? = some (slots[fi.val]'(h.length ▸ lt)) := List.getElem?_eq_getElem _
  rw [at_]
  dsimp only
  rw [rows_of h.few at_ (h.short _ (List.getElem_mem lt)),(each _ _ _ at_ slot).groups,List.map_map]
  refine List.map_congr_left fun k _ => ?_
  simp only [Function.comp,groupAt,List.map_map,Group.mk.injEq,true_and]
  refine List.map_congr_left fun j _ => ?_
  simp [moved,List.getD_eq_getElem?_getD,slot]

/-- A file's mask marks a section exactly if the reference drops it with a group that lost. This is for a section that the
edits keep, so that no other one has its new number. -/
theorem masks_exact {files : Slice (ObjectFile (σ := σ))} {walk look names place slots competing}
    (h : SameOrder files walk look names place slots competing) (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh)
    (routes : ∀ n, look.route n < 16) (small : ∀ a j, j < 2^32 → place a j < 2^32)
    (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (v : ObjectFile) (at_ : files.val[nat file]? = some v) (n : Nat) (mask : Option (alloc.vec.Vec Bool))
    (marks : Marks v.comdat_groups n (own lost file) mask) {slot : Nat} (here : slots[nat file]? = some slot) (j : Nat) (inside : j < n)
    (low : j < 2^32) (alone : ∀ i, place (nat file) i = place (nat file) j → i = j) :
    (mask.any fun m => m.val.getD j false) = (losers [] competing).contains (place (nat file) j + LinkIndex.stride * slot) := by
  obtain ⟨groups,_,rows⟩ := h.groups
  have shards : ∀ e ∈ entries files walk, e.1 < 16 := by
    intro e m
    obtain ⟨v,g,fv,kv,gv,cv,sv,_⟩ := entry_of h.few h.short m
    have slotv : slots[nat e.2.2.file]? = some (slots[nat e.2.2.file]'(h.length ▸ (List.getElem?_eq_some_iff.mp fv).1)) := List.getElem?_eq_getElem _
    rw [sv,((rows _ _ _ fv slotv).signature _ _ gv cv).2.2]
    exact routes _
  rw [discarded_exact (reference h) h.few sharded shards lost count each file v at_ n mask marks j inside,competing_rows h,losers_map,Bool.eq_iff_iff,
    decide_eq_true_iff,List.contains_iff_mem,List.mem_map]
  have self : moved place slots (Nat.pair (nat file) j) = place (nat file) j + LinkIndex.stride * slot := by
    simp [moved,List.getD_eq_getElem?_getD,here]
  constructor
  · intro m; exact ⟨_,m,self⟩
  · rintro ⟨p,m,eq⟩
    have found := m
    rw [LinkResolve.losers_exact] at m
    obtain ⟨before,g,after,split,mem,_⟩ := m
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp (show g ∈ _ by rw [split]; simp)
    obtain ⟨w,i,fw,_,gw,_⟩ := entry_of h.few h.short me
    simp only [rowAt,fw,Option.elim_some,same_sections,sectionsOf,gw,Option.map_some,Option.getD_some] at mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp mem
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp mq
    have qlow : nat x < 2^32 := x.bv.isLt
    have ltw : nat e.2.2.file < slots.length := h.length ▸ (List.getElem?_eq_some_iff.mp fw).1
    obtain ⟨sw,slotw⟩ : ∃ s, slots[nat e.2.2.file]? = some s := ⟨_,List.getElem?_eq_getElem ltw⟩
    have eq : place (nat e.2.2.file) (nat x) + LinkIndex.stride * sw = place (nat file) j + LinkIndex.stride * slot := by
      rw [← eq]; simp [moved,List.getD_eq_getElem?_getD,slotw]
    have a := small (nat e.2.2.file) _ qlow
    have b := small (nat file) _ low
    unfold LinkIndex.stride at eq
    have slots_ : sw = slot := by omega
    subst slots_
    have files_ : nat e.2.2.file = nat file := (h.once.getElem?_inj ltw).mp (slotw.trans here.symm)
    rw [files_] at eq found
    rw [alone (nat x) (by omega)] at found
    exact found

#print axioms masks_exact

/-! ## One file -/

open Relr.Elf (number)
open Relr.Elf.Objects (FileInfo Section)
open LinkObjects (groupName groupHeaders)
variable {τ : Type} [bald_output_apply_types.Foreign τ]

/-- The signature of a group. -/
def signatureOf (b : ByteArray) (f : FileInfo) (s : Section) : List Nat :=
  match f.symbols[s.info]? with
  | some sym => match groupName b f sym with
    | .ok n => n
    | .error _ => []
  | none => []

/-- The reference accepts the groups of a file, and its edits keep them. `groups` is what it reads afterwards. -/
structure KeepsGroups (b : ByteArray) (f : FileInfo) (place : Nat → Nat) (idx : Nat) (groups : List Group) : Prop where
  shape : ∀ s ∈ f.sections.toList, s.kind = 17 → 8 ≤ s.size ∧ Relr.Elf.number b s.start 4 ≤ 1
  named : ∀ s ∈ groupHeaders b f true, ∃ sym n, f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok n ∧ ∀ x ∈ n, x < 256
  ordered : LinkObjects.orderedBindings f = true
  groups : groups = (groupHeaders b f true).map fun s => ⟨key (signatureOf b f s),
    (List.range (s.size/4 - 1)).map fun j => place (Relr.Elf.number b (s.start+4+j*4) 4) + LinkIndex.stride * idx⟩

/-- The walk over groups and the parser have copies of one type. -/
def grouped (g : ComdatGroup) : bald_output_apply_types.bald_input_types.ComdatGroup := ⟨g.confirm,g.members,g.sig_len,g.shard,g.comdat⟩

private theorem by_index {α β γ : Type} {q : α → Bool} {p : β → Bool} {F : β → γ} : ∀ {us : List α} {hs : List β} {G : Nat → γ},
    us.length = hs.length → (∀ k u h, us[k]? = some u → hs[k]? = some h → q u = p h ∧ (p h = true → G k = F h)) →
    ((List.range us.length).filter fun k => (us[k]?).any q).map G = (hs.filter p).map F := by
  intro us
  induction us with
  | nil => intro hs G len _; rw [List.length_eq_zero_iff.mp len.symm]; rfl
  | cons u us ih =>
    intro hs G len each
    cases hs with
    | nil => cases len
    | cons h hs =>
      obtain ⟨same,row⟩ := each 0 u h rfl rfl
      have tail := ih (hs := hs) (G := fun k => G (k+1)) (by simpa using len) fun k u h a b => each (k+1) u h a b
      have shift : ((List.range us.length).map Nat.succ).filter (fun k => ((u::us)[k]?).any q) =
          ((List.range us.length).filter fun k => (us[k]?).any q).map Nat.succ := by
        rw [List.filter_map]; rfl
      rw [List.length_cons,List.range_succ_eq_map,List.filter_cons,List.filter_cons,shift,← same]
      have first : ((u::us)[0]?).any q = q u := rfl
      rw [first]
      split
      · rename_i yes
        rw [List.map_cons,List.map_cons,List.map_map,← tail,row (same ▸ yes)]; rfl
      · rw [List.map_map,← tail]; rfl

/-- So the parser's groups and those of the reference are the same. -/
theorem same_groups {look : BaldStage.Lookup} {v : ObjectFile (σ := σ)} {u : BaldStage.Parsed τ} {b : ByteArray} {f : FileInfo} {place : Nat → Nat} {idx : Nat}
    {groups : List Group} (indexed : BaldStage.Indexed look u b f) (carried : u.file.comdat_groups.val = v.comdat_groups.val.map grouped)
    (keeps : KeepsGroups b f place idx groups) :
    SameGroups look v (fun k => ((f.sections.toList.filter fun s => s.kind == 17)[k]?).elim [] (signatureOf b f)) place idx groups := by
  let all := f.sections.toList.filter fun s => s.kind == 17
  have rows := indexed.groups
  have every : (f.sections.toList.filter fun s => s.kind == 17 && decide (4 ≤ s.size)) = all := by
    refine List.filter_congr fun s m => ?_
    cases h : s.kind == 17 with
    | false => rfl
    | true => have := (keeps.shape s m (beq_iff_eq.mp h)).1; simp; omega
  rw [every,carried] at rows
  have len : v.comdat_groups.val.length = all.length := by simpa using rows.length_eq
  have pair {k : Nat} {g} (at_ : v.comdat_groups.val[k]? = some g) : ∃ s, all[k]? = some s ∧ BaldStage.SameGroup look b f (grouped g) s ∧ s ∈ f.sections.toList ∧ s.kind = 17 := by
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have there : all[k]? = some (all[k]'(len ▸ lt)) := List.getElem?_eq_getElem _
    have row := (List.forall₂_iff_get.mp rows).2 k (by simpa using lt) (len ▸ lt)
    have g_ := (List.getElem?_eq_some_iff.mp at_).2
    simp only [List.get_eq_getElem,List.getElem_map,g_] at row
    obtain ⟨m,kind⟩ := List.mem_filter.mp (List.mem_of_getElem? there)
    exact ⟨_,there,row,m,beq_iff_eq.mp kind⟩
  have header {s : Section} (m : s ∈ f.sections.toList) (kind : s.kind = 17) : (Relr.Elf.number b s.start 4 % 2 == 1) = ((Relr.Elf.number b s.start 4 == 1) == true) := by
    have := (keeps.shape s m kind).2
    interval_cases Relr.Elf.number b s.start 4 <;> rfl
  have heads : groupHeaders b f true = all.filter fun s => (Relr.Elf.number b s.start 4 == 1) == true := by
    simp only [groupHeaders,all,List.filter_filter]
    exact List.filter_congr fun s _ => Bool.and_comm _ _
  have sign {k : Nat} {g} (at_ : v.comdat_groups.val[k]? = some g) (yes : g.comdat = true) : ∃ s sym n, all[k]? = some s ∧ BaldStage.SameGroup look b f (grouped g) s ∧
      f.symbols[s.info]? = some sym ∧ groupName b f sym = .ok n ∧ (∀ x ∈ n, x < 256) ∧ signatureOf b f s = n := by
    obtain ⟨s,there,same,m,kind⟩ := pair at_
    have : (Relr.Elf.number b s.start 4 == 1) = true := by
      have c := same.comdat
      rw [header m kind] at c
      simpa [grouped,yes] using c.symm
    obtain ⟨sym,n,sy,na,small⟩ := keeps.named s (by rw [heads]; exact List.mem_filter.mpr ⟨List.mem_of_getElem? there,by simp [this]⟩)
    exact ⟨s,sym,n,there,same,sy,na,small,by simp [signatureOf,sy,na]⟩
  refine ⟨fun k g at_ yes => ?_,fun k m => ?_,?_⟩
  · obtain ⟨s,sym,n,there,same,sy,na,_,is⟩ := sign at_ yes
    have := same.signature keeps.ordered sym n sy (LinkObjects.groupName_signs na)
    rw [there,Option.elim_some,is]; exact this
  · obtain ⟨mk,yes⟩ := List.mem_filter.mp m
    have at_ : v.comdat_groups.val[k]? = some (v.comdat_groups.val[k]'(List.mem_range.mp mk)) := List.getElem?_eq_getElem _
    rw [at_] at yes
    obtain ⟨s,sym,n,there,_,_,_,small,is⟩ := sign at_ yes
    rw [there,Option.elim_some,is]; exact small
  · rw [keeps.groups,heads]
    refine (by_index len fun k g s at_ there => ?_).symm
    obtain ⟨s',there',same,m,kind⟩ := pair at_
    obtain rfl := Option.some.inj (there'.symm.trans there)
    refine ⟨?_,fun _ => ?_⟩
    · have c := same.comdat
      rw [header m kind] at c
      simpa [grouped] using c
    · have ms := same.members
      rw [there,Option.elim_some,sectionsOf,at_,Option.map_some,Option.getD_some]
      have : g.members.val.map nat = _ := ms
      rw [this,List.map_map]; rfl

#print axioms same_groups
end bald_resolve_comdat
