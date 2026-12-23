import ComdatWalk
import LinkResolveCorrect

/-! The masks that Bald makes from its 16 shards mark exactly the sections
that the reference linker discards. The reference walks one list of all
groups. Bald walks the groups of each shard on their own. -/
open Aeneas Aeneas.Std Result
namespace bald_resolve_comdat
open bald_input_types (ObjectFile ComdatGroup)
open LinkResolve (Group losers Masked losers_exact)
variable {σ : Type} [Foreign σ]

/-- One COMDAT group of the link: its shard, its key and the row that Bald keeps if it loses. -/
abbrev Entry := Nat × Key × LostGroup

private def number (k : Nat) : Std.U32 := ⟨BitVec.ofNat 32 k⟩

private theorem number_nat (x : Std.U32) : number (nat x) = x := by
  apply UScalar.eq_of_val_eq
  change (BitVec.ofNat 32 x.val).toNat = x.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt x.bv.isLt

/-- The shard of a group, as the parser chose it. -/
def shardOf (f : ObjectFile (σ := σ)) (k : Nat) : Option Nat := (f.comdat_groups.val[k]?).map (·.shard.val)

/-- The COMDAT groups of a file in their own order. -/
def groupsOf (f : ObjectFile (σ := σ)) (fi : Std.Usize) : List Entry :=
  (List.range f.comdat_groups.val.length).flatMap fun k =>
    (claim f fi (number k)).map fun c => ((shardOf f k).getD 0,c)

/-- The COMDAT groups of the link in the order in which the files were loaded. -/
def entries (files : Slice (ObjectFile (σ := σ))) (walk : List Std.Usize) : List Entry :=
  walk.flatMap fun fi => match files.val[fi.val]? with
    | some f => groupsOf f fi
    | none => []

/-- The parser lists the groups of each shard in the order of the file. -/
def Sharded (f : ObjectFile (σ := σ)) (sh : Nat) : Prop :=
  ((f.comdat_order.val.take (bound f (sh+1))).drop (bound f sh)).map nat =
    (List.range f.comdat_groups.val.length).filter fun k => shardOf f k == some sh

private theorem claims_exact (f : ObjectFile (σ := σ)) (fi : Std.Usize) (sh : Nat) (sharded : Sharded f sh) :
    claims f fi sh = ((groupsOf f fi).filter (·.1 == sh)).map (·.2) := by
  have step (xs : List Std.U32) : xs.flatMap (claim f fi) = (xs.map nat).flatMap fun k => claim f fi (number k) := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp only [List.flatMap_cons,List.map_cons,ih,number_nat]
  rw [claims,step,sharded,groupsOf]
  have inside : ∀ k ∈ List.range f.comdat_groups.val.length, k < f.comdat_groups.val.length := fun k m => List.mem_range.mp m
  revert inside
  generalize List.range f.comdat_groups.val.length = ks
  intro inside
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ih := ih fun k m => inside k (List.mem_cons_of_mem _ m)
    have at_ : shardOf f k = some (f.comdat_groups.val[k]'(inside k List.mem_cons_self)).shard.val := by
      rw [shardOf,List.getElem?_eq_getElem (inside k List.mem_cons_self)]; rfl
    rw [List.flatMap_cons,List.filter_append,List.map_append,← ih,List.filter_cons]
    by_cases h : shardOf f k = some sh
    · have all : ((claim f fi (number k)).map fun c => ((shardOf f k).getD 0,c)).filter (·.1 == sh) =
          (claim f fi (number k)).map fun c => ((shardOf f k).getD 0,c) :=
        List.filter_eq_self.mpr fun e m => by obtain ⟨c,_,rfl⟩ := List.mem_map.mp m; simp [h]
      rw [all]
      simp [h,List.map_map,Function.comp_def]
    · have none_ : ((claim f fi (number k)).map fun c => ((shardOf f k).getD 0,c)).filter (·.1 == sh) = [] :=
        List.filter_eq_nil_iff.mpr fun e m => by
          obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
          rw [at_] at h ⊢
          simpa using h
      rw [none_]
      simp [h]

private theorem offered_exact (files : Slice (ObjectFile (σ := σ))) (walk : List Std.Usize) (sh : Nat)
    (sharded : ∀ f ∈ files.val, Sharded f sh) :
    offered files sh walk = ((entries files walk).filter (·.1 == sh)).map (·.2) := by
  induction walk with
  | nil => rfl
  | cons fi walk ih =>
    simp only [offered,entries,List.flatMap_cons,List.filter_append,List.map_append] at ih ⊢
    rw [ih]
    congr 1
    cases at_ : files.val[fi.val]? with
    | none => rfl
    | some f => exact claims_exact f fi sh (sharded f (List.mem_of_getElem? at_))

/-- What the reference reads for the groups of a link. Two groups have one
signature exactly if Bald compares equal shards, hashes and lengths. -/
structure Reference (files : Slice (ObjectFile (σ := σ))) (walk : List Std.Usize) (row : Entry → Group)
    (sect : Nat → Nat → Nat) : Prop where
  same : ∀ a ∈ entries files walk, ∀ b ∈ entries files walk,
    (row a).signature = (row b).signature ↔ a.1 = b.1 ∧ a.2.1 = b.2.1
  sections : ∀ e ∈ entries files walk, ∀ f, files.val[nat e.2.2.file]? = some f →
    (row e).sections = (members f.comdat_groups e.2.2).map (sect (nat e.2.2.file))
  distinct : ∀ a b c d, sect a b = sect c d → a = c ∧ b = d

private theorem placed {files : Slice (ObjectFile (σ := σ))} {walk : List Std.Usize}
    (few : files.val.length ≤ Std.U32.max) {e : Entry} (m : e ∈ entries files walk) :
    ∃ f, files.val[nat e.2.2.file]? = some f := by
  obtain ⟨fi,_,m⟩ := List.mem_flatMap.mp m
  cases at_ : files.val[fi.val]? with
  | none => simp [at_] at m
  | some f =>
    simp only [at_] at m
    obtain ⟨k,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨c,held,rfl⟩ := List.mem_map.mp m
    refine ⟨f,?_⟩
    have file : nat c.2.file = fi.val := by
      have here := (List.getElem?_eq_some_iff.mp at_).1
      have value : c.2.file = (UScalar.cast .U32 fi : Std.U32) := by
        unfold claim at held
        split at held
        · split at held
          · rw [List.mem_singleton.mp held]
          · simp at held
        · simp at held
      rw [value,nat,UScalar.cast_val_eq]
      refine Nat.mod_eq_of_lt ?_
      have : Std.U32.max = 4294967295 := by rw [U32.max_eq]
      change fi.val < 2^32
      omega
    rw [file,at_]

private theorem lost_iff {files : Slice (ObjectFile (σ := σ))} {walk : List Std.Usize} {row : Entry → Group}
    {sect : Nat → Nat → Nat} (ref : Reference files walk row sect) (few : files.val.length ≤ Std.U32.max)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (shards : ∀ e ∈ entries files walk, e.1 < 16) (s : Nat) :
    s ∈ losers [] ((entries files walk).map row) ↔
      ∃ sh < 16, ∃ l ∈ repeated [] (offered files sh walk), ∃ f, files.val[nat l.file]? = some f ∧
        s ∈ (members f.comdat_groups l).map (sect (nat l.file)) := by
  rw [losers_exact]
  constructor
  · rintro ⟨before,g,after,eq,inside,prior⟩
    obtain ⟨b,rest,split_,rfl,tail⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨e,a,rfl,rfl,rfl⟩ := List.map_eq_cons_iff.mp tail
    have here : e ∈ entries files walk := by simp [split_]
    obtain ⟨f,at_⟩ := placed few here
    refine ⟨e.1,shards e here,e.2.2,?_,f,at_,by rwa [← ref.sections e here f at_]⟩
    rw [offered_exact files walk e.1 (sharded e.1 (shards e here)),repeated_iff]
    refine ⟨(b.filter (·.1 == e.1)).map (·.2),e.2.1,(a.filter (·.1 == e.1)).map (·.2),by simp [split_],.inr ?_⟩
    obtain ⟨_,m,same⟩ := prior.resolve_left (by simp)
    obtain ⟨p,before_,rfl⟩ := List.mem_map.mp m
    obtain ⟨shard,key⟩ := (ref.same p (by simp [split_,before_]) e here).mp same
    exact ⟨p.2.2,List.mem_map.mpr ⟨p,List.mem_filter.mpr ⟨before_,by simp [shard]⟩,by rw [← key]⟩⟩
  · rintro ⟨sh,small,l,lost,f,at_,inside⟩
    rw [offered_exact files walk sh (sharded sh small),repeated_iff] at lost
    obtain ⟨before,k,after,eq,prior⟩ := lost
    obtain ⟨b,rest,parts,rfl,tail⟩ := List.map_eq_append_iff.mp eq
    obtain ⟨e,a,rfl,kl,rfl⟩ := List.map_eq_cons_iff.mp tail
    obtain ⟨front,back,split_,fb,tail⟩ := List.filter_eq_append_iff.mp parts
    obtain ⟨skip,last,rfl,_,own_,_⟩ := List.filter_eq_cons_iff.mp tail
    have here : e ∈ entries files walk := by simp [split_]
    have le : e.2.2 = l := by rw [kl]
    refine ⟨(front ++ skip).map row,row e,last.map row,by simp [split_],?_,.inr ?_⟩
    · rw [ref.sections e here f (by rw [le]; exact at_),le]; exact inside
    · obtain ⟨y,m⟩ := prior.resolve_left (by simp)
      obtain ⟨p,m,py⟩ := List.mem_map.mp m
      rw [← fb] at m
      obtain ⟨m,shard⟩ := List.mem_filter.mp m
      refine ⟨row p,by simp only [List.map_append,List.mem_append]; exact .inl (List.mem_map_of_mem m),?_⟩
      refine (ref.same p (by simp [split_,m]) e here).mpr ⟨?_,by rw [py,kl]⟩
      rw [beq_iff_eq.mp shard,beq_iff_eq.mp own_]

/-- A file's mask marks a section exactly if the reference discards it. The
losers of each shard can come in any order. -/
theorem discarded_exact {files : Slice (ObjectFile (σ := σ))} {walk : List Std.Usize} {row : Entry → Group}
    {sect : Nat → Nat → Nat} (ref : Reference files walk row sect) (few : files.val.length ≤ Std.U32.max)
    (sharded : ∀ sh < 16, ∀ f ∈ files.val, Sharded f sh) (shards : ∀ e ∈ entries files walk, e.1 < 16)
    (lost : List (alloc.vec.Vec LostGroup)) (count : lost.length = 16)
    (each : ∀ (sh : Nat) (v : alloc.vec.Vec LostGroup), lost[sh]? = some v → v.val.Perm (repeated [] (offered files sh walk)))
    (file : Std.U32) (f : ObjectFile) (at_ : files.val[nat file]? = some f) (n : Nat)
    (mask : Option (alloc.vec.Vec Bool)) (marks : Marks f.comdat_groups n (own lost file) mask) (j : Nat) (inside : j < n) :
    (mask.any fun m => m.val.getD j false) = decide (sect (nat file) j ∈ losers [] ((entries files walk).map row)) := by
  have both : sect (nat file) j ∈ losers [] ((entries files walk).map row) ↔
      ∃ l ∈ own lost file, j ∈ members f.comdat_groups l := by
    rw [lost_iff ref few sharded shards]
    constructor
    · rintro ⟨sh,small,l,m,g,here,s⟩
      obtain ⟨j',mj,eq⟩ := List.mem_map.mp s
      obtain ⟨sameFile,rfl⟩ := ref.distinct _ _ _ _ eq
      have : l.file = file := UScalar.eq_of_val_eq sameFile
      rw [sameFile,at_] at here
      cases here
      have some_ : lost[sh]? = some lost[sh] := List.getElem?_eq_getElem (by omega)
      refine ⟨l,List.mem_flatMap.mpr ⟨_,List.mem_of_getElem? some_,List.mem_filter.mpr ⟨?_,by simpa using this⟩⟩,mj⟩
      exact (each sh _ some_).mem_iff.mpr m
    · rintro ⟨l,m,mj⟩
      obtain ⟨v,mv,m⟩ := List.mem_flatMap.mp m
      obtain ⟨m,this⟩ := List.mem_filter.mp m
      have this : l.file = file := by simpa using this
      obtain ⟨sh,small,eq⟩ := List.getElem_of_mem mv
      have some_ : lost[sh]? = some v := by rw [List.getElem?_eq_getElem small,eq]
      exact ⟨sh,by omega,l,(each sh v some_).mem_iff.mp m,f,by rw [this]; exact at_,
        List.mem_map.mpr ⟨j,mj,by rw [this]⟩⟩
  cases mask with
  | none =>
    have none_ : own lost file = [] := marks
    simp [both,none_]
  | some m =>
    obtain ⟨_,_,bits⟩ := marks
    simp only [Option.any_some,bits j inside,both]

#print axioms discarded_exact
end bald_resolve_comdat
