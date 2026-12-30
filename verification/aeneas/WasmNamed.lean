import WasmArchiveResolve
import ParseRun

/-! Bald gives each name one number (`bald_wasm_names::names::Names`), and keeps it. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_resolve bald_wasm_archive_resolve.bald_wasm_names ParseRun
namespace WasmNamed
variable {σ : Type} [Foreign σ] [Calls σ]

abbrev Table := List (Std.U64 × names.Entry)
abbrev Name := alloc.borrow.Cow Str String

/-- The name that the table stores, borrowed or owned. -/
def Reads (c : Name) (z : Str) : Prop := alloc.borrow.Cow.deref Str.Insts.AllocBorrowToOwnedString c = ok z

/-- Number `i` stands for the name `z`. -/
def Spells (n : names.Names) (i : Nat) (z : Str) : Prop := ∃ c, n.values.val[i]? = some c ∧ Reads c z

theorem Reads.one {c y z} (h : Reads c y) (k : Reads c z) : y = z := same (h.symm.trans k)

theorem Spells.one {n i y z} (h : Spells n i y) (k : Spells n i z) : y = z := by
  obtain ⟨c,a,b⟩ := h
  obtain ⟨d,a',b'⟩ := k
  rw [a] at a'; cases a'
  exact b.one b'

/-- The hash of a name. Nothing is known about it except that it is always the same. -/
def Hash (z : Str) (h : Std.U64) : Prop := ∃ s, core.str.Str.as_bytes z = ok s ∧ bald_name_table.hash_bytes s = ok h

theorem Hash.one {z h k} (a : Hash z h) (b : Hash z k) : h = k := by
  obtain ⟨s,a1,a2⟩ := a
  obtain ⟨t,b1,b2⟩ := b
  cases same (a1.symm.trans b1)
  exact same (a2.symm.trans b2)

/-- The table for names with some hash. -/
def At (t : names.Tables) (h : Std.U64) (l : Table) : Prop := ∃ back, names.Tables.for_hash t h = ok (l,back)

/-- Every number is in the table of its name's hash, every entry there is right, and no two numbers have one name. -/
structure Made (n : names.Names) : Prop where
  listed : ∀ i z, Spells n i z → ∃ h l e, Hash z h ∧ At n.table h l ∧ (h,e) ∈ l ∧ e.id.val = i
  right : ∀ h l, At n.table h l → ∀ k e, (k,e) ∈ l → ∃ z, Spells n e.id.val z ∧ Hash z k
  distinct : ∀ i j z, Spells n i z → Spells n j z → i = j
  /-- Rust's strings are UTF-8, so all can be read. -/
  read : ∀ i, i < n.values.val.length → ∃ z, Spells n i z

theorem index_slice {α : Type} {v : Slice α} {i : Std.Usize} {x : α} : Slice.index_usize v i = ok x ↔ v.val[i.val]? = some x := by
  simp only [Slice.index_usize]
  constructor
  · intro h
    split at h
    · simp at h
    · rename_i seen; cases same h; exact seen
  · intro h
    split
    · rename_i none_; have : v.val[i.val]? = none := none_; rw [h] at this; cases this
    · rename_i seen; have : v.val[i.val]? = some _ := seen; exact congrArg ok (Option.some.inj (this.symm.trans h))

theorem at_single {l m : Table} {h} : At (.Single l) h m ↔ m = l :=
  ⟨fun ⟨_,run⟩ => (congrArg Prod.fst (same run)).symm,fun e => ⟨names.Tables.Single,by rw [e]; rfl⟩⟩

theorem at_sharded {ts : Slice Table} {h} {m : Table} : At (.Sharded ts) h m ↔ ∃ j, names.shard h (Slice.len ts) = ok j ∧ ts.val[j.val]? = some m := by
  unfold At names.Tables.for_hash
  constructor
  · rintro ⟨back,run⟩
    obtain ⟨j,slot,run⟩ := bind_ok.mp run
    obtain ⟨⟨t,b⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨x,read_,e⟩ := bind_ok.mp got
    cases same e
    cases congrArg Prod.fst (same run)
    exact ⟨j,slot,index_slice.mp read_⟩
  · rintro ⟨j,slot,at_⟩
    exact ⟨_,bind_ok.mpr ⟨j,slot,bind_ok.mpr ⟨_,bind_ok.mpr ⟨m,index_slice.mpr at_,rfl⟩,rfl⟩⟩⟩

/-- The table that one hash leads to can be replaced. Other hashes lead to the new table instead of the old one, or to theirs as before. -/
theorem for_hash_exact {t : names.Tables} {h : Std.U64} {l : Table} {back} (run : names.Tables.for_hash t h = ok (l,back)) (l' : Table) :
    At (back l') h l' ∧ (∀ k m, At (back l') k m → m = l' ∨ At t k m) ∧ ∀ k m, At t k m → At (back l') k m ∨ m = l ∧ At (back l') k l' := by
  cases t with
  | Single table =>
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    exact ⟨at_single.mpr rfl,fun k m x => .inl (at_single.mp x),fun k m x => .inr ⟨at_single.mp x,at_single.mpr rfl⟩⟩
  | Sharded ts =>
    unfold names.Tables.for_hash at run
    obtain ⟨j,slot,run⟩ := bind_ok.mp run
    obtain ⟨⟨t,b⟩,got,run⟩ := bind_ok.mp run
    obtain ⟨x,read_,e⟩ := bind_ok.mp got
    cases same e
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    have got := index_slice.mp read_
    have lt := (List.getElem?_eq_some_iff.mp got).1
    have size : Slice.len (Slice.set ts j l') = Slice.len ts := UScalar.eq_of_val_eq (by simp)
    have here : ∀ i : Nat, (Slice.set ts j l').val[i]? = if j.val = i then some l' else ts.val[i]? := by
      intro i
      rw [Slice.set_val_eq,List.getElem?_set]
      split
      · simp_all
      · rfl
    simp only [at_sharded,size,here]
    refine ⟨⟨j,slot,by simp⟩,?_,?_⟩
    · rintro k m ⟨i,a,b⟩
      split at b
      · exact .inl (Option.some.inj b).symm
      · exact .inr ⟨i,a,b⟩
    · rintro k m ⟨i,a,b⟩
      by_cases e : j.val = i.val
      · exact .inr ⟨by rw [← e,got] at b; exact (Option.some.inj b).symm,i,a,by rw [ite_eq_left e]⟩
      · exact .inl ⟨i,a,by rw [ite_eq_right e]; exact b⟩

theorem index_vec {α : Type} {v : alloc.vec.Vec α} {i : Std.Usize} {x : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok x) : v.val[i.val]? = some x := by
  simp only [alloc.vec.Vec.index,core.slice.index.Usize.index] at h
  exact index_slice.mp h

theorem find_exact {values : alloc.vec.Vec Name} {z : Str} {T : Type} {inst : core.ops.function.FnOnce T Unit Name} {h : Std.U64} {l : Table} {o}
    (run : hashbrown_1.table.HashTable.find.find (names.Names.intern_with.closure.Insts.CoreOpsFunctionFnMutTupleShared5EntryBool inst) h l (values,z) = ok o) :
    match o with
    | some e => ∃ c, values.val[e.id.val]? = some c ∧ Reads c z
    | none => ∀ e, (h,e) ∈ l → ¬∃ c, values.val[e.id.val]? = some c ∧ Reads c z := by
  induction l with
  | nil => cases same run; simp
  | cons x rest ih =>
    obtain ⟨k,x⟩ := x
    let closure := names.Names.intern_with.closure.Insts.CoreOpsFunctionFnMutTupleShared5EntryBool inst
    change (if k = h then do
        let (hit,state) ← closure.call_mut (values,z) x
        if hit then ok (some x) else hashbrown_1.table.HashTable.find.find closure h rest state
      else hashbrown_1.table.HashTable.find.find closure h rest (values,z)) = ok o at run
    rcases tested run with ⟨rfl,run⟩ | ⟨other,run⟩
    · obtain ⟨⟨hit,again⟩,call,run⟩ := bind_ok.mp run
      obtain ⟨c,got,call⟩ := bind_ok.mp call
      obtain ⟨y,read,call⟩ := bind_ok.mp call
      obtain ⟨b,eq,call⟩ := bind_ok.mp call
      cases same call
      have eq := same eq
      have got := index_vec got
      rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
      · cases same run
        rw [yes] at eq
        have eq : y = z := of_decide_eq_true eq
        exact ⟨c,got,eq ▸ read⟩
      · have ih := ih run
        cases o with
        | some e => exact ih
        | none =>
          intro e m
          rcases List.mem_cons.mp m with m | m
          · cases m
            rintro ⟨d,at_,reads⟩
            rw [got] at at_; cases at_
            cases Reads.one read reads
            apply no; rw [← eq]; simp
          · exact ih e m
    · have ih := ih run
      cases o with
      | some e => exact ih
      | none =>
        intro e m
        rcases List.mem_cons.mp m with m | m
        · cases m; exact absurd rfl other
        · exact ih e m

theorem push_exact {α : Type} {v v' : alloc.vec.Vec α} {x : α} (h : alloc.vec.Vec.push v x = ok v') : v'.val = v.val ++ [x] := by
  simp only [alloc.vec.Vec.push] at h
  split at h
  · cases same h; simp
  · exact absurd h (by simp)

open Classical in
/-- What giving a name its number does: the name has the number, and other numbers stay. -/
structure Interned (n : names.Names) (z : Str) (i : Std.Usize) (n' : names.Names) : Prop where
  made : Made n'
  number : Spells n' i.val z
  kept : ∀ j y, Spells n j y → Spells n' j y
  /-- Only a new name adds a number, the next one. -/
  size : n'.values.val.length = if ∃ j, Spells n j z then n.values.val.length else n.values.val.length + 1

theorem with_exact {T : Type} {inst : core.ops.function.FnOnce T Unit Name} {n n' : names.Names} {z : Str} {i : Std.Usize} {store : T} (made : Made n)
    (stores : ∀ c, inst.call_once store () = ok c → Reads c z) (run : names.Names.intern_with inst n z store = ok (i,n')) : Interned n z i n' := by
  unfold names.Names.intern_with at run
  obtain ⟨s,bytes,run⟩ := bind_ok.mp run
  obtain ⟨h,hash,run⟩ := bind_ok.mp run
  have hash_ : Hash z h := ⟨s,bytes,hash⟩
  obtain ⟨⟨l,back⟩,table,run⟩ := bind_ok.mp run
  obtain ⟨o,found,run⟩ := bind_ok.mp run
  have found := find_exact found
  have here : At n.table h l := ⟨back,table⟩
  cases o with
  | some e =>
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    obtain ⟨_,back_,forth⟩ := for_hash_exact table l
    have back_ : ∀ k m, At (back l) k m → At n.table k m := by
      intro k m x
      cases n with | mk t v =>
      simp only at table here x back_ ⊢
      cases t with
      | Single a =>
        have := same table
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this; exact x
      | Sharded ts =>
        obtain ⟨j,slot,table⟩ := bind_ok.mp table
        obtain ⟨⟨t,b⟩,got,table⟩ := bind_ok.mp table
        obtain ⟨y,read_,e⟩ := bind_ok.mp got
        cases same e
        have := same table
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl,rfl⟩ := this
        have got := index_slice.mp read_
        have : Slice.set ts j t = ts := by
          apply Slice.ext
          rw [Slice.set_val_eq]
          obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp got
          exact List.set_getElem_self lt
        simp only [this] at x; exact x
    refine ⟨⟨fun i z sp => ?_,fun k m x => made.right k m (back_ k m x),made.distinct,made.read⟩,found,fun _ _ h => h,by rw [ite_eq_left ⟨_,found⟩]⟩
    obtain ⟨k,m,e,a,b,c,d⟩ := made.listed i z sp
    rcases forth k m b with b | ⟨rfl,b⟩ <;> exact ⟨k,m,e,a,b,c,d⟩
  | none =>
    obtain ⟨c,store_,run⟩ := bind_ok.mp run
    obtain ⟨v,push,run⟩ := bind_ok.mp run
    obtain ⟨⟨oe,put⟩,insert,run⟩ := bind_ok.mp run
    have := same insert
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    have := same run
    simp only [Prod.mk.injEq] at this
    obtain ⟨rfl,rfl⟩ := this
    have reads := stores c store_
    have push := push_exact push
    have next : (alloc.vec.Vec.len n.values).val = n.values.val.length := by simp
    obtain ⟨new,back_,forth⟩ := for_hash_exact table ((h,⟨alloc.vec.Vec.len n.values,h⟩)::l)
    have spells : ∀ (t : names.Tables) j y, Spells ⟨t,v⟩ j y ↔ Spells n j y ∨ j = n.values.val.length ∧ y = z := by
      intro t j y
      unfold Spells
      simp only [push]
      rcases Nat.lt_trichotomy j n.values.val.length with lt | e | gt
      · rw [List.getElem?_append_left lt]
        exact ⟨.inl,fun h => h.elim id fun h => absurd h.1 (Nat.ne_of_lt lt)⟩
      · subst e
        rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_eq_none (Nat.le_refl _)]
        constructor
        · rintro ⟨d,e,r⟩; cases e; exact .inr ⟨rfl,r.one reads⟩
        · rintro (⟨d,e,_⟩ | ⟨_,rfl⟩)
          · cases e
          · exact ⟨c,rfl,reads⟩
      · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (Nat.le_of_lt gt)]
        constructor
        · rintro ⟨d,e,_⟩; cases e
        · rintro (⟨d,e,_⟩ | ⟨e,_⟩)
          · cases e
          · omega
    -- The name is new.
    have new_ : ∀ j, ¬Spells n j z := by
      intro j sp
      obtain ⟨k,m,e,a,b,c',d⟩ := made.listed j z sp
      cases a.one hash_
      obtain ⟨bk,b⟩ := b
      cases congrArg Prod.fst (same (b.symm.trans table))
      exact found e c' (by rw [d]; exact sp)
    have last : ∀ j y, Spells n j y → j < n.values.val.length := fun j y ⟨_,e,_⟩ => (List.getElem?_eq_some_iff.mp e).1
    refine ⟨⟨fun j y sp => ?_,fun k m x f e mem => ?_,fun a b y ha hb => ?_,fun j lt => ?_⟩,(spells _ _ _).mpr (.inr ⟨next,rfl⟩),
      fun j y sp => (spells _ _ _).mpr (.inl sp),by rw [ite_eq_right fun ⟨j,sp⟩ => new_ j sp,push]; simp⟩
    · rcases (spells _ _ _).mp sp with sp | ⟨rfl,rfl⟩
      · obtain ⟨k,m,e,a,b,c',d⟩ := made.listed j y sp
        rcases forth k m b with b | ⟨rfl,b⟩
        · exact ⟨k,m,e,a,b,c',d⟩
        · exact ⟨k,_,e,a,b,List.mem_cons_of_mem _ c',d⟩
      · exact ⟨h,_,_,hash_,new,List.mem_cons_self ..,next⟩
    · have old : ∀ m, At n.table k m ∨ m = l → (f,e) ∈ m → ∃ z', Spells ⟨back ((h,⟨alloc.vec.Vec.len n.values,h⟩)::l),v⟩ e.id.val z' ∧ Hash z' f := by
        rintro m x mem
        obtain ⟨y,sp,hy⟩ : ∃ y, Spells n e.id.val y ∧ Hash y f := by
          rcases x with x | rfl
          · exact made.right k m x f e mem
          · exact made.right h _ here f e mem
        exact ⟨y,(spells _ _ _).mpr (.inl sp),hy⟩
      rcases back_ k m x with rfl | x
      · rcases List.mem_cons.mp mem with e_ | mem
        · cases e_
          exact ⟨z,(spells _ _ _).mpr (.inr ⟨next,rfl⟩),hash_⟩
        · exact old l (.inr rfl) mem
      · exact old m (.inl x) mem
    · rcases (spells _ _ _).mp ha with ha | ⟨rfl,rfl⟩ <;> rcases (spells _ _ _).mp hb with hb | ⟨rfl,e⟩
      · exact made.distinct a b y ha hb
      · exact absurd (e ▸ ha) (new_ a)
      · exact absurd hb (new_ b)
      · rfl
    · simp only [push,List.length_append,List.length_singleton] at lt
      by_cases l' : j < n.values.val.length
      · obtain ⟨y,sp⟩ := made.read j l'
        exact ⟨y,(spells _ _ _).mpr (.inl sp)⟩
      · exact ⟨z,(spells _ _ _).mpr (.inr ⟨by omega,rfl⟩)⟩

/-- **A name of an input gets a number of its own,** or the one that it has. -/
theorem input_exact {n n' : names.Names} {z : Str} {i : Std.Usize} (made : Made n) (run : names.Names.intern_input n z = ok (i,n')) : Interned n z i n' :=
  with_exact made (fun c h => by cases same h; rfl) run

/-- So does a name that has to be copied. -/
theorem intern_exact {n n' : names.Names} {z : Str} {i : Std.Usize} (made : Made n) (run : names.Names.intern n z = ok (i,n')) : Interned n z i n' := by
  refine with_exact made (fun c h => ?_) run
  obtain ⟨s,owned,h⟩ := bind_ok.mp h
  cases same h
  by_cases valid : z.utf8.IsValidUTF8
  · obtain ⟨t,a,b⟩ := Str.owned_borrow z valid
    rw [owned] at a; cases same a
    exact b
  · simp only [Str.Insts.AllocBorrowToOwnedString.to_owned,alloc.string.String.Insts.CoreConvertFromShared0Str.from,String.fromUTF8?] at owned
    unfold Str.utf8 at valid
    rw [dite_eq_right valid] at owned
    simp at owned

/-- `get` gives the name back. -/
theorem get_exact {n : names.Names} {i : Std.Usize} {z : Str} (run : names.Names.get n i = ok z) : Spells n i.val z := by
  obtain ⟨c,got,read⟩ := bind_ok.mp run
  exact ⟨c,index_vec got,read⟩

/-- At first no name has a number. -/
theorem fresh : Made ⟨.Single [],.new _⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro i z ⟨c,h,_⟩; simp at h
  · intro h l a k e m; cases at_single.mp a; cases m
  · rintro i j z ⟨c,h,_⟩; simp at h
  · intro i lt; simp at lt

#print axioms input_exact
#print axioms intern_exact
#print axioms get_exact
#print axioms fresh
end WasmNamed
