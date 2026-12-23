import DelayCode

/-! What the loops over delay imports store: rows, names, lookup tables,
slots and code. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeLink.Tables (leBytes)
open PeParts DelayStore DelayCode
namespace DelayWrites
set_option linter.unusedSimpArgs false

theorem iter_vec {A : Type} (v : alloc.vec.Vec A) : alloc.vec.IntoIteratorSharedVec.into_iter v = ok ⟨v.deref,0⟩ := rfl

theorem iter_slice {A : Type} (v : Slice A) :
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter v = ok ⟨v,0⟩ := rfl

/-- Parts that do not depend on the number of the item. -/
theorem over {A B : Type} (l : List A) (f : A → List B) (k : Nat) : (l.zipIdx k).flatMap (fun p => f p.1) = l.flatMap f := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => simp only [List.zipIdx_cons,List.flatMap_cons,ih]

theorem over_all {A : Type} {l : List A} {p : A → Prop} (h : ∀ x ∈ l.zipIdx, p x.1) : ∀ a ∈ l, p a := by
  intro a ha
  obtain ⟨n,is⟩ := List.mem_iff_getElem?.mp ha
  exact h (a,n) (List.mem_zipIdx_iff_getElem?.mpr is)

/-! One library's tables. -/

/-- The slots or their copy, from `first` on: the addresses of the thunks. -/
def stubParts (machine : Machine) (places : write.Places) (first : Nat) (p : Import × Nat) : List Part :=
  [at_ (first+p.2*width machine) (leBytes (width machine) (places.base.val+(places.text.val+p.1.thunk.val)))]

def StubFits (machine : Machine) (places : write.Places) (p : Import × Nat) : Prop :=
  places.base.val+(places.text.val+p.1.thunk.val) < 2^(8*width machine)

/-- An entry of the lookup table. -/
def value (machine : Machine) (data : Nat) (i : Import) : Nat :=
  if i.by_ordinal then 2^(8*width machine-1)+i.hint.val else data+i.hint_name_off.val

def lookupParts (machine : Machine) (places : write.Places) (d : Dll) (p : Import × Nat) : List Part :=
  (if p.1.by_ordinal then [] else [at_ (p.1.hint_name_off.val+2) (raw p.1.name.bytes.val)]) ++
    [at_ (d.int.val+p.2*width machine) (leBytes (width machine) (value machine places.data.val p.1))]

def LookupFits (machine : Machine) (places : write.Places) (p : Import × Nat) : Prop :=
  value machine places.data.val p.1 < 2^(8*width machine)

private theorem advance {machine : Machine} {first k : Nat} {a w b : Std.U64} (isa : a.val = first+k*width machine)
    (isw : w.val = width machine) (isb : b.val = a.val+w.val) : b.val = first+(k+1)*width machine := by
  rw [isb,isa,isw,Nat.add_mul]; omega

theorem stubs_runs (buf : Slice Std.U8) (first : Std.U64) (d : Dll) (places : write.Places) (machine : Machine) :
    Runs (write.stubs buf first d places machine) buf (d.imports.val.zipIdx.flatMap (stubParts machine places first.val))
      (∀ p ∈ d.imports.val.zipIdx, StubFits machine places p) := by
  simp only [write.stubs,iter_vec,bind_ok]
  unfold write.stubs_loop
  refine loop_runs (fun xs k s b => Ahead s.1 xs ∧ s.2.1 = b ∧ s.2.2.val = first.val+k*width machine) ?_ ?_ _ 0 _ _
    ⟨by simp [Ahead,alloc.vec.Vec.deref],rfl,by simp⟩
  · rintro k ⟨it,b',a⟩ b ⟨ahead,rfl,isa⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.stubs_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro i xs k ⟨it,b',a⟩ b ⟨ahead,rfl,isa⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only at isa ⊢
    simp only [write.stubs_loop.body,go,bind_ok,uncurry_apply_pair]
    sums places.text i.thunk as t ist
    sums places.base t as v isv
    steps (word_runs b' a v machine) as b1 len1 are1 fit1 fact1
    obtain ⟨w,gow,isw⟩ := width_ok machine
    simp only [gow,bind_ok]
    sums a w as a' isa'
    rw [isv,ist] at are1 fit1 fact1
    rw [isa] at are1 fit1
    exact .inl ⟨_,b1,rfl,⟨ahead',rfl,advance isa isw isa'⟩,len1,are1,fit1,fact1⟩

private theorem flagged (hint : Std.U16) (flag : Std.U64) (n : Nat) (hn : flag.val = 2^n) (big : 16 ≤ n) :
    (flag ||| core.convert.num.FromU64U16.from hint).val = 2^n+hint.val := by
  have small : hint.val < 2^n := Nat.lt_of_lt_of_le hint.hmax (Nat.pow_le_pow_right (by decide) big)
  have wide : (core.convert.num.FromU64U16.from hint).val = hint.val := by simp
  rw [UScalar.val_or,hn,wide]
  have h := Nat.two_pow_add_eq_or_of_lt small 1
  rw [Nat.mul_one] at h
  exact h.symm

private theorem Went.through {T X : Type} {r : Result X} {x : X} {g : X → Result (ControlFlow T (Ran × Slice Std.U8))}
    {buf : Slice Std.U8} {ps : List Part} {p : Prop} {good : T → Slice Std.U8 → Prop} (go : r = ok x)
    (h : Went (g x) buf ps p good) : Went (r >>= g) buf ps p good := by rw [Straight.pass go]; exact h

private theorem flag (machine : Machine) : ∃ f : Std.U64, (match machine with
    | .I386 => 1#u64 <<< 31#i32
    | .Amd64 => 1#u64 <<< 63#i32
    | .Arm64 => 1#u64 <<< 63#i32) = ok f ∧ f.val = 2^(8*width machine-1) := by
  cases machine <;> exact ⟨_,Straight.shl _ _ (by decide),by decide⟩

theorem lookups_runs (buf : Slice Std.U8) (d : Dll) (places : write.Places) (machine : Machine) :
    Runs (write.lookups buf d places machine) buf (d.imports.val.zipIdx.flatMap (lookupParts machine places d))
      (∀ p ∈ d.imports.val.zipIdx, LookupFits machine places p) := by
  simp only [write.lookups,iter_vec,bind_ok]
  unfold write.lookups_loop
  refine loop_runs (fun xs k s b => Ahead s.1 xs ∧ s.2.1 = b ∧ s.2.2.val = d.int.val+k*width machine) ?_ ?_ _ 0 _ _
    ⟨by simp [Ahead,alloc.vec.Vec.deref],rfl,by simp⟩
  · rintro k ⟨it,b',a⟩ b ⟨ahead,rfl,isa⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.lookups_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro i xs k ⟨it,b',a⟩ b ⟨ahead,rfl,isa⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only at isa ⊢
    simp only [write.lookups_loop.body,go,bind_ok,uncurry_apply_pair]
    obtain ⟨w,gow,isw⟩ := width_ok machine
    by_cases ord : i.by_ordinal = true
    · obtain ⟨f,gof,isf⟩ := flag machine
      have big : 16 ≤ 8*width machine-1 := by cases machine <;> decide
      have isv := flagged i.hint f _ isf big
      simp only [ord,ite_true]
      refine Went.through gof ?_
      simp only [lift,bind_ok]
      steps (word_runs b' a (f ||| core.convert.num.FromU64U16.from i.hint) machine) as b1 len1 are1 fit1 fact1
      simp only [gow,bind_ok]
      sums a w as a' isa'
      rw [isv] at are1 fit1 fact1
      rw [isa] at are1 fit1
      refine .inl ⟨_,b1,rfl,⟨ahead',rfl,advance isa isw isa'⟩,len1,?_,?_,?_⟩
      · simpa [lookupParts,value,ord] using are1
      · simpa [lookupParts,value,ord] using fit1
      · simpa [LookupFits,value,ord] using fact1
    · simp only [ord,Bool.false_eq_true,ite_false]
      sums i.hint_name_off 2#u64 as n isn
      have isn : n.val = i.hint_name_off.val+2 := isn
      simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,lift,bind_ok]
      steps (put_runs b' n i.name.bytes.deref) as b1 len1 are1 fit1 fact1
      sums places.data i.hint_name_off as v isv
      steps (word_runs b1 a v machine) as b2 len2 are2 fit2 fact2
      simp only [gow,bind_ok]
      sums a w as a' isa'
      rw [isv] at are2 fit2 fact2
      rw [isa,len1] at fit2
      rw [isa,are1,← run_append] at are2
      rw [isn,PeBytes.viewed] at are2 fit1
      have ord : i.by_ordinal = false := by simpa using ord
      refine .inl ⟨_,b2,rfl,⟨ahead',rfl,advance isa isw isa'⟩,by omega,?_,?_,?_⟩
      · simpa [lookupParts,value,ord] using are2
      · simpa [lookupParts,value,ord] using fit1.append fit2
      · simpa [LookupFits,value,ord] using fact2

/-- The copy of the slots that `/DELAY:UNLOAD` adds. -/
def unloadParts (machine : Machine) (places : write.Places) (d : Dll) : List Part :=
  match d.unload with
  | none => []
  | some first => d.imports.val.zipIdx.flatMap (stubParts machine places first.val)

theorem unload_runs (buf : Slice Std.U8) (d : Dll) (places : write.Places) (machine : Machine) :
    Runs (write.unload buf d places machine) buf (unloadParts machine places d) True := by
  unfold write.unload unloadParts
  cases d.unload with
  | none => exact Runs.done _ trivial
  | some first => exact (stubs_runs buf first d places machine).with rfl fun _ => trivial

/-- A row of the directory. -/
def rowParts (places : write.Places) (d : Dll) : List Part :=
  [at_ d.descriptor.val (leBytes 4 1),at_ (d.descriptor.val+4) (leBytes 4 (places.data.val+d.name_off.val)),
    at_ (d.descriptor.val+8) (leBytes 4 (places.writable.val+d.module.val)),
    at_ (d.descriptor.val+12) (leBytes 4 (places.writable.val+d.iat.val)),
    at_ (d.descriptor.val+16) (leBytes 4 (places.data.val+d.int.val))] ++
  match d.unload with
  | none => []
  | some first => [at_ (d.descriptor.val+24) (leBytes 4 (places.data.val+first.val))]

structure RowFits (places : write.Places) (d : Dll) : Prop where
  library : places.data.val+d.name_off.val < 2^32
  handle : places.writable.val+d.module.val < 2^32
  slots : places.writable.val+d.iat.val < 2^32
  lookup : places.data.val+d.int.val < 2^32
  unload : ∀ first, d.unload = some first → places.data.val+first.val < 2^32

theorem row_runs (buf : Slice Std.U8) (d : Dll) (places : write.Places) :
    Runs (write.row buf d places) buf (rowParts places d) (RowFits places d) := by
  unfold write.row
  steps (put32_runs buf d.descriptor 1#u64) as b1 len1 are1 fit1 fact1
  sums d.descriptor 4#u64 as k1 is1
  sums places.data d.name_off as v1 isv1
  steps (put32_runs b1 k1 v1) as b2 len2 are2 fit2 fact2
  sums d.descriptor 8#u64 as k2 is2
  sums places.writable d.module as v2 isv2
  steps (put32_runs b2 k2 v2) as b3 len3 are3 fit3 fact3
  sums d.descriptor 12#u64 as k3 is3
  sums places.writable d.iat as v3 isv3
  steps (put32_runs b3 k3 v3) as b4 len4 are4 fit4 fact4
  sums d.descriptor 16#u64 as k4 is4
  sums places.data d.int as v4 isv4
  steps (put32_runs b4 k4 v4) as b5 len5 are5 fit5 fact5
  have is1 : k1.val = d.descriptor.val+4 := is1
  have is2 : k2.val = d.descriptor.val+8 := is2
  have is3 : k3.val = d.descriptor.val+12 := is3
  have is4 : k4.val = d.descriptor.val+16 := is4
  have five {m : Result (Ran × Slice Std.U8)} {ps : List Part} {p : Prop} (h : Runs m b5 ps p) :=
    ((((h.next len5 are5 fit5 fact5).next len4 are4 fit4 fact4).next len3 are3 fit3 fact3).next len2 are2 fit2 fact2).next len1 are1 fit1 fact1
  simp only [is1,is2,is3,is4,isv1,isv2,isv3,isv4] at five
  cases un : d.unload with
  | none =>
    refine (five (Runs.done b5 trivial)).with (by simp [rowParts,un]) ?_
    rintro ⟨_,a,b,c,e,_⟩
    exact ⟨a,b,c,e,by simp [un]⟩
  | some first =>
    simp only
    sums d.descriptor 24#u64 as k5 is5
    sums places.data first as v5 isv5
    have is5 : k5.val = d.descriptor.val+24 := is5
    refine (five (put32_runs b5 k5 v5)).with (by simp [rowParts,un,is5,isv5]) ?_
    rintro ⟨_,a,b,c,e,f⟩
    exact ⟨a,b,c,e,fun g hg => by rw [un] at hg; cases hg; rw [← isv5]; exact f⟩

/-- All that is written for one library in the read-only data. -/
def tableParts (machine : Machine) (places : write.Places) (d : Dll) : List Part :=
  rowParts places d ++ at_ d.name_off.val (raw d.name.bytes.val) ::
    (d.imports.val.zipIdx.flatMap (lookupParts machine places d) ++ unloadParts machine places d)

structure TableFits (machine : Machine) (places : write.Places) (d : Dll) : Prop where
  row : RowFits places d
  lookups : ∀ p ∈ d.imports.val.zipIdx, LookupFits machine places p

/-- The directory and the tables it names. -/
theorem tables_runs (buf : Slice Std.U8) (dlls : Slice Dll) (places : write.Places) (machine : Machine) :
    Runs (write.tables buf dlls places machine) buf (dlls.val.flatMap (tableParts machine places))
      (∀ d ∈ dlls.val, TableFits machine places d) := by
  simp only [write.tables,iter_slice,bind_ok]
  unfold write.tables_loop
  refine (loop_runs (T := core.slice.iter.Iter Dll × Slice Std.U8) (parts := fun p => tableParts machine places p.1) (facts := fun p => TableFits machine places p.1)
    (fun xs _ s b => Ahead s.1 xs ∧ s.2 = b) ?_ ?_ dlls.val 0 (⟨dlls,0⟩,buf) buf ⟨rfl,rfl⟩).with (over ..) over_all
  · rintro k ⟨it,b'⟩ b ⟨ahead,rfl⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.tables_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro d xs k ⟨it,b'⟩ b ⟨ahead,rfl⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only [write.tables_loop.body,go,bind_ok,uncurry_apply_pair]
    steps (row_runs b' d places) as b1 len1 are1 fit1 fact1
    simp only [bstr.bstring.BString.Insts.CoreOpsDerefDerefVecU8.deref,bstr.bstring.BString.as_vec,lift,bind_ok]
    steps (put_runs b1 d.name_off d.name.bytes.deref) as b2 len2 are2 fit2 fact2
    steps (lookups_runs b2 d places machine) as b3 len3 are3 fit3 fact3
    steps (unload_runs b3 d places machine) as b4 len4 are4 fit4 fact4
    rw [PeBytes.viewed] at are2 fit2
    rw [len1] at fit2
    rw [len2,len1] at fit3
    rw [len3,len2,len1] at fit4
    refine .inl ⟨_,b4,rfl,⟨ahead',rfl⟩,by omega,?_,fit1.append (fit2.append (fit3.append fit4)),fact1,fact3⟩
    rw [are4,are3,are2,are1]
    simp only [tableParts,← run_append,List.append_assoc]; rfl

/-- The slots. -/
theorem slots_runs (buf : Slice Std.U8) (dlls : Slice Dll) (places : write.Places) (machine : Machine) :
    Runs (write.slots buf dlls places machine) buf
      (dlls.val.flatMap fun d => d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val))
      (∀ d ∈ dlls.val, ∀ p ∈ d.imports.val.zipIdx, StubFits machine places p) := by
  simp only [write.slots,iter_slice,bind_ok]
  unfold write.slots_loop
  refine (loop_runs (T := core.slice.iter.Iter Dll × Slice Std.U8) (parts := fun p : Dll × Nat => p.1.imports.val.zipIdx.flatMap (stubParts machine places p.1.iat.val))
    (facts := fun p => ∀ q ∈ p.1.imports.val.zipIdx, StubFits machine places q)
    (fun xs _ s b => Ahead s.1 xs ∧ s.2 = b) ?_ ?_ dlls.val 0 (⟨dlls,0⟩,buf) buf ⟨rfl,rfl⟩).with
    (over dlls.val (fun d : Dll => d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val)) 0)
    (over_all (p := fun d : Dll => ∀ q ∈ d.imports.val.zipIdx, StubFits machine places q))
  · rintro k ⟨it,b'⟩ b ⟨ahead,rfl⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.slots_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro d xs k ⟨it,b'⟩ b ⟨ahead,rfl⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only [write.slots_loop.body,go,bind_ok,uncurry_apply_pair]
    steps (stubs_runs b' d.iat d places machine) as b1 len1 are1 fit1 fact1
    exact .inl ⟨_,b1,rfl,⟨ahead',rfl⟩,len1,are1,fit1,fact1⟩

/-! Code. -/

/-- The thunk of import `k`, which passes the address of its slot. -/
def thunkParts (machine : Machine) (places : write.Places) (d : Dll) (p : Import × Nat) : List Part :=
  [at_ p.1.thunk.val (thunkBytes machine places.base.val (places.text.val+p.1.thunk.val)
    (places.writable.val+d.iat.val+p.2*width machine) (places.text.val+d.resolver.val))]

def ThunksFit (machine : Machine) (places : write.Places) (d : Dll) (p : Import × Nat) : Prop :=
  ThunkFits machine places.base.val (places.text.val+p.1.thunk.val)
    (places.writable.val+d.iat.val+p.2*width machine) (places.text.val+d.resolver.val)

/-- Code is far below the end of a 64-bit address space. -/
def Low (places : write.Places) (d : Dll) : Prop :=
  places.text.val+d.resolver.val+119 < 2^62 ∧ ∀ i ∈ d.imports.val, places.text.val+i.thunk.val+12 < 2^62

theorem thunks_runs (buf : Slice Std.U8) (d : Dll) (places : write.Places) (machine : Machine) (low_ : Low places d) :
    Runs (write.thunks buf d places machine) buf (d.imports.val.zipIdx.flatMap (thunkParts machine places d))
      (∀ p ∈ d.imports.val.zipIdx, ThunksFit machine places d p) := by
  unfold write.thunks
  sums places.text d.resolver as r isr
  sums places.writable d.iat as first isf
  simp only [iter_vec,bind_ok]
  unfold write.thunks_loop
  refine loop_runs (fun xs k s b => Ahead s.1 xs ∧ s.2.1 = b ∧ s.2.2.val = first.val+k*width machine ∧
    ∀ i ∈ xs, places.text.val+i.thunk.val+12 < 2^62) ?_ ?_ _ 0 _ _
    ⟨by simp [Ahead,alloc.vec.Vec.deref],rfl,by simp,low_.2⟩
  · rintro k ⟨it,b',a⟩ b ⟨ahead,rfl,isa,_⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.thunks_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro i xs k ⟨it,b',a⟩ b ⟨ahead,rfl,isa,lows⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    simp only at isa ⊢
    simp only [write.thunks_loop.body,go,bind_ok,uncurry_apply_pair]
    steps (thunk_runs b' i.thunk places a r machine (lows i (by simp))) as b1 len1 are1 fit1 fact1
    obtain ⟨w,gow,isw⟩ := width_ok machine
    simp only [gow,bind_ok]
    sums a w as a' isa'
    rw [isa,isf,isr] at are1 fit1 fact1
    exact .inl ⟨_,b1,rfl,⟨ahead',rfl,advance isa isw isa',fun j hj => lows j (by simp [hj])⟩,len1,are1,fit1,fact1⟩

def codeParts (machine : Machine) (places : write.Places) (d : Dll) : List Part :=
  at_ d.resolver.val (resolverBytes machine places.base.val (places.text.val+d.resolver.val)
    (places.data.val+d.descriptor.val) places.helper.val) :: d.imports.val.zipIdx.flatMap (thunkParts machine places d)

structure CodeFits (machine : Machine) (places : write.Places) (d : Dll) : Prop where
  resolver : ResolverFits machine places.base.val (places.text.val+d.resolver.val) (places.data.val+d.descriptor.val) places.helper.val
  thunks : ∀ p ∈ d.imports.val.zipIdx, ThunksFit machine places d p

theorem code_runs (buf : Slice Std.U8) (dlls : Slice Dll) (places : write.Places) (machine : Machine)
    (low_ : ∀ d ∈ dlls.val, Low places d) :
    Runs (write.code buf dlls places machine) buf (dlls.val.flatMap (codeParts machine places))
      (∀ d ∈ dlls.val, CodeFits machine places d) := by
  simp only [write.code,iter_slice,bind_ok]
  unfold write.code_loop
  refine (loop_runs (T := core.slice.iter.Iter Dll × Slice Std.U8) (parts := fun p => codeParts machine places p.1) (facts := fun p => CodeFits machine places p.1)
    (fun xs _ s b => Ahead s.1 xs ∧ s.2 = b ∧ ∀ d ∈ xs, Low places d) ?_ ?_ dlls.val 0 (⟨dlls,0⟩,buf) buf ⟨rfl,rfl,low_⟩).with (over ..) over_all
  · rintro k ⟨it,b'⟩ b ⟨ahead,rfl,_⟩
    obtain ⟨it',go⟩ := next_none ahead
    simp only [write.code_loop.body,go,bind_ok,uncurry_apply_pair]
  · rintro d xs k ⟨it,b'⟩ b ⟨ahead,rfl,lows⟩
    obtain ⟨it',go,ahead'⟩ := next_some ahead
    have here := lows d (by simp)
    simp only [write.code_loop.body,go,bind_ok,uncurry_apply_pair]
    steps (resolver_runs b' d places machine here.1) as b1 len1 are1 fit1 fact1
    steps (thunks_runs b1 d places machine here) as b2 len2 are2 fit2 fact2
    rw [len1] at fit2
    refine .inl ⟨_,b2,rfl,⟨ahead',rfl,fun e he => lows e (by simp [he])⟩,by omega,?_,fit1.append fit2,fact1,fact2⟩
    rw [are2,are1,← run_append]; rfl

#print axioms stubs_runs
#print axioms row_runs
#print axioms thunks_runs

end DelayWrites
