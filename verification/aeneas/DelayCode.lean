import DelayArm64

/-! The code of delay imports: each load thunk takes the address of its slot
and jumps to the resolver, and each resolver passes on its descriptor and
calls the helper. Every address field is what the reference linker writes. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open PeBytes (raw)
open PeStore (store)
open PeLink.Tables (leBytes)
open PeParts DelayStore DelayArm64
namespace DelayCode
set_option linter.unusedSimpArgs false

/-- Bytes with a new field. -/
def set (l : List UInt8) (k : Nat) (x : List UInt8) : List UInt8 := store l k x

theorem set_length {l x : List UInt8} {k : Nat} (h : k+x.length ≤ l.length) : (set l k x).length = l.length :=
  PeStore.store_length h

theorem Runs.same {m : Result (Ran × Slice Std.U8)} {buf : Slice Std.U8} {x y : List Part} {p q : Prop}
    (h : Runs m buf x p) (same : ∀ l : List UInt8, Fit l.length x → run into l x = run into l y ∧ Fit l.length y)
    (imp : p → q) : Runs m buf y q := by
  obtain ⟨r,out,go,size,post⟩ := h
  refine ⟨r,out,go,size,fun ok_ => ?_⟩
  obtain ⟨are,fit,hp⟩ := post ok_
  have := same (raw buf.val) (by rw [PeBytes.raw_length]; exact fit)
  rw [PeBytes.raw_length] at this
  exact ⟨are.trans this.1,this.2,imp hp⟩

/-- Fields inside a part become part of it. -/
theorem inside_all {k : Nat} : ∀ (fields : List (Nat × List UInt8)) (x : List UInt8),
    (∀ f ∈ fields, f.1+f.2.length ≤ x.length) → ∀ l : List UInt8, k+x.length ≤ l.length →
      run into l (at_ k x :: fields.map fun f => at_ (k+f.1) f.2) =
        run into l [at_ k (fields.foldl (fun x f => set x f.1 f.2) x)] ∧
        (fields.foldl (fun x f => set x f.1 f.2) x).length = x.length
  | [],x,_,l,_ => ⟨rfl,rfl⟩
  | f::fs,x,h,l,fit => by
    have hf := h f (by simp)
    have len := set_length hf
    obtain ⟨a,b⟩ := inside_all fs (set x f.1 f.2) (fun g hg => by rw [len]; exact h g (by simp [hg])) l (by rw [len]; exact fit)
    refine ⟨Eq.trans ?_ a,b.trans len⟩
    change run into (store (store l k x) (k+f.1) f.2) _ = run into (store l k (store x f.1 f.2)) _
    rw [store_inside fit hf]

theorem fold_fields (k : Nat) (x : List UInt8) (fields : List (Nat × List UInt8))
    (h : ∀ f ∈ fields, f.1+f.2.length ≤ x.length) (l : List UInt8)
    (fit : Fit l.length (at_ k x :: fields.map fun f => at_ (k+f.1) f.2)) :
    run into l (at_ k x :: fields.map fun f => at_ (k+f.1) f.2) =
      run into l [at_ k (fields.foldl (fun x f => set x f.1 f.2) x)] ∧
      Fit l.length [at_ k (fields.foldl (fun x f => set x f.1 f.2) x)] := by
  have room : k+x.length ≤ l.length := fit (at_ k x) (by simp)
  obtain ⟨a,b⟩ := inside_all (k := k) fields x h l room
  refine ⟨a,fun p hp => ?_⟩
  rw [List.mem_singleton.mp hp]
  change k+(fields.foldl (fun x f => set x f.1 f.2) x).length ≤ _
  omega

/-- A part right after another. -/
theorem run_next {l x y : List UInt8} {k n : Nat} {rest : List Part} (is : n = k+x.length)
    (fit : Fit l.length (at_ k x :: at_ n y :: rest)) :
    run into l (at_ k x :: at_ n y :: rest) = run into l (at_ k (x ++ y) :: rest) ∧ Fit l.length (at_ k (x ++ y) :: rest) := by
  subst is
  have room : k+x.length+y.length ≤ l.length := fit (at_ (k+x.length) y) (by simp)
  have first : k+x.length ≤ l.length := by omega
  constructor
  · change run into (store (store l k x) (k+x.length) y) rest = run into (store l k (x ++ y)) rest
    congr 1
    apply List.ext_getElem?
    intro i
    rw [PeStore.store_get (by rw [PeStore.store_length first]; exact room),PeStore.store_get first,
      PeStore.store_get (by rw [List.length_append]; omega),List.getElem?_append,List.length_append]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · change k+(x ++ y).length ≤ _; rw [List.length_append]; omega
    · exact fit p (by simp [hp])

/-! Thunks. -/

/-- The bytes of the thunk at `place`. -/
def thunkBytes (machine : Machine) (base place slot resolver : Nat) : List UInt8 :=
  match machine with
  | .I386 => -- mov eax, offset slot; jmp resolver
    [0xb8] ++ leBytes 4 (base+slot) ++ [0xe9] ++ leBytes 4 (filled near (place+6) resolver 0)
  | .Amd64 => -- lea rax, [slot]; jmp resolver
    [0x48,0x8d,0x05] ++ leBytes 4 (filled near (place+3) slot 0) ++ [0xe9] ++ leBytes 4 (filled near (place+8) resolver 0)
  | .Arm64 => -- adrp x17, slot; add x17, x17, slot; b resolver
    leBytes 4 (filled page place slot (adrp 17)) ++ leBytes 4 (filled offset (place+4) slot (add 17)) ++
      leBytes 4 (filled branch (place+8) resolver 0x14000000)

/-- The reference linker accepts the fields of the thunk. -/
def ThunkFits (machine : Machine) (base place slot resolver : Nat) : Prop :=
  match machine with
  | .I386 => base+slot < 2^32 ∧ Fills near (place+6) resolver 0
  | .Amd64 => Fills near (place+3) slot 0 ∧ Fills near (place+8) resolver 0
  | .Arm64 => ThunkFills place slot resolver

private theorem leBytes4 (v : Nat) : ∃ a b c d, leBytes 4 v = [a,b,c,d] := ⟨_,_,_,_,rfl⟩

theorem thunk_runs (buf : Slice Std.U8) (k : Std.U64) (places : write.Places) (slot resolver : Std.U64) (machine : Machine)
    (low_ : places.text.val+k.val+12 < 2^62) :
    Runs (write.thunk buf k places slot resolver machine) buf
      [at_ k.val (thunkBytes machine places.base.val (places.text.val+k.val) slot.val resolver.val)]
      (ThunkFits machine places.base.val (places.text.val+k.val) slot.val resolver.val) := by
  unfold write.thunk
  cases machine with
  | I386 =>
    simp only [lift]
    generalize hs : Array.to_slice (n := 10#usize) _ = s
    have raws : raw s.val = [0xb8,0,0,0,0,0xe9,0,0,0,0] := by rw [← hs,PeBytes.whole]; rfl
    simp only [bind_ok]
    steps (put_runs buf k s) as b1 len1 are1 fit1 fact1
    sums k 1#u64 as k1 is1
    sums places.base slot as v isv
    steps (put32_runs b1 k1 v) as b2 len2 are2 fit2 fact2
    sums k 6#u64 as k2 is2
    have is1 : k1.val = k.val+1 := is1
    have is2 : k2.val = k.val+6 := is2
    have two := (rel_runs b2 k2 places.text resolver (by omega)).next len2 are2 fit2 fact2
    refine Runs.same (two.next len1 are1 fit1 fact1) (y := [at_ k.val (thunkBytes .I386 places.base.val (places.text.val+k.val) slot.val resolver.val)])
      (fun l fit => ?_) (fun h => ⟨isv ▸ h.2.1,by have := h.2.2; rwa [is2,← Nat.add_assoc] at this⟩)
    rw [is1,is2,isv,raws,← Nat.add_assoc] at fit ⊢
    have := fold_fields k.val [0xb8,0,0,0,0,0xe9,0,0,0,0] [(1,leBytes 4 (places.base.val+slot.val)),(6,leBytes 4 (filled near (places.text.val+k.val+6) resolver.val 0))]
      (by simp) l fit
    exact this
  | Amd64 =>
    simp only [lift]
    generalize hs : Array.to_slice (n := 12#usize) _ = s
    have raws : raw s.val = [0x48,0x8d,0x05,0,0,0,0,0xe9,0,0,0,0] := by rw [← hs,PeBytes.whole]; rfl
    simp only [bind_ok]
    steps (put_runs buf k s) as b1 len1 are1 fit1 fact1
    sums k 3#u64 as k1 is1
    have is1 : k1.val = k.val+3 := is1
    steps (rel_runs b1 k1 places.text slot (by omega)) as b2 len2 are2 fit2 fact2
    sums k 8#u64 as k2 is2
    have is2 : k2.val = k.val+8 := is2
    have two := (rel_runs b2 k2 places.text resolver (by omega)).next len2 are2 fit2 fact2
    refine Runs.same (two.next len1 are1 fit1 fact1) (fun l fit => ?_)
      (fun h => ⟨by have := h.2.1; rwa [is1,← Nat.add_assoc] at this,by have := h.2.2; rwa [is2,← Nat.add_assoc] at this⟩)
    rw [is1,is2,raws,← Nat.add_assoc,← Nat.add_assoc] at fit ⊢
    exact fold_fields k.val [0x48,0x8d,0x05,0,0,0,0,0xe9,0,0,0,0] [(3,leBytes 4 (filled near (places.text.val+k.val+3) slot.val 0)),
      (8,leBytes 4 (filled near (places.text.val+k.val+8) resolver.val 0))] (by simp) l fit
  | Arm64 =>
    refine Runs.same (DelayArm64.thunk_runs buf k places.text slot resolver low_) (fun l fit => ?_) id
    obtain ⟨a,fit⟩ := run_next (rest := [_]) rfl fit
    obtain ⟨b,fit⟩ := run_next (rest := []) rfl fit
    exact ⟨a.trans b,fit⟩

/-! Resolvers. -/

/-- The bytes of the resolver at `place`: its code with the addresses of the
descriptor and the helper in their fields. -/
def resolverBytes (machine : Machine) (base place descriptor helper : Nat) : List UInt8 :=
  match machine with
  | .I386 => set (set (raw x86.TAIL_MERGE.val) 4 (leBytes 4 (base+descriptor))) 9 (leBytes 4 (filled near (place+9) helper 0))
  | .Amd64 => set (set (raw x86.RESOLVER.val) 54 (leBytes 4 (filled near (place+54) descriptor 0))) 59
      (leBytes 4 (filled near (place+59) helper 0))
  | .Arm64 => set (set (set (set (raw arm64.RESOLVER.val) 48 (leBytes 4 (filled page (place+48) descriptor (adrp 0)))) 52
      (leBytes 4 (filled offset (place+52) descriptor (add 0)))) 56 (leBytes 4 (filled page (place+56) helper (adrp 2)))) 60
      (leBytes 4 (filled offset (place+60) helper (add 2)))

/-- The reference linker accepts the fields of the resolver. -/
def ResolverFits (machine : Machine) (base place descriptor helper : Nat) : Prop :=
  match machine with
  | .I386 => base+descriptor < 2^32 ∧ Fills near (place+9) helper 0
  | .Amd64 => Fills near (place+54) descriptor 0 ∧ Fills near (place+59) helper 0
  | .Arm64 => PairFills (place+48) descriptor 0 ∧ PairFills (place+56) helper 2

theorem resolver_runs (buf : Slice Std.U8) (d : Dll) (places : write.Places) (machine : Machine)
    (low_ : places.text.val+d.resolver.val+119 < 2^62) :
    Runs (write.resolver buf d places machine) buf
      [at_ d.resolver.val (resolverBytes machine places.base.val (places.text.val+d.resolver.val)
        (places.data.val+d.descriptor.val) places.helper.val)]
      (ResolverFits machine places.base.val (places.text.val+d.resolver.val) (places.data.val+d.descriptor.val) places.helper.val) := by
  unfold write.resolver
  sums places.data d.descriptor as t ist
  rw [← ist]
  cases machine with
  | I386 =>
    simp only [lift,bind_ok]
    steps (put_runs buf d.resolver x86.TAIL_MERGE.to_slice) as b1 len1 are1 fit1 fact1
    sums d.resolver x86.MERGE_DESCRIPTOR as k1 is1
    sums places.base t as v isv
    steps (put32_runs b1 k1 v) as b2 len2 are2 fit2 fact2
    sums d.resolver x86.MERGE_HELPER as k2 is2
    have is1 : k1.val = d.resolver.val+4 := by rw [is1,x86.MERGE_DESCRIPTOR]; rfl
    have is2 : k2.val = d.resolver.val+9 := by rw [is2,x86.MERGE_HELPER]; rfl
    have two := (rel_runs b2 k2 places.text places.helper (by omega)).next len2 are2 fit2 fact2
    refine Runs.same (two.next len1 are1 fit1 fact1) (fun l fit => ?_)
      (fun h => ⟨isv ▸ h.2.1,by have := h.2.2; rwa [is2,← Nat.add_assoc] at this⟩)
    rw [is1,is2,isv,PeBytes.whole,← Nat.add_assoc] at fit ⊢
    exact fold_fields d.resolver.val (raw x86.TAIL_MERGE.val) [(4,leBytes 4 (places.base.val+t.val)),
      (9,leBytes 4 (filled near (places.text.val+d.resolver.val+9) places.helper.val 0))] (by simp) l fit
  | Amd64 =>
    simp only [lift,bind_ok]
    steps (put_runs buf d.resolver x86.RESOLVER.to_slice) as b1 len1 are1 fit1 fact1
    sums d.resolver x86.DESCRIPTOR as k1 is1
    have is1 : k1.val = d.resolver.val+54 := by rw [is1,x86.DESCRIPTOR]; rfl
    steps (rel_runs b1 k1 places.text t (by omega)) as b2 len2 are2 fit2 fact2
    sums d.resolver x86.HELPER as k2 is2
    have is2 : k2.val = d.resolver.val+59 := by rw [is2,x86.HELPER]; rfl
    have two := (rel_runs b2 k2 places.text places.helper (by omega)).next len2 are2 fit2 fact2
    refine Runs.same (two.next len1 are1 fit1 fact1) (fun l fit => ?_)
      (fun h => ⟨by have := h.2.1; rwa [is1,← Nat.add_assoc] at this,by have := h.2.2; rwa [is2,← Nat.add_assoc] at this⟩)
    rw [is1,is2,PeBytes.whole,← Nat.add_assoc,← Nat.add_assoc] at fit ⊢
    exact fold_fields d.resolver.val (raw x86.RESOLVER.val) [(54,leBytes 4 (filled near (places.text.val+d.resolver.val+54) t.val 0)),
      (59,leBytes 4 (filled near (places.text.val+d.resolver.val+59) places.helper.val 0))] (by simp) l fit
  | Arm64 =>
    simp only [lift,bind_ok]
    steps (put_runs buf d.resolver arm64.RESOLVER.to_slice) as b1 len1 are1 fit1 fact1
    sums d.resolver arm64.DESCRIPTOR as k1 is1
    have is1 : k1.val = d.resolver.val+48 := by rw [is1,arm64.DESCRIPTOR]; rfl
    steps (address_runs b1 k1 places.text t 0#u32 (by simp) (by omega)) as b2 len2 are2 fit2 fact2
    sums d.resolver arm64.HELPER as k2 is2
    have is2 : k2.val = d.resolver.val+56 := by rw [is2,arm64.HELPER]; rfl
    have two := (address_runs b2 k2 places.text places.helper 2#u32 (by simp) (by omega)).next len2 are2 fit2 fact2
    refine Runs.same (two.next len1 are1 fit1 fact1) (fun l fit => ?_)
      (fun h => ⟨by have := h.2.1; rwa [is1,← Nat.add_assoc] at this,by have := h.2.2; rwa [is2,← Nat.add_assoc] at this⟩)
    rw [is1,is2,PeBytes.whole,← Nat.add_assoc,← Nat.add_assoc] at fit ⊢
    exact fold_fields d.resolver.val (raw arm64.RESOLVER.val)
      [(48,leBytes 4 (filled page (places.text.val+d.resolver.val+48) t.val (adrp 0))),
        (52,leBytes 4 (filled offset (places.text.val+d.resolver.val+52) t.val (add 0))),
        (56,leBytes 4 (filled page (places.text.val+d.resolver.val+56) places.helper.val (adrp 2))),
        (60,leBytes 4 (filled offset (places.text.val+d.resolver.val+60) places.helper.val (add 2)))] (by simp) l fit

end DelayCode
