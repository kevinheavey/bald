import SystemLinkLower
import LinkTlsLowerProofs
import SystemLinkReloc

/-! The rewriting of code keeps every section in place and only changes
the instructions that it recognizes. `LinkTlsLowerProofs` executes the
shared TLS forms: `gd_result`, `ld_result`, `ie_result` and
`desc_result` give the registers after each replacement. -/
namespace SystemLink.Lower

private theorem set_size (d : ByteArray) (i : Nat) (v : UInt8) : (d.set! i v).size = d.size := by
  change (d.data.set! i v).size = d.data.size
  simp

theorem patch_size (x : Change) (d : ByteArray) : (patch d x).size = d.size := by
  unfold patch
  generalize x.code.zipIdx = l
  induction l generalizing d with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons,ih,set_size]

private theorem patches_size (xs : List Change) (d : ByteArray) : (xs.foldl patch d).size = d.size := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,patch_size]

/-- A section keeps its size, alignment, permissions and place in the
link. Only its bytes and relocations can change. -/
theorem run_shape {c d : Contribution} {target : Nat → Target} (ok : run c target = .ok d) :
    d.data.size = c.data.size ∧ {d with data := c.data, relocs := c.relocs} = c := by
  unfold run at ok
  split at ok
  · cases ok; exact ⟨rfl,rfl⟩
  · cases h : step c target c.relocs.toList [] #[] with
    | error => simp [h,Bind.bind,Except.bind] at ok
    | ok r =>
      simp only [h,Bind.bind,Except.bind] at ok
      split at ok
      · cases ok
      cases ok
      exact ⟨patches_size _ _,rfl⟩

/-- Data and sections without such accesses are copied as they are. -/
theorem run_data {c : Contribution} {target : Nat → Target} (data : c.code = false) :
    run c target = .ok c := by simp [run,data]

/-- The three direct forms. The operand keeps its offset and addend. -/
theorem direct_forms {c : Contribution} {r : Reloc} {x : Change} (ok : direct c r = some x) :
    (r.code = 42 ∧ x = ⟨r.offset-2,[0x8d],[{r with code := 2}]⟩) ∨
    (r.code = 41 ∧ (x = ⟨r.offset-2,[0x67,0xe8],[{r with code := 4}]⟩ ∨
      x = ⟨r.offset-2,[0x67,0xe9],[{r with code := 4}]⟩)) := by
  unfold direct at ok
  split at ok
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inl ⟨‹r.code = 42›,rfl⟩
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inr ⟨‹r.code = 41›,.inl rfl⟩
  · simp only [bind,Option.bind_eq_some_iff,guard,pure,Option.some.injEq] at ok
    obtain ⟨_,_,rfl⟩ := ok
    exact .inr ⟨‹r.code = 41›,.inr rfl⟩
  · cases ok

/-- With the usual addend of -4, a direct operand added to the address
of the next instruction gives the symbol itself. A GOT access loaded
the same address from the slot. -/
theorem direct_value (m : Meaning) (field : Nat) :
    Value.relative.compute m (-4) field + (field+4 : Nat) = m.symbol ∧
    Value.branch.compute m (-4) field + (field+4 : Nat) = m.branch := by
  simp only [Value.compute]
  omega

/-! ## Where the replacements are -/

theorem separate_apart {size : Nat} {cs : List Change} (ok : separate size cs = true) :
    (∀ x ∈ cs, x.start+x.code.length ≤ size) ∧
      cs.Pairwise fun x y => x.start+x.code.length ≤ y.start ∨ y.start+y.code.length ≤ x.start := by
  unfold separate at ok
  have perm := List.mergeSort_perm cs fun x y => decide (x.start ≤ y.start)
  generalize cs.mergeSort (fun x y => decide (x.start ≤ y.start)) = order at ok perm
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨fun x hx => ok.1 x (perm.mem_iff.mpr hx),
    (List.Perm.pairwise_iff (fun h => h.symm) perm).mp ?_⟩
  have next := ok.2
  clear ok perm
  suffices h : order.Pairwise fun x y => x.start+x.code.length ≤ y.start from h.imp .inl
  induction order with
  | nil => exact .nil
  | cons a rest ih =>
    have tail := ih (by
      intro p hp
      cases rest with
      | nil => simp at hp
      | cons c rest => exact next p (by simp at hp ⊢; exact .inr hp))
    refine List.pairwise_cons.mpr ⟨?_,tail⟩
    cases rest with
    | nil => simp
    | cons c rest =>
      have first := next (a,c) (by simp)
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact first
      · have := (List.pairwise_cons.mp tail).1 y hy
        simp only at first
        omega

private theorem get_same (d : ByteArray) (i : Nat) (v : UInt8) (lt : i < d.size) : (d.set! i v).data[i]? = some v := by
  change (d.data.set! i v)[i]? = some v
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_self_of_lt lt]

private theorem get_other (d : ByteArray) (i j : Nat) (v : UInt8) (ne : i ≠ j) : (d.set! i v).data[j]? = d.data[j]? := by
  change (d.data.set! i v)[j]? = d.data[j]?
  rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds_ne ne]

theorem patch_outside (x : Change) (d : ByteArray) {j : Nat} (out : j < x.start ∨ x.start+x.code.length ≤ j) :
    (patch d x).data[j]? = d.data[j]? := by
  unfold patch
  have far : ∀ p ∈ x.code.zipIdx, x.start+p.2 ≠ j := by
    intro p hp
    have := List.snd_lt_of_mem_zipIdx hp
    omega
  generalize x.code.zipIdx = l at far
  induction l generalizing d with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,ih _ fun p hp => far p (List.mem_cons_of_mem _ hp),get_other _ _ _ _ (far a List.mem_cons_self)]

theorem patch_inside (x : Change) (d : ByteArray) (fits : x.start+x.code.length ≤ d.size) {i : Nat} (lt : i < x.code.length) :
    (patch d x).data[x.start+i]? = some (UInt8.ofNat x.code[i]) := by
  unfold patch
  suffices h : ∀ (code : List Nat) (from_ : Nat) (d : ByteArray), x.start+from_+code.length ≤ d.size → ∀ i (lt : i < code.length),
      ((code.zipIdx from_).foldl (fun d (v,i) => d.set! (x.start+i) (UInt8.ofNat v)) d).data[x.start+from_+i]? =
        some (UInt8.ofNat code[i]) from by simpa using h x.code 0 d (by omega) i lt
  intro code
  induction code with
  | nil => intro _ _ _ i lt; simp at lt
  | cons c code ih =>
    intro from_ d fits i lt
    rw [List.zipIdx_cons,List.foldl_cons]
    simp only [List.length_cons] at fits lt
    cases i with
    | succ i =>
      have := ih (from_+1) (d.set! (x.start+from_) (UInt8.ofNat c)) (by rw [set_size]; omega) i (by omega)
      rw [show x.start+from_+(i+1) = x.start+(from_+1)+i by omega,this]
      rfl
    | zero =>
      have far : ∀ (l : List (Nat × Nat)) (d : ByteArray), (∀ p ∈ l, x.start+p.2 ≠ x.start+from_) →
          (l.foldl (fun d (v,i) => d.set! (x.start+i) (UInt8.ofNat v)) d).data[x.start+from_]? = d.data[x.start+from_]? := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a l ih =>
          intro d far
          rw [List.foldl_cons,ih _ fun p hp => far p (List.mem_cons_of_mem _ hp),get_other _ _ _ _ (far a List.mem_cons_self)]
      rw [Nat.add_zero]
      refine (far (code.zipIdx (from_+1)) _ fun p hp => ?_).trans (get_same _ _ _ (by omega))
      have := List.le_snd_of_mem_zipIdx hp
      omega

/-- After all replacements, each has its own bytes and the rest of the section is as before. -/
theorem patches_installed {cs : List Change} {d : ByteArray} (ok : separate d.size cs = true) :
    (∀ x ∈ cs, ∀ i (lt : i < x.code.length), (cs.foldl patch d).data[x.start+i]? = some (UInt8.ofNat x.code[i])) ∧
      ∀ j, (∀ x ∈ cs, j < x.start ∨ x.start+x.code.length ≤ j) → (cs.foldl patch d).data[j]? = d.data[j]? := by
  obtain ⟨fits,apart⟩ := separate_apart ok
  clear ok
  have outside : ∀ (cs : List Change) (d : ByteArray) j, (∀ x ∈ cs, j < x.start ∨ x.start+x.code.length ≤ j) →
      (cs.foldl patch d).data[j]? = d.data[j]? := by
    intro cs
    induction cs with
    | nil => intro _ _ _; rfl
    | cons c cs ih =>
      intro d j far
      rw [List.foldl_cons,ih _ _ fun x hx => far x (List.mem_cons_of_mem _ hx),patch_outside _ _ (far c List.mem_cons_self)]
  refine ⟨?_,outside cs d⟩
  induction cs generalizing d with
  | nil => simp
  | cons c cs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    intro x hx i lt
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [outside cs _ _ fun y hy => by have := first y hy; omega]
      exact patch_inside x d (fits x List.mem_cons_self) lt
    · exact ih (fun y hy => by rw [patch_size]; exact fits y (List.mem_cons_of_mem _ hy)) rest x hx i lt

/-! ## Which replacements there are -/

/-- The replacement is made for this relocation, alone or together with the one before or after it. -/
def Change.For (c : Contribution) (target : Nat → Target) (x : Change) (r : Reloc) : Prop :=
  single c target r = some x ∨ ∃ s ∈ c.relocs, pair c target r s = some x ∨ pair c target s r = some x

/-- Every relocation stays, or a replacement takes its place, which has relocations of its own. -/
structure Accounted (c : Contribution) (target : Nat → Target) (rs : List Reloc) (cs : List Change) (out : Array Reloc) : Prop where
  made : ∀ x ∈ cs, (∃ r ∈ c.relocs, x.For c target r) ∧ ∀ r ∈ x.relocs, r ∈ out
  kept : ∀ r ∈ c.relocs, r ∈ rs ∨ r ∈ out ∨ ∃ x ∈ cs, x.For c target r

private theorem step_accounted {c : Contribution} {target : Nat → Target} {rs : List Reloc} {cs : List Change} {out : Array Reloc}
    {ds : List Change} {all : Array Reloc} (ok : step c target rs cs out = .ok (ds,all)) (sub : ∀ r ∈ rs, r ∈ c.relocs)
    (h : Accounted c target rs cs out) : Accounted c target [] ds all := by
  have grow : ∀ {rs : List Reloc} {r : Reloc} {cs : List Change} {out : Array Reloc} {x : Change}, r ∈ c.relocs →
      single c target r = some x → Accounted c target (r::rs) cs out → Accounted c target rs (x::cs) (out ++ x.relocs.toArray) := by
    intro rs r cs out x hr eq h
    refine ⟨?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨⟨r,hr,.inl eq⟩,fun q hq => Array.mem_append.mpr (.inr (by simpa using hq))⟩
      · exact ⟨(h.made y hy).1,fun q hq => Array.mem_append.mpr (.inl ((h.made y hy).2 q hq))⟩
    · intro q hq
      rcases h.kept q hq with a | a | ⟨y,hy,a⟩
      · rcases List.mem_cons.mp a with rfl | a
        · exact .inr (.inr ⟨x,List.mem_cons_self,.inl eq⟩)
        · exact .inl a
      · exact .inr (.inl (Array.mem_append.mpr (.inl a)))
      · exact .inr (.inr ⟨y,List.mem_cons_of_mem _ hy,a⟩)
  have stay : ∀ {rs : List Reloc} {r : Reloc} {cs : List Change} {out : Array Reloc}, Accounted c target (r::rs) cs out →
      Accounted c target rs cs (out.push r) := by
    intro rs r cs out h
    refine ⟨fun y hy => ⟨(h.made y hy).1,fun q hq => Array.mem_push.mpr (.inl ((h.made y hy).2 q hq))⟩,?_⟩
    intro q hq
    rcases h.kept q hq with a | a | a
    · rcases List.mem_cons.mp a with rfl | a
      · exact .inr (.inl (Array.mem_push.mpr (.inr rfl)))
      · exact .inl a
    · exact .inr (.inl (Array.mem_push.mpr (.inl a)))
    · exact .inr (.inr a)
  fun_induction step c target rs cs out with
  | case1 => cases ok; exact h
  | case2 r cs out s tail x eq _ _ ih =>
    refine ih ok (fun q hq => sub q (by simp [hq])) ⟨?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨⟨r,sub r (by simp),.inr ⟨s,sub s (by simp),.inl eq⟩⟩,fun q hq => Array.mem_append.mpr (.inr (by simpa using hq))⟩
      · exact ⟨(h.made y hy).1,fun q hq => Array.mem_append.mpr (.inl ((h.made y hy).2 q hq))⟩
    · intro q hq
      rcases h.kept q hq with a | a | ⟨y,hy,a⟩
      · simp only [List.mem_cons] at a
        rcases a with rfl | rfl | a
        · exact .inr (.inr ⟨x,List.mem_cons_self,.inr ⟨s,sub s (by simp),.inl eq⟩⟩)
        · exact .inr (.inr ⟨x,List.mem_cons_self,.inr ⟨r,sub r (by simp),.inr eq⟩⟩)
        · exact .inl a
      · exact .inr (.inl (Array.mem_append.mpr (.inl a)))
      · exact .inr (.inr ⟨y,List.mem_cons_of_mem _ hy,a⟩)
  | case3 r cs out s tail _ one more ih =>
    have rest : ∀ q ∈ s::tail, q ∈ c.relocs := fun q hq => sub q (List.mem_cons_of_mem _ hq)
    simp only [one] at ok
    split at ok
    · rename_i x eq
      exact more x ok rest (grow (sub r (by simp)) eq h)
    · split at ok
      · cases ok
      · exact ih ok rest (stay h)
  | case4 r cs out one more ih =>
    have rest : ∀ q ∈ ([] : List Reloc), q ∈ c.relocs := by simp
    simp only [one] at ok
    split at ok
    · rename_i x eq
      exact more x ok rest (grow (sub r (by simp)) eq h)
    · split at ok
      · cases ok
      · exact ih ok rest (stay h)

/-- The code of a program without a loader after the rewriting. -/
theorem run_exact {c d : Contribution} {target : Nat → Target} (ok : run c target = .ok d) :
    ∃ cs, Accounted c target [] cs d.relocs ∧ (∀ x ∈ cs, x.start+x.code.length ≤ c.data.size) ∧
      (∀ x ∈ cs, ∀ i (lt : i < x.code.length), d.data.data[x.start+i]? = some (UInt8.ofNat x.code[i])) ∧
      ∀ j, (∀ x ∈ cs, j < x.start ∨ x.start+x.code.length ≤ j) → d.data.data[j]? = c.data.data[j]? := by
  unfold run at ok
  split at ok
  · cases ok
    exact ⟨[],⟨by simp,fun r hr => .inr (.inl hr)⟩,by simp,by simp,fun _ _ => rfl⟩
  · obtain ⟨⟨cs,relocs⟩,made,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,apart,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    have apart := CoreLink.require_ok.mp apart
    obtain ⟨inside,outside⟩ := patches_installed apart
    exact ⟨cs,step_accounted made (fun r hr => Array.mem_toList_iff.mp hr)
      ⟨by simp,fun r hr => .inl (Array.mem_toList_iff.mpr hr)⟩,(separate_apart apart).1,inside,outside⟩

end SystemLink.Lower
