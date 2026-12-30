import MachoCutNames

/-! A section that is cut has only relocations that tell an address in it. -/
open Aeneas Aeneas.Std Result bald_macho_atoms bald_macho_atom_cut bald_macho_input ParseRun ControlFlow
open MachoInput (recordOf)
open MachoLink.Bald (Clear names)
open bald_macho_types (RelocationInfo)
namespace MachoCut
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- The record before the one at `i`. -/
def prior (rs : List RelocationInfo) (i : Nat) : Option MachoLink.Reloc.Record := if i = 0 then none else (rs[i-1]?).map recordOf

theorem after_half_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {s : MachoSection} {i : Std.Usize} (h : after_half cputype s i = ok false) :
    ∀ q ∈ prior s.relocs.val i.val, ¬(q.code = MachoLink.Reloc.subtractor arch ∧ q.external = false) ∧ ¬(arch ≠ .x64 ∧ q.code = MachoLink.Reloc.ADDEND) := by
  unfold after_half at h
  peel h with o less
  peel h with o1 get
  intro q m
  unfold prior at m
  split at m
  · cases m
  rename_i nz
  rcases one_less less with ⟨_,zero⟩ | ⟨b,rfl,_,b_⟩
  · exact absurd zero nz
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice RelocationInfo) s.relocs.deref b = ok o1 := get
  have get := got get
  rw [deref_is,b_] at get
  have get : s.relocs.val[i.val-1]? = o1 := get
  rw [get] at m
  obtain ⟨r,rfl,rfl⟩ := Option.map_eq_some_iff.mp m
  dsimp only at h
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,arm⟩
  · refine ⟨fun ⟨code,ext⟩ => ?_,fun no => absurd rfl no.1⟩
    simp only [bald_macho_types.CPU_TYPE_X86_64] at h
    peel h with c c_
    have c_ := type_ok c_
    rcases tested h with ⟨_,h⟩ | ⟨no,_⟩
    · peel h with b1 e
      have e := external_ok e
      rw [e,ext] at h
      cases same h
    · refine no (UScalar.eq_of_val_eq (c_.trans (code.trans ?_)))
      unfold bald_macho_types.X86_64_RELOC_SUBTRACTOR; rfl
  · simp only [bald_macho_types.CPU_TYPE_ARM64] at h
    peel h with c c_
    have c_ := type_ok c_
    have sub : MachoLink.Reloc.subtractor arch = bald_macho_types.ARM64_RELOC_SUBTRACTOR.val := by
      unfold bald_macho_types.ARM64_RELOC_SUBTRACTOR
      cases arch <;> first | exact absurd rfl arm | rfl
    have add : c ≠ bald_macho_types.ARM64_RELOC_ADDEND ∧ ¬(c = bald_macho_types.ARM64_RELOC_SUBTRACTOR ∧ (recordOf r).external = false) := by
      rcases tested h with ⟨yes,h⟩ | ⟨no,h⟩
      · peel h with b1 e
        have e := external_ok e
        rcases tested h with ⟨ext,h⟩ | ⟨_,h⟩
        · exact ⟨by simpa using same h,fun both => by rw [← e,ext] at both; cases both.2⟩
        · cases same h
      · exact ⟨by simpa using same h,fun both => no both.1⟩
    refine ⟨fun ⟨code,ext⟩ => add.2 ⟨UScalar.eq_of_val_eq (c_.trans (code.trans sub)),ext⟩,fun ⟨_,code⟩ => add.1 (UScalar.eq_of_val_eq (c_.trans (code.trans addend_is.symm)))⟩

theorem says_where_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {s : MachoSection} {i : Std.Usize} {r : RelocationInfo} {target}
    (h : says_where cputype d s i r target = ok true) : Clear arch (prior s.relocs.val i.val) (recordOf r) := by
  have far {o} (h : (do
      let o ← x86_pcrel_target cputype d s r
      ok (core.option.Option.is_some o)) = ok o) (yes : o = true) : Clear arch (prior s.relocs.val i.val) (recordOf r) := by
    subst yes
    peel h with o run
    cases o with
    | none => cases same h
    | some v => exact .inr (distance_says is run)
  unfold says_where at h
  peel h with c c_
  have c_ := type_ok c_
  rcases tested h with ⟨zero,h⟩ | ⟨_,h⟩
  case inr => exact far h rfl
  peel h with n n_
  have n_ := length_ok n_
  rcases tested h with ⟨three_,h⟩ | ⟨_,h⟩
  case inr => exact far h rfl
  peel h with b half
  rcases tested h with ⟨_,h⟩ | ⟨no,h⟩
  · exact far h rfl
  peel h with b1 numbers
  rcases tested h with ⟨_,h⟩ | ⟨_,h⟩
  · exact far h rfl
  have no : b = false := by simpa using no
  subst no
  exact .inl ⟨by rw [← c_,zero]; unfold UNSIGNED_RELOC; rfl,by rw [← n_,three_]; rfl,after_half_ok is half⟩

/-- Some of the lists have been emptied. -/
def Shrunk (cuts cuts' : List (alloc.vec.Vec Std.U64)) : Prop := cuts'.length = cuts.length ∧ ∀ (k : Nat) c, cuts'[k]? = some c → cuts[k]? = some c ∨ c.val = []

theorem Shrunk.refl (cuts : List (alloc.vec.Vec Std.U64)) : Shrunk cuts cuts := ⟨rfl,fun _ _ e => .inl e⟩

theorem Shrunk.trans {a b c : List (alloc.vec.Vec Std.U64)} (h : Shrunk a b) (h' : Shrunk b c) : Shrunk a c :=
  ⟨h'.1.trans h.1,fun k x e => by
    rcases h'.2 k x e with e | e
    · exact h.2 k x e
    · exact .inr e⟩

/-- What holds for the relocation at `i` of a section once `protect` has seen it. -/
def Safe (arch : MachoLink.Arch) (rs : List RelocationInfo) (cuts : List (alloc.vec.Vec Std.U64)) (i : Nat) : Prop :=
  ∀ r, rs[i]? = some r → names arch (recordOf r) = true → (recordOf r).number ≠ 0 → ∀ c, cuts[(recordOf r).number-1]? = some c → c.val ≠ [] → Clear arch (prior rs i) (recordOf r)

theorem Safe.shrunk {arch rs cuts cuts' i} (safe : Safe arch rs cuts i) (less : Shrunk cuts cuts') : Safe arch rs cuts' i := by
  intro r hr n nz c hc full
  rcases less.2 _ c hc with e | e
  · exact safe r hr n nz c e full
  · exact absurd e full

/-- After the first `j` relocations of a section. `flag` tells whether one names a section. -/
structure Protected (arch : MachoLink.Arch) (rs : List RelocationInfo) (before : List (alloc.vec.Vec Std.U64)) (j : Nat) (cuts : List (alloc.vec.Vec Std.U64)) (flag : Bool) : Prop where
  less : Shrunk before cuts
  safe : ∀ i, i < j → Safe arch rs cuts i
  plain : flag = false → ∀ i r, i < j → rs[i]? = some r → names arch (recordOf r) = false

theorem Protected.more {arch rs before j cuts flag} (at_ : Protected arch rs before j cuts flag) {cuts' flag'} {r} (hr : rs[j]? = some r) (less : Shrunk cuts cuts')
    (safe : Safe arch rs cuts' j) (flag_ : flag' = true ∨ (flag' = flag ∧ names arch (recordOf r) = false)) : Protected arch rs before (j+1) cuts' flag' := by
  refine ⟨at_.less.trans less,fun i lt => ?_,fun off i q lt hq => ?_⟩
  · by_cases old : i < j
    · exact (at_.safe i old).shrunk less
    · obtain rfl : i = j := by omega
      exact safe
  · rcases flag_ with yes | ⟨same_,no⟩
    · rw [yes] at off; cases off
    · by_cases old : i < j
      · exact at_.plain (same_ ▸ off) i q old hq
      · obtain rfl : i = j := by omega
        rw [hr] at hq; cases hq; exact no

theorem protect_inner {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {old : Slice MachoSection} {cuts cuts' : Slice (alloc.vec.Vec Std.U64)} {s : MachoSection} {flag'}
    (h : protect_loop0_loop0 ⟨⟨s.relocs.slice,0⟩,0#usize⟩ cputype d old cuts s.segname s.sectname s.addr s.size s.offset s.align_pow2 s.alignment_offset s.flags s.input_section s.relocs s.extras false = ok (cuts',flag')) :
    Protected arch s.relocs.val cuts.val s.relocs.val.length cuts'.val flag' := by
  unfold protect_loop0_loop0 at h
  refine loop_ok (Inv := fun x => ∃ j, Before s.relocs.slice j x.1 ∧ Protected arch s.relocs.val cuts.val j x.2.1.val x.2.2) (left := fun x => s.relocs.val.length - x.1.iter.i)
    (Post := fun x => Protected arch s.relocs.val cuts.val s.relocs.val.length x.1.val x.2) ?goes ?stops _ _ ⟨0,⟨rfl,rfl⟩,.refl _,fun _ lt => by omega,fun _ _ _ lt => by omega⟩ h
  case goes =>
    rintro ⟨it,cs,f⟩ ⟨it',cs',f'⟩ ⟨j,at_,inv⟩ run
    try dsimp only at at_ inv run ⊢
    unfold protect_loop0_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,_⟩ | ⟨i,r,rfl,hi,hr,at1⟩
    · cases same run
    have hr : s.relocs.val[j]? = some r := hr
    have left_ : s.relocs.val.length - it1.iter.i < s.relocs.val.length - it.iter.i := by
      have := (List.getElem?_eq_some_iff.mp hr).1
      rw [at_.1,at1.1]; simp only; omega
    try dsimp only at run
    peel run with o1 named
    rcases named_ok is named with ⟨rfl,no⟩ | ⟨yes,⟨rfl,zero⟩ | ⟨t,rfl,number⟩⟩
    · cases same run
      exact ⟨⟨j+1,at1,inv.more hr (.refl _) (fun q hq n => by rw [hr] at hq; cases hq; rw [no] at n; cases n) (.inr ⟨rfl,no⟩)⟩,left_⟩
    · cases same run
      exact ⟨⟨j+1,at1,inv.more hr (.refl _) (fun q hq _ nz => by rw [hr] at hq; cases hq; exact absurd zero nz) (.inl rfl)⟩,left_⟩
    dsimp only at run
    two run with o3 back open_
    obtain ⟨here,none_,put_⟩ := asked open_
    have only_ {cs' : List (alloc.vec.Vec Std.U64)} (all : ∀ c, cs'[t.val]? = some c → c.val ≠ [] → Clear arch (prior s.relocs.val j) (recordOf r)) : Safe arch s.relocs.val cs' j := by
      intro q hq _ _ c hc full
      rw [hr] at hq; cases hq
      rw [number,Nat.add_sub_cancel] at hc
      exact all c hc full
    have back_ : ∀ {c}, cs.val[t.val]? = some c → (back (some c)).val = cs.val := fun e => by
      rw [put_]
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp e
      exact List.set_getElem_self lt
    cases o3 with
    | none =>
      cases same run
      rw [none_]
      exact ⟨⟨j+1,at1,inv.more hr (.refl _) (only_ fun c hc => by rw [here] at hc; cases hc) (.inl rfl)⟩,left_⟩
    | some c =>
      try dsimp only at run
      peel run with b empty
      have empty : b = decide (c.val = []) := by
        rw [← same empty]; simp
      rcases tested run with ⟨yes,run⟩ | ⟨full,run⟩
      · cases same run
        try dsimp only
        rw [back_ here]
        refine ⟨⟨j+1,at1,inv.more hr (.refl _) (only_ fun c' hc full => ?_) (.inl rfl)⟩,left_⟩
        rw [here] at hc; cases hc
        rw [empty] at yes
        exact absurd (by simpa using yes) full
      · peel run with o4 get
        peel run with b1 told_
        rcases tested run with ⟨good,run⟩ | ⟨_,run⟩
        · cases same run
          try dsimp only
          rw [back_ here]
          subst good
          have clear := says_where_ok is told_
          rw [hi] at clear
          exact ⟨⟨j+1,at1,inv.more hr (.refl _) (only_ fun _ _ _ => clear) (.inl rfl)⟩,left_⟩
        · peel run with c2 clear
          cases same run
          have c2_ : c2.val = [] := by rw [← same clear]; simp
          try dsimp only
          rw [put_]
          have lt := (List.getElem?_eq_some_iff.mp here).1
          refine ⟨⟨j+1,at1,inv.more hr ⟨by simp,fun k x e => ?_⟩ (only_ fun c' hc full => ?_) (.inl rfl)⟩,left_⟩
          · rw [put lt] at e
            split at e
            · cases e; exact .inr c2_
            · exact .inl e
          · rw [put lt,ite_eq_left rfl] at hc
            cases hc; exact absurd c2_ full
  case stops =>
    rintro ⟨it,cs,f⟩ ⟨cs',f'⟩ ⟨j,at_,inv⟩ run
    try dsimp only at at_ inv run ⊢
    unfold protect_loop0_loop0.body at run
    two run with o it1 step
    rcases next_ok at_ step with ⟨rfl,past⟩ | ⟨i,r,rfl,hi,hr,at1⟩
    · cases same run
      have past : s.relocs.val.length ≤ j := past
      exact ⟨inv.less,fun i lt => inv.safe i (by omega),fun off i r lt => inv.plain off i r (by omega)⟩
    · exfalso
      try dsimp only at run
      peel run with o1 named
      cases o1 with
      | none => cases same run
      | some t =>
        cases t with
        | none => cases same run
        | some t =>
          dsimp only at run
          two run with o3 back open_
          cases o3 with
          | none => cases same run
          | some c =>
            try dsimp only at run
            peel run with b empty
            rcases tested run with ⟨_,run⟩ | ⟨_,run⟩
            · cases same run
            · peel run with o4 get
              peel run with b1 told_
              rcases tested run with ⟨good,run⟩ | ⟨_,run⟩
              · cases same run
              · peel run with c2 clear
                cases same run

/-- Whether the relocations of section `i` name a section. -/
def Flagged (arch : MachoLink.Arch) (old : List MachoSection) (i : Nat) (_ flag : Bool) : Prop :=
  ∀ s, old[i]? = some s → flag = false → ∀ r ∈ s.relocs.val, names arch (recordOf r) = false

/-- **What `protect` leaves.** -/
theorem protect_ok {cputype : Std.I32} {arch} (is : IsArch cputype arch) {d : Slice Std.U8} {old : Slice MachoSection} {cuts cuts' : Slice (alloc.vec.Vec Std.U64)} {flags : alloc.vec.Vec Bool}
    (h : protect cputype d old cuts = ok (flags,cuts')) : Shrunk cuts.val cuts'.val ∧ (∀ s ∈ old.val, ∀ i, Safe arch s.relocs.val cuts'.val i) ∧
      flags.val.length = old.val.length ∧ ∀ (i : Nat) (s : MachoSection) flag, old.val[i]? = some s → flags.val[i]? = some flag → flag = false → ∀ r ∈ s.relocs.val, names arch (recordOf r) = false := by
  unfold protect at h
  dsimp only at h
  peel h with flags0 fill
  have flags0_ := filled (by rfl) fill
  peel h with it0 start
  cases same start
  two h with it1 into start
  cases same start
  two h with cuts1 im all
  cases same h
  have long : flags0.val.length = old.val.length := by rw [flags0_]; simp
  unfold protect_loop0 at all
  have last := loop_ok (Inv := fun x => ∃ k, x.1 = ⟨old,k⟩ ∧ Shrunk cuts.val x.2.2.1.val ∧ (∀ i (s : MachoSection), i < k → old.val[i]? = some s → ∀ j, Safe arch s.relocs.val x.2.2.1.val j) ∧
      Walked (Flagged arch old.val) flags0.slice k x.2.2.2 x.2.1) (left := fun x => old.val.length - x.1.i)
    (Post := fun x => Shrunk cuts.val x.1.val ∧ (∀ s ∈ old.val, ∀ i, Safe arch s.relocs.val x.1.val i) ∧ Every (Flagged arch old.val) flags0.val x.2.slice.val) ?goes ?stops _ _
    ⟨0,rfl,.refl _,fun _ _ lt => by omega,.start _ _⟩ all
  · obtain ⟨less,safe,every⟩ := last
    refine ⟨less,safe,every.long.trans long,fun i s flag hs hf off => ?_⟩
    have lt : i < flags0.val.length := by rw [long]; exact (List.getElem?_eq_some_iff.mp hs).1
    exact every.each i _ _ (List.getElem?_eq_getElem lt) hf s hs off
  case goes =>
    rintro ⟨it,back,cs,im⟩ ⟨it',back',cs',im'⟩ ⟨k,at_,less,safe,walked⟩ run
    try dsimp only at at_ less safe walked run ⊢
    subst at_
    unfold protect_loop0.body at run
    two run with o it2 step
    rcases take_ok step with ⟨rfl,_⟩ | ⟨s,rfl,hs,rfl⟩
    · cases same run
    have hs : old.val[k]? = some s := hs
    have lt := (List.getElem?_eq_some_iff.mp hs).1
    try dsimp only at run
    three run with o1 it3 put_ step1
    rcases walked.next step1 with ⟨rfl,_,_⟩ | ⟨x,rfl,hx,_,more⟩
    · cases same run
    have x_ : x = false := by
      have m := List.mem_of_getElem? hx
      have m : x ∈ flags0.val := m
      rw [flags0_] at m
      exact (List.mem_replicate.mp m).2
    subst x_
    try dsimp only at run
    peel run with i start
    cases same start
    peel run with it4 start
    cases same start
    two run with cuts1 flag inner
    cases same run
    rw [deref_is] at inner
    have one := protect_inner is inner
    refine ⟨⟨k+1,rfl,less.trans one.less,fun i t le ht j => ?_,more flag fun t ht off r m => ?_⟩,by simp only; omega⟩
    · by_cases old_ : i < k
      · exact (safe i t old_ ht j).shrunk one.less
      · obtain rfl : i = k := by omega
        rw [hs] at ht; cases ht
        by_cases jt : j < s.relocs.val.length
        · exact one.safe j jt
        · intro r hr
          exact absurd (List.getElem?_eq_some_iff.mp hr).1 jt
    · rw [hs] at ht; cases ht
      obtain ⟨j,jt,rfl⟩ := List.mem_iff_getElem.mp m
      exact one.plain off j _ jt (List.getElem?_eq_getElem jt)
  case stops =>
    rintro ⟨it,back,cs,im⟩ ⟨cs',im'⟩ ⟨k,at_,less,safe,walked⟩ run
    try dsimp only at at_ less safe walked run ⊢
    subst at_
    unfold protect_loop0.body at run
    two run with o it2 step
    have finish {cs' : List (alloc.vec.Vec Std.U64)} (past : old.val.length ≤ k) (safe : ∀ i (s : MachoSection), i < k → old.val[i]? = some s → ∀ j, Safe arch s.relocs.val cs' j) :
        ∀ s ∈ old.val, ∀ i, Safe arch s.relocs.val cs' i := by
      intro s m
      obtain ⟨j,jt,rfl⟩ := List.mem_iff_getElem.mp m
      exact safe j _ (by omega) (List.getElem?_eq_getElem jt)
    rcases take_ok step with ⟨rfl,past⟩ | ⟨s,rfl,hs,rfl⟩
    · cases same run
      have past : old.val.length ≤ k := past
      exact ⟨less,finish past safe,walked.done (by show flags0.val.length ≤ k; omega)⟩
    · try dsimp only at run
      three run with o1 it3 put_ step1
      rcases walked.next step1 with ⟨rfl,past,all⟩ | ⟨x,rfl,hx,_,more⟩
      · cases same run
        have past : flags0.val.length ≤ k := past
        exact ⟨less,finish (by omega) safe,all⟩
      · exfalso
        try dsimp only at run
        peel run with i start
        peel run with it4 start
        two run with cuts1 flag inner
        cases same run

#print axioms protect_ok

end MachoCut
