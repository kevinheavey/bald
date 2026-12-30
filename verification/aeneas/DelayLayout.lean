import DelayArranged
import DelayTables
import TableCells

/-! The parts of delayed imports that are arranged one after another have room, and none overlaps another. -/
open Aeneas Aeneas.Std Result bald_pe_delay_import
open bald_pe_import (Needed)
open PeBytes (raw)
open PeLink.Tables (leBytes)
open PeParts TableCells DelayStore DelayCode DelayWrites DelayRead DelayTables
open DelayPlaces DelayArranged
namespace DelayLayout
set_option linter.unusedSimpArgs false

/-! ## Places that go up -/

private theorem grown {F : Nat → Nat} {a : Nat} (le : a ≤ F 0) (up : Monotone F) : Monotone fun i : Nat => match i with | 0 => a | i+1 => F i := by
  refine monotone_nat_of_le_succ fun i => ?_
  cases i with
  | zero => exact le
  | succ i => exact up (Nat.le_succ i)

theorem hint_cells : ∀ {ps : List Import} {a b : Nat}, Hinted a ps b → ∃ H : Nat → Nat, Monotone H ∧ H 0 = a ∧ H ps.length = b ∧
    ∀ (i : Nat) (p : Import), ps[i]? = some p → p.by_ordinal = false → p.hint_name_off.val = H i ∧ H i+p.name.bytes.val.length+3 ≤ H (i+1)
  | [], a, _, h => ⟨fun _ => a,monotone_const,rfl,h,by simp⟩
  | p :: ps, a, b, ⟨c,le,own,rest⟩ => by
    obtain ⟨H,up,start,stop,each⟩ := hint_cells rest
    refine ⟨_,grown (by rw [start]; exact le) up,rfl,stop,fun i q at_ no => ?_⟩
    cases i with
    | zero =>
      cases Option.some.inj at_
      have := own no
      exact ⟨this.1,by simpa [start] using this.2⟩
    | succ i => exact each i q (by simpa using at_) no

theorem string_cells : ∀ {ds : List Dll} {a b : Nat}, Strung a ds b → ∃ N : Nat → Nat, Monotone N ∧ N 0 = a ∧ N ds.length = b ∧
    ∀ (i : Nat) (d : Dll), ds[i]? = some d → d.name_off.val = N i ∧ N i+d.name.bytes.val.length+1 ≤ N (i+1)
  | [], a, _, h => ⟨fun _ => a,monotone_const,rfl,h,by simp⟩
  | d :: ds, a, b, ⟨at_,rest⟩ => by
    obtain ⟨N,up,start,stop,each⟩ := string_cells rest
    refine ⟨_,grown (by omega) up,rfl,stop,fun i e there => ?_⟩
    cases i with
    | zero => cases Option.some.inj there; exact ⟨at_,by simp [start]⟩
    | succ i => exact each i e (by simpa using there)

theorem thunk_cells {size : Nat} : ∀ {ps : List Import} {a b : Nat}, Coded size a ps b → ∃ T : Nat → Nat, Monotone T ∧ T 0 = a ∧ T ps.length = b ∧
    ∀ (i : Nat) (p : Import), ps[i]? = some p → T i ≤ p.thunk.val ∧ p.thunk.val+size ≤ T (i+1)
  | [], a, _, h => ⟨fun _ => a,monotone_const,rfl,h,by simp⟩
  | p :: ps, a, b, ⟨le,rest⟩ => by
    obtain ⟨T,up,start,stop,each⟩ := thunk_cells rest
    refine ⟨_,grown (by omega) up,rfl,stop,fun i q there => ?_⟩
    cases i with
    | zero => cases Option.some.inj there; exact ⟨le,by simp [start]⟩
    | succ i => exact each i q (by simpa using there)

theorem code_cells {machine : Machine} : ∀ {ds : List Dll} {a b : Nat}, Resolved machine a ds b → a ≤ b ∧ ∃ C : Nat → Nat, Monotone C ∧ C 0 = a ∧ C ds.length = b ∧
    ∀ (i : Nat) (d : Dll), ds[i]? = some d → Coded (thunkSize machine) (C i) d.imports.val d.resolver.val ∧ d.resolver.val+resolverSize machine = C (i+1)
  | [], a, _, h => ⟨Nat.le_of_eq h,fun _ => a,monotone_const,rfl,h,by simp⟩
  | d :: ds, a, b, ⟨own,rest⟩ => by
    obtain ⟨le,C,up,start,stop,each⟩ := code_cells rest
    obtain ⟨T,tup,t0,tn,_⟩ := thunk_cells own
    have := tup (Nat.zero_le d.imports.val.length)
    refine ⟨by omega,_,grown (by omega) up,rfl,stop,fun i e there => ?_⟩
    cases i with
    | zero => cases Option.some.inj there; exact ⟨own,start.symm⟩
    | succ i => exact each i e (by simpa using there)

/-! ## Code -/

private theorem thunk_length {machine : Machine} {b p s r : Nat} : (thunkBytes machine b p s r).length = thunkSize machine := by
  cases machine <;> simp [thunkBytes,thunkSize]

private theorem put {l x : List UInt8} {k n : Nat} (len : l.length = n) (inside : k+x.length ≤ n) : (DelayCode.set l k x).length = n := by
  rw [set_length (by rw [len]; exact inside)]; exact len

private theorem resolver_length {machine : Machine} {b p s r : Nat} : (resolverBytes machine b p s r).length = resolverSize machine := by
  have arm : (raw arm64.RESOLVER.val).length = 116 := by rw [PeBytes.raw_length]; simp
  have x64 : (raw x86.RESOLVER.val).length = 119 := by rw [PeBytes.raw_length]; simp
  have tail : (raw x86.TAIL_MERGE.val).length = 17 := by rw [PeBytes.raw_length]; simp
  cases machine <;> simp only [resolverBytes,resolverSize]
  · exact put (put tail (by simp)) (by simp)
  · exact put (put x64 (by simp)) (by simp)
  · exact put (put (put (put arm (by simp)) (by simp)) (by simp)) (by simp)

theorem code_laid {machine : Machine} {places : write.Places} {ds : List Dll} {n : Nat} (h : Resolved machine 0 ds n) :
    Laid n (ds.flatMap (codeParts machine places)) := by
  obtain ⟨_,C,up,start,stop,each⟩ := code_cells h
  have ⟨apart,inside⟩ := laid_flat (f := codeParts machine places) (xs := ds) up fun j d at_ => by
    obtain ⟨own,next⟩ := each j d at_
    obtain ⟨T,tup,t0,tn,thunks⟩ := thunk_cells own
    have ⟨one,two⟩ := laid_flat (f := thunkParts machine places d) (xs := d.imports.val.zipIdx) tup fun i q there => by
      obtain ⟨_,there⟩ := numbered there
      have := thunks i q.1 there
      simp only [thunkParts,List.pairwise_singleton,List.mem_singleton,forall_eq,DelayStore.at_,thunk_length,true_and]
      omega
    rw [List.length_zipIdx,t0,tn] at two
    unfold codeParts
    refine ⟨List.pairwise_cons.mpr ⟨fun p hp => ?_,one⟩,fun p hp => ?_⟩
    · have := two p hp
      unfold Clear
      simp only [DelayStore.at_,resolver_length]
      omega
    · have := tup (Nat.zero_le d.imports.val.length)
      rcases List.mem_cons.mp hp with rfl | hp
      · simp only [DelayStore.at_,resolver_length]; omega
      · have := two p hp; omega
  exact ⟨fun p hp => by have := inside p hp; omega,apart⟩

/-! ## Slots -/

theorem taken {gs : List Library} {w j : Nat} {g : Library} (at_ : gs[j]? = some g) : room w (gs.take (j+1)) = room w (gs.take j)+(g.2.val.length*w+8) := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at_
  rw [List.take_succ_eq_append_getElem lt,room_append,is]
  simp [room]

theorem room_up (gs : List Library) (w : Nat) : Monotone fun j => room w (gs.take j) := by
  refine monotone_nat_of_le_succ fun j => ?_
  cases at_ : gs[j]? with
  | some g => simp only [taken at_]; omega
  | none =>
    have := List.getElem?_eq_none_iff.mp at_
    simp only [List.take_of_length_le this,List.take_of_length_le (Nat.le_succ_of_le this),le_refl]

variable {machine : Machine} {gs : List Library} {t : Plan}

/-- The library that a row of the plan is for. -/
theorem origin (h : Arranged machine gs t) {k : Nat} {d : Dll} (at_ : t.dlls.val[k]? = some d) :
    ∃ g : Library, gs[k]? = some g ∧ DelayArranged.Placed machine t.directory_size.val gs.length gs k g d := by
  have lt : k < gs.length := h.count ▸ (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨e,there,fits⟩ := h.placed k _ (List.getElem?_eq_getElem lt)
  cases at_.symm.trans there
  exact ⟨_,List.getElem?_eq_getElem lt,fits⟩

theorem slots_laid (h : Arranged machine gs t) (places : write.Places) :
    Laid t.writable_size.val (t.dlls.val.flatMap fun d => d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val)) := by
  have ⟨apart,inside⟩ := laid_flat (f := fun d : Dll => d.imports.val.zipIdx.flatMap (stubParts machine places d.iat.val)) (xs := t.dlls.val)
      (C := fun j => 8*gs.length+room (width machine) (gs.take j)) (fun a b le => by have := room_up gs (width machine) le; dsimp only at this ⊢; omega) fun j d at_ => by
    obtain ⟨g,here,fits⟩ := origin h at_
    have ⟨one,two⟩ := laid_flat (f := stubParts machine places d.iat.val) (xs := d.imports.val.zipIdx) (C := fun k => d.iat.val+k*width machine)
        (fun a b le => Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) fun i q there => by
      obtain ⟨at',_⟩ := numbered there
      simp only [stubParts,List.pairwise_singleton,List.mem_singleton,forall_eq,DelayStore.at_,at',PeLink.Tables.leBytes_length,true_and,Nat.add_mul,Nat.one_mul]
      omega
    refine ⟨one,fun p hp => ?_⟩
    have := two p hp
    rw [List.length_zipIdx,← fits.imports.length_eq] at this
    rw [taken here]
    have := fits.iat
    omega
  refine ⟨fun p hp => ?_,apart⟩
  have := inside p hp
  rw [h.count,List.take_length] at this
  rw [h.writable]
  exact this.2

/-! ## Tables -/

/-- Where the parts of a library are: its row, its lookup table, its hints from `h` on, and its name. -/
structure Own (w : Nat) (d : Dll) (h : Nat → Nat) (hints last : Nat) : Prop where
  up : Monotone h
  row : d.descriptor.val+32 ≤ d.int.val
  table : d.int.val+(d.imports.val.length*w+8) ≤ h 0
  hints_end : h d.imports.val.length = hints
  label : hints ≤ d.name_off.val
  room : d.name_off.val+d.name.bytes.val.length+1 ≤ last
  each : ∀ (k : Nat) (p : Import), d.imports.val[k]? = some p → p.by_ordinal = false → p.hint_name_off.val = h k ∧ h k+p.name.bytes.val.length+3 ≤ h (k+1)

variable {places : write.Places} {d : Dll} {h : Nat → Nat} {hints last : Nat}

/-- What the table has for one import, and what stays zero. -/
private def importParts (machine : Machine) (places : write.Places) (d : Dll) (q : Import × Nat) : List Part := lookupParts machine places d q ++ blankName q.1

/-- The name of the library, and the zeros behind it and the lookup table. -/
private def endParts (machine : Machine) (d : Dll) : List Part :=
  DelayStore.at_ d.name_off.val (raw d.name.bytes.val) ::
    [zeros (d.name_off.val+d.name.bytes.val.length) 1,zeros (d.int.val+d.imports.val.length*width machine) (width machine)]

private def ownParts (machine : Machine) (places : write.Places) (d : Dll) : List Part :=
  rowParts places d ++ (d.imports.val.zipIdx.flatMap (importParts machine places d) ++ endParts machine d)

private theorem small_width : width machine ≤ 8 := by cases machine <;> simp [width]

private theorem import_in (own : Own (width machine) d h hints last) {k : Nat} {q : Import × Nat} (there : d.imports.val.zipIdx[k]? = some q) {p : Part}
    (mem : p ∈ importParts machine places d q) :
    (p.off = d.int.val+k*width machine ∧ p.bytes.length = width machine) ∨ h k ≤ p.off ∧ p.off+p.bytes.length ≤ h (k+1) := by
  obtain ⟨same_,there⟩ := numbered there
  unfold importParts lookupParts blankName at mem
  cases ord : q.1.by_ordinal with
  | true =>
    simp only [ord,ite_true,List.nil_append,List.append_nil,List.mem_singleton] at mem
    subst mem
    exact .inl (by simp [DelayStore.at_,same_])
  | false =>
    obtain ⟨at',room_⟩ := own.each k q.1 there ord
    simp only [ord,Bool.false_eq_true,ite_false,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with (rfl | rfl) | rfl | rfl
    · refine .inr ?_; simp only [DelayStore.at_,PeBytes.raw_length]; omega
    · exact .inl (by simp [DelayStore.at_,same_])
    · refine .inr ?_; simp only [zeros,List.length_replicate]; omega
    · refine .inr ?_; simp only [zeros,List.length_replicate]; omega

private theorem import_clear (own : Own (width machine) d h hints last) {k : Nat} {q : Import × Nat} (there : d.imports.val.zipIdx[k]? = some q) :
    (importParts machine places d q).Pairwise Clear := by
  obtain ⟨same_,there⟩ := numbered there
  have lt := (List.getElem?_eq_some_iff.mp there).1
  have top : k*width machine+width machine ≤ d.imports.val.length*width machine := by
    calc k*width machine+width machine = (k+1)*width machine := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ lt
  have low_ := own.up (Nat.zero_le k)
  have table := own.table
  unfold importParts lookupParts blankName
  cases ord : q.1.by_ordinal with
  | true => simp
  | false =>
    obtain ⟨at',room_⟩ := own.each k q.1 there ord
    simp only [Bool.false_eq_true,ite_false,List.singleton_append,List.cons_append,List.nil_append,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,
      forall_eq_or_imp,forall_eq,Clear,DelayStore.at_,zeros,PeBytes.raw_length,PeLink.Tables.leBytes_length,List.length_replicate,List.Pairwise.nil,and_true,
      false_implies,implies_true,same_]
    omega

private theorem row_in (none_ : d.unload = none) {p : Part} (mem : p ∈ rowParts places d) :
    d.descriptor.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.descriptor.val+32 := by
  simp only [rowParts,none_,List.append_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp only [DelayStore.at_,PeLink.Tables.leBytes_length] <;> omega

private theorem end_in (own : Own (width machine) d h hints last) {p : Part} (mem : p ∈ endParts machine d) :
    (d.name_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ last) ∨ (p.off = d.int.val+d.imports.val.length*width machine ∧ p.bytes.length = width machine) := by
  have := own.room
  simp only [endParts,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · refine .inl ?_; simp only [DelayStore.at_,PeBytes.raw_length]; omega
  · refine .inl ?_; simp only [zeros,List.length_replicate]; omega
  · exact .inr (by simp [zeros])

private theorem own_clear (own : Own (width machine) d h hints last) (none_ : d.unload = none) : (ownParts machine places d).Pairwise Clear ∧
    ∀ p ∈ ownParts machine places d, (d.descriptor.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.descriptor.val+32) ∨
      (d.int.val ≤ p.off ∧ p.off+p.bytes.length ≤ d.int.val+(d.imports.val.length*width machine+8)) ∨
      (h 0 ≤ p.off ∧ p.off+p.bytes.length ≤ hints) ∨ (d.name_off.val ≤ p.off ∧ p.off+p.bytes.length ≤ last) := by
  have row := own.row
  have table := own.table
  have label := own.label
  have narrow := small_width (machine := machine)
  have top {k : Nat} {q} (there : d.imports.val.zipIdx[k]? = some q) :
      k < d.imports.val.length ∧ k*width machine+width machine ≤ d.imports.val.length*width machine ∧ h 0 ≤ h k ∧ h (k+1) ≤ hints := by
    have lt : k < d.imports.val.length := by simpa using (List.getElem?_eq_some_iff.mp there).1
    refine ⟨lt,?_,own.up (Nat.zero_le k),own.hints_end ▸ own.up lt⟩
    calc k*width machine+width machine = (k+1)*width machine := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ lt
  have all : h 0 ≤ hints := own.hints_end ▸ own.up (Nat.zero_le _)
  constructor
  · unfold ownParts
    refine List.pairwise_append.mpr ⟨?_,List.pairwise_append.mpr ⟨?_,?_,?_⟩,?_⟩
    · simp [rowParts,none_,Clear,DelayStore.at_]
    · refine List.pairwise_flatMap.mpr ⟨fun q mem => ?_,?_⟩
      · obtain ⟨k,there⟩ := List.mem_iff_getElem?.mp mem
        exact import_clear own there
      · rw [List.pairwise_iff_getElem]
        intro i j hi hj lt x mx y my
        have a := top (List.getElem?_eq_getElem hi)
        have b := top (List.getElem?_eq_getElem hj)
        have f : i*width machine+width machine ≤ j*width machine := by
          calc i*width machine+width machine = (i+1)*width machine := by ring
            _ ≤ _ := Nat.mul_le_mul_right _ lt
        have g : h (i+1) ≤ h j := own.up lt
        unfold Clear
        rcases import_in own (List.getElem?_eq_getElem hi) mx with u | u <;> rcases import_in own (List.getElem?_eq_getElem hj) my with v | v <;> omega
    · simp only [endParts,List.pairwise_cons,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Clear,DelayStore.at_,zeros,PeBytes.raw_length,
        List.length_replicate,List.Pairwise.nil,and_true,false_implies,implies_true]
      omega
    · intro x mx y my
      obtain ⟨q,mq,mx⟩ := List.mem_flatMap.mp mx
      obtain ⟨k,there⟩ := List.mem_iff_getElem?.mp mq
      have a := top there
      unfold Clear
      rcases import_in own there mx with u | u <;> rcases end_in own my with v | v <;> omega
    · intro x mx y my
      have r := row_in none_ mx
      unfold Clear
      rcases List.mem_append.mp my with my | my
      · obtain ⟨q,mq,my⟩ := List.mem_flatMap.mp my
        obtain ⟨k,there⟩ := List.mem_iff_getElem?.mp mq
        have a := top there
        rcases import_in own there my with v | v <;> omega
      · rcases end_in own my with v | v <;> omega
  · intro p mem
    unfold ownParts at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact .inl (row_in none_ mem)
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨q,mq,mem⟩ := List.mem_flatMap.mp mem
      obtain ⟨k,there⟩ := List.mem_iff_getElem?.mp mq
      have a := top there
      rcases import_in own there mem with v | v <;> omega
    · rcases end_in own mem with v | v <;> omega

/-- The parts of a library in the order that their writers have. -/
private theorem reordered (none_ : d.unload = none) : (tableParts machine places d ++ blankLibrary machine d).Perm (ownParts machine places d) := by
  have names : d.imports.val.flatMap blankName = d.imports.val.zipIdx.flatMap fun q => blankName q.1 := (over _ _ _).symm
  have one : (d.imports.val.zipIdx.flatMap (lookupParts machine places d) ++ d.imports.val.flatMap blankName).Perm
      (d.imports.val.zipIdx.flatMap (importParts machine places d)) := by
    rw [names]
    exact List.flatMap_append_perm _ _ _
  have unload_ : unloadParts machine places d = [] := by simp [unloadParts,none_]
  unfold tableParts blankLibrary ownParts endParts
  rw [unload_,List.append_nil,List.append_assoc]
  refine List.Perm.append_left _ ?_
  generalize d.imports.val.zipIdx.flatMap (lookupParts machine places d) = xs at one ⊢
  generalize d.imports.val.flatMap blankName = ys at one ⊢
  generalize d.imports.val.zipIdx.flatMap (importParts machine places d) = zs at one ⊢
  generalize DelayStore.at_ d.name_off.val (raw d.name.bytes.val) = a
  generalize ([zeros (d.name_off.val+d.name.bytes.val.length) 1,zeros (d.int.val+d.imports.val.length*width machine) (width machine)] : List Part) = bs
  refine List.Perm.trans ?_ (one.append_right _)
  simp only [List.cons_append,List.append_assoc]
  exact List.perm_middle.symm.trans (List.Perm.append_left xs (List.perm_append_comm (l₁ := a :: bs)))

/-- The imports of the libraries before number `j`. -/
private def before (ds : List Dll) (j : Nat) : Nat := ((ds.take j).flatMap fun d => d.imports.val).length

private theorem before_up (ds : List Dll) : Monotone (before ds) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold before
  rw [List.take_add_one,List.flatMap_append,List.length_append]
  omega

private theorem before_next {ds : List Dll} {j : Nat} {d : Dll} (at' : ds[j]? = some d) : before ds (j+1) = before ds j+d.imports.val.length := by
  unfold before
  rw [List.take_add_one,at',List.flatMap_append,List.length_append]
  simp

private theorem import_at {ds : List Dll} {j k : Nat} {d : Dll} {p : Import} (at' : ds[j]? = some d) (there : d.imports.val[k]? = some p) :
    (ds.flatMap fun d => d.imports.val)[before ds j+k]? = some p := by
  obtain ⟨lt,is⟩ := List.getElem?_eq_some_iff.mp at'
  have parts : ds = ds.take j ++ d :: ds.drop (j+1) := by rw [← is,← List.drop_eq_getElem_cons lt,List.take_append_drop]
  generalize is_ : before ds j+k = n
  unfold before at is_
  conv => lhs; rw [parts]
  rw [List.flatMap_append,List.getElem?_append_right (by omega),List.flatMap_cons]
  have : n-((ds.take j).flatMap fun d => d.imports.val).length = k := by omega
  rw [this,List.getElem?_append_left (List.getElem?_eq_some_iff.mp there).1]
  exact there

theorem tables_laid (h : Arranged machine gs t) (some_ : gs.length ≠ 0) (places : write.Places) :
    Laid t.size.val (t.dlls.val.flatMap (tableParts machine places) ++ blank machine t.dlls.val) := by
  obtain ⟨second,hinted,strung⟩ := h.texts
  obtain ⟨H,hup,h0,hn,heach⟩ := hint_cells hinted
  obtain ⟨N,nup,n0,nn,neach⟩ := string_cells strung
  have count := h.count
  have dir := h.directory
  rw [ite_eq_right some_] at dir
  have whole : room (width machine) (gs.take gs.length) = room (width machine) gs := by rw [List.take_length]
  have total : before t.dlls.val t.dlls.val.length = (t.dlls.val.flatMap fun d => d.imports.val).length := by unfold before; rw [List.take_length]
  have start : before t.dlls.val 0 = 0 := by simp [before]
  -- Nothing is in the third column.
  have cells : Cells (fun j => 32*j) (fun j => t.directory_size.val+room (width machine) (gs.take j)) (fun _ => t.directory_size.val+room (width machine) gs)
      (fun j => H (before t.dlls.val j)) N gs.length t.size.val := by
    refine ⟨fun a b le => by omega,fun a b le => by have := room_up gs (width machine) le; dsimp only at this ⊢; omega,
      fun a b le => Nat.le_refl _,fun a b le => hup (before_up _ le),nup,?_,?_,?_,?_,?_⟩
    · omega
    · rw [whole]; exact .inl (Nat.le_refl _)
    · rw [start,h0,whole]; exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    · rw [← count,total,hn,n0]
    · rw [← count,nn]
  have owns {j : Nat} {d : Dll} (at' : t.dlls.val[j]? = some d) : Own (width machine) d (fun k => H (before t.dlls.val j+k)) (H (before t.dlls.val (j+1))) (N (j+1)) ∧
      d.descriptor.val = 32*j ∧ d.int.val = t.directory_size.val+room (width machine) (gs.take j) ∧ d.name_off.val = N j ∧ d.unload = none ∧
      room (width machine) (gs.take (j+1)) = room (width machine) (gs.take j)+(d.imports.val.length*width machine+8) := by
    obtain ⟨g,here,fits⟩ := origin h at'
    have lt := (List.getElem?_eq_some_iff.mp here).1
    have names_ := neach j d at'
    have len := fits.imports.length_eq
    have next := taken (w := width machine) here
    rw [len] at next
    have up := room_up gs (width machine) (show j+1 ≤ gs.length from lt)
    dsimp only at up
    rw [whole] at up
    refine ⟨⟨fun a b le => hup (by omega),?_,?_,by rw [before_next at'],?_,?_,fun k p there ord => ?_⟩,fits.row,fits.int,names_.1,fits.unload,next⟩
    · rw [fits.row,fits.int]; omega
    · rw [fits.int]
      have := hup (Nat.zero_le (before t.dlls.val j+0))
      omega
    · have a := hup (before_up t.dlls.val (show j+1 ≤ t.dlls.val.length by omega))
      have b := nup (Nat.zero_le j)
      rw [total,hn] at a
      omega
    · omega
    · exact heach _ p (import_at at' there) ord
  have order : (t.dlls.val.flatMap (tableParts machine places) ++ blank machine t.dlls.val).Perm
      (zeros (32*gs.length) 32 :: t.dlls.val.flatMap (ownParts machine places)) := by
    unfold blank
    rw [count]
    refine List.perm_middle.trans (List.Perm.cons _ ?_)
    refine (List.flatMap_append_perm _ _ _).trans ?_
    refine List.Perm.flatMap_left _ fun d mem => ?_
    obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp mem
    exact reordered (owns at').2.2.2.2.1
  have cell {j : Nat} {d : Dll} (at' : t.dlls.val[j]? = some d) {p : Part} (mem : p ∈ ownParts machine places d) :
      Inside (fun j => 32*j) (fun j => t.directory_size.val+room (width machine) (gs.take j)) (fun _ => t.directory_size.val+room (width machine) gs)
        (fun j => H (before t.dlls.val j)) N j p := by
    obtain ⟨own,row,int,name_,none_,next⟩ := owns at'
    have := own.room
    have label := own.label
    unfold Inside
    rcases (own_clear own none_).2 p mem with v | v | v | v
    · exact .inl (by dsimp only; omega)
    · exact .inr (.inl (by dsimp only; omega))
    · exact .inr (.inr (.inr (.inl v)))
    · exact .inr (.inr (.inr (.inr (by omega))))
  have first := cells.first
  have last_ := cells.last
  have second_ := cells.second
  have third := cells.third
  have fourth := cells.fourth
  have inside : ∀ p ∈ t.dlls.val.flatMap (ownParts machine places), p.off+p.bytes.length ≤ t.size.val ∧
      (p.off+p.bytes.length ≤ 32*gs.length ∨ 32*(gs.length+1) ≤ p.off) := by
    intro p mem
    obtain ⟨d,md,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp md
    have lt : j < gs.length := count ▸ (List.getElem?_eq_some_iff.mp at').1
    have i0 := cells.lookups (Nat.zero_le j)
    have i1 := cells.lookups (show j+1 ≤ gs.length from lt)
    have h0' := cells.hints (Nat.zero_le j)
    have h1 := cells.hints (show j+1 ≤ gs.length from lt)
    have h2 := cells.hints (Nat.zero_le gs.length)
    have n0' := cells.names (Nat.zero_le j)
    have n1 := cells.names (show j+1 ≤ gs.length from lt)
    have n2 := cells.names (Nat.zero_le gs.length)
    have i2 := cells.lookups (Nat.zero_le gs.length)
    rcases cell at' mem with v | v | v | v | v <;> (try dsimp only at v) <;> omega
  have apart : (zeros (32*gs.length) 32 :: t.dlls.val.flatMap (ownParts machine places)).Pairwise Clear := by
    refine List.pairwise_cons.mpr ⟨fun p mem => ?_,List.pairwise_flatMap.mpr ⟨fun d md => ?_,?_⟩⟩
    · have := (inside p mem).2
      unfold Clear
      simp only [zeros,List.length_replicate]
      omega
    · obtain ⟨j,at'⟩ := List.mem_iff_getElem?.mp md
      exact (own_clear (owns at').1 (owns at').2.2.2.2.1).1
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj lt p hp q hq
      exact Inside.clear cells (cell (List.getElem?_eq_getElem hi) hp) (cell (List.getElem?_eq_getElem hj) hq) lt (count ▸ hj)
  refine ⟨fun p mem => ?_,(laid_perm order).mpr apart⟩
  rcases List.mem_cons.mp (order.mem_iff.mp mem) with rfl | mem
  · have i2 := cells.lookups (Nat.zero_le gs.length)
    have h2 := cells.hints (Nat.zero_le gs.length)
    have n2 := cells.names (Nat.zero_le gs.length)
    simp only [zeros,List.length_replicate]
    omega
  · exact (inside p mem).1

#print axioms tables_laid
#print axioms code_laid
#print axioms slots_laid
end DelayLayout
