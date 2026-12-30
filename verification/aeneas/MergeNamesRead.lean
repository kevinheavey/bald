import MergeNameRows
import MergeBucket

/-! `merge_names`: every merge input has the row of its output name. The rows count all fragments and bytes of the inputs that represent others. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_names
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_dedup (at_slice set_slice next_range)
variable {σ : Type} [Foreign σ] [ForeignCalls σ]

theorem same_value {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-- The section that an input number names. -/
def placeOf (id : bald_layout_bin_merge_core.MergeInputId) : Nat := id.inner.val.val - 1

theorem index_placeOf (id : bald_layout_bin_merge_core.MergeInputId) : Gives (bald_layout_bin_merge_core.MergeInputId.index id) fun i => i.val = placeOf id := by
  unfold bald_layout_bin_merge_core.MergeInputId.index
  have some_ := id.inner.property
  obtain ⟨z,run,wraps,sub⟩ := Straight.minus32 id.inner.val 1#u32 (by scalar_tac)
  simp only [core.num.nonzero.NonZero.get,lift,bind_ok,run,wraps]
  refine Gives.ret ?_
  rw [UScalar.cast_val_eq,sub]
  exact Nat.mod_eq_of_lt (by have := id.inner.val.hBounds; scalar_tac)

/-- The fragments of an input that represents itself. The others are counted with their representative. -/
def ownOf (self : NameInputs) (si : Nat) : Option Std.Usize :=
  match self.representatives.val[si]?, self.fragments.val[si]? with
  | some r, some f => if placeOf r = si then some f else none
  | _, _ => none

/-- These are the headers of the inputs from `first` on. -/
def Reads (self : NameInputs) (first : Nat) (hs : List Header) : Prop := ∀ (j : Nat) (h : Header), hs[j]? = some h →
  ∃ s, self.merge_inputs.val[first+j]? = some s ∧ read_header self.storage self.files s self.naming = ok (.Ok h)

def tally (count : Nat → Header → Nat) (first : Nat) : List Header → Nat
  | [] => 0
  | h :: hs => count first h + tally count (first+1) hs

theorem tally_append (count : Nat → Header → Nat) : ∀ (a b : List Header) (first : Nat), tally count first (a ++ b) = tally count first a + tally count (first+a.length) b
  | [], b, first => by simp [tally]
  | h :: a, b, first => by simp only [List.cons_append,tally,tally_append count a b,List.length_cons]; rw [show first+1+a.length = first+(a.length+1) by omega]; omega

def fragsOf (self : NameInputs) (si : Nat) (_ : Header) : Nat := ((ownOf self si).map (·.val)).getD 0
def bytesOf (self : NameInputs) (si : Nat) (h : Header) : Nat := ((ownOf self si).map fun _ => h.size.val).getD 0

def keyOfH (h : Header) : Key := (h.meta.mbind,h.name)

/-- Each input has the number of a row with its name, whose alignment is at least as large. -/
def Located (hs : List Header) (numbers : List Nat) (rows : List Row) : Prop := ∀ (j : Nat) (h : Header), hs[j]? = some h →
  ∃ l a m, numbers[j]? = some l ∧ rows[l]? = some (keyOfH h,a,m) ∧ traitOfH h ≤ a

/-- The counts fit, for all headers that can be read. -/
def Room (self : NameInputs) (first count : Nat) : Prop := ∀ hs, hs.length ≤ count → Reads self first hs →
  tally (fragsOf self) first hs ≤ Std.Usize.max ∧ tally (bytesOf self) first hs < 2^64

/-- What a chunk knows after its headers `hs`. -/
structure Read (inp : NameInputs) (first : Nat) (hs : List Header) (c : ChunkNames) (numbers : List Nat) : Prop where
  reads : Reads inp first hs
  index : Indexed c.index_of (c.stats.val.map keyOf)
  located : Located hs numbers (c.stats.val.map fragRow)
  every : ∀ P : Key → Nat → Prop, (∀ h ∈ hs, P (keyOfH h) 1 ∧ P (keyOfH h) h.align.val) → Every P (c.stats.val.map fragRow)
  frags : total (c.stats.val.map fragRow) = tally (fragsOf inp) first hs
  bytes : total (c.stats.val.map byteRow) = tally (bytesOf inp) first hs
  few : c.stats.val.length ≤ hs.length

theorem put_next {α β : Type} {f : β → α} {hs : List β} {old : List α} {k : Nat} (at_ : k = hs.length) (lt : k < old.length) (h : β) :
    (hs.map f ++ old.drop k).set k (f h) = (hs ++ [h]).map f ++ old.drop (k+1) := by
  subst at_
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self,List.drop_eq_getElem_cons lt,List.set_cons_zero]
  simp

theorem Located.grows {hs : List Header} {numbers numbers' : List Nat} {rows rows' : List Row} (old : Located hs numbers rows)
    (same : ∀ j < hs.length, numbers'[j]? = numbers[j]?)
    (keeps : ∀ (j : Nat) (k : Key) (a : Trait) (m : Nat), rows[j]? = some (k,a,m) → ∃ a' m', rows'[j]? = some (k,a',m') ∧ a ≤ a') : Located hs numbers' rows' := by
  intro j h at_
  obtain ⟨l,a,m,h1,h2,h3⟩ := old j h at_
  obtain ⟨a',m',h4,h5⟩ := keeps l _ a m h2
  exact ⟨l,a',m',by rw [same j (List.getElem?_eq_some_iff.mp at_).1]; exact h1,h4,h3.trans h5⟩

theorem Located.more {hs : List Header} {numbers : List Nat} {rows : List Row} (old : Located hs numbers rows) {h : Header} {l m : Nat} {a : Trait}
    (new : numbers[hs.length]? = some l) (row : rows[l]? = some (keyOfH h,a,m)) (le : traitOfH h ≤ a) : Located (hs ++ [h]) numbers rows := by
  intro j x at_
  by_cases lt : j < hs.length
  · rw [List.getElem?_append_left lt] at at_; exact old j x at_
  · have eq : j = hs.length := by have := (List.getElem?_eq_some_iff.mp at_).1; simp at this; omega
    subst eq
    simp at at_
    subst at_
    exact ⟨l,a,m,new,row,le⟩

theorem Reads.more {self : NameInputs} {first : Nat} {hs : List Header} (old : Reads self first hs) {h : Header} {s}
    (at_ : self.merge_inputs.val[first+hs.length]? = some s) (ran : read_header self.storage self.files s self.naming = ok (.Ok h)) : Reads self first (hs ++ [h]) := by
  intro j x here
  by_cases lt : j < hs.length
  · rw [List.getElem?_append_left lt] at here; exact old j x here
  · have eq : j = hs.length := by have := (List.getElem?_eq_some_iff.mp here).1; simp at this; omega
    subst eq
    simp at here
    subst here
    exact ⟨s,at_,ran⟩

/-- The state of the loop over a chunk after its headers `hs`. -/
def ChunkState (self : NameInputs) (first : Nat) (aligns : List Std.U64) (data : List (Slice Std.U8))
    (x : (Slice Std.U64) × (Slice (Slice Std.U8)) × (Slice Std.U32) × ChunkNames × (core.ops.range.Range Std.Usize)) (hs : List Header) : Prop :=
  hs.length ≤ aligns.length ∧ x.2.2.2.2.start.val = hs.length ∧ x.2.2.2.2.end.val = aligns.length ∧
    x.1.val = hs.map (·.align) ++ aligns.drop hs.length ∧ x.2.1.val = hs.map (·.data) ++ data.drop hs.length ∧ x.2.2.1.val.length = aligns.length ∧
    Read self first hs x.2.2.2.1 (x.2.2.1.val.map (·.val))

/-- What the loop over a chunk gives. -/
def ChunkEnd (self : NameInputs) (first n : Nat) (r : (core.result.Result Unit anyhow.Error) × (Slice Std.U64) × (Slice (Slice Std.U8)) × (Slice Std.U32) × (alloc.vec.Vec NameStats) ×
    (std.collections.hash.map.HashMap (Std.U32 × (Slice Std.U8)) Std.Usize)) : Prop :=
  r.2.2.1.val.length = n ∧ r.2.1.val.length = n ∧ r.2.2.2.1.val.length = n ∧ ∀ u, r.1 = .Ok u → ∃ hs : List Header, hs.length = n ∧ r.2.2.1.val = hs.map (·.data) ∧
    r.2.1.val = hs.map (·.align) ∧ Read self first hs ⟨r.2.2.2.2.1,r.2.2.2.2.2⟩ (r.2.2.2.1.val.map (·.val))

theorem chunk_step (self : NameInputs) (first : Std.Usize) (aligns : Slice Std.U64) (data : Slice (Slice Std.U8))
    (one : data.val.length = aligns.val.length) (small : first.val + aligns.val.length < 2^32) (room : Room self first.val aligns.val.length) :
    ∀ x, (∃ hs, ChunkState self first.val aligns.val data.val x hs) →
      Gives (NameInputs.read_chunk_loop.body self.storage self.files self.merge_inputs self.naming self.representatives self.fragments first x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) fun r =>
        match r with | cont y => ∃ hs, ChunkState self first.val aligns.val data.val y hs | done r => ChunkEnd self first.val aligns.val.length r := by
  have wide : 2^32 - 1 ≤ Std.Usize.max := by scalar_tac
  rintro ⟨aligns1,data1,locals1,found,range⟩ ⟨hs,within,at_,stop,h1,h2,h3,known⟩
  dsimp only at at_ stop h1 h2 h3 known ⊢
  unfold NameInputs.read_chunk_loop.body
  dsimp only
  have long1 : aligns1.val.length = aligns.val.length := by rw [h1]; simp; omega
  have long2 : data1.val.length = aligns.val.length := by rw [h2]; simp; omega
  refine Gives.step fun x next => ?_
  obtain ⟨over,go⟩ := next_range x next
  obtain ⟨o,range1⟩ := x
  dsimp only at over go
  cases o with
  | none =>
    have all : hs.length = aligns.val.length := by have := over rfl; omega
    refine Gives.ret (show ChunkEnd .. from ⟨long2,long1,h3,fun u _ => ⟨hs,all,?_,?_,known⟩⟩)
    · dsimp only; rw [h2,List.drop_eq_nil_of_le (by omega)]; simp
    · dsimp only; rw [h1,List.drop_eq_nil_of_le (by omega)]; simp
  | some k =>
    obtain ⟨rfl,lt,next_,same⟩ := go _ rfl
    obtain ⟨si',run,wraps,sum⟩ := Straight.plusSize first range.start (by omega)
    refine Gives.step fun si si_ => ?_
    obtain rfl : si = si' := by
      first
        | exact same_value (si_.symm.trans run)
        | exact (same_value si_).symm.trans wraps
    refine Gives.step fun s s_ => Gives.step fun res res_ => ?_
    have s_ := at_slice s s_
    cases res with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok,core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
      refine Gives.step fun r1 r1_ => Gives.ret (show ChunkEnd .. from ⟨long2,long1,h3,fun u no => ?_⟩)
      obtain ⟨v,_,r1_⟩ := bound r1_
      have := same_value r1_
      dsimp only at no
      rw [← this] at no; cases no
    | Ok h =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch,bind_ok]
      refine Gives.step fun id id_ => Gives.step fun i i_ => Gives.step fun own own_ => Gives.step fun aligns2 set1 => Gives.step fun data2 set2 =>
        Gives.step fun added add => Gives.step fun num num_ => Gives.step fun locals2 set3 => Gives.ret ?_
      have id_ := at_slice id id_
      have i_ := index_placeOf id i i_
      have here : si.val = first.val + hs.length := by omega
      have own_ : own = ownOf self si.val := by
        unfold ownOf
        rw [id_]
        split at own_
        · rename_i eq
          obtain ⟨f,f_,own_⟩ := bound own_
          have f_ := at_slice f f_
          rw [f_]
          dsimp only
          rw [ite_eq_left (by rw [← i_,eq])]
          exact (same_value own_).symm
        · rename_i ne
          have none_ := (same_value own_).symm
          have ne : placeOf id ≠ si.val := fun e => ne (UScalar.eq_of_val_eq (i_.trans e))
          rw [none_]
          split
          · rename_i r f one _
            cases one
            rw [ite_eq_right ne]
          · rfl
      have reads := known.reads.more (h := h) (by rw [← here]; exact s_) res_
      obtain ⟨roomF,roomB⟩ := room (hs ++ [h]) (by simp; omega) reads
      rw [tally_append] at roomF roomB
      have f1 : tally (fragsOf self) (first.val + hs.length) [h] = (own.map (·.val)).getD 0 := by simp [tally,fragsOf,own_,here]
      have b1 : tally (bytesOf self) (first.val + hs.length) [h] = (own.map fun _ => h.size.val).getD 0 := by simp [tally,bytesOf,own_,here]
      have made := chunk_add found h own known.index (by rw [known.frags,← f1]; exact roomF) (by rw [known.bytes,← b1]; exact roomB) added add
      obtain ⟨slot,found1⟩ := added
      obtain ⟨index,addF,addB⟩ := made
      dsimp only at index addF addB set3 ⊢
      have few := known.few
      have long := addF.long
      simp only [List.length_map] at long
      obtain ⟨al,m,row,le⟩ := addF.here
      have slot_ := (List.getElem?_eq_some_iff.mp row).1
      rw [List.length_map] at slot_
      have cast : num.val = slot.val := by rw [← same_value num_,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (show slot.val < 2^32 by omega)
      have set1 := (set_slice _ set1).2
      have set2 := (set_slice data2 (by unfold store at set2; exact set2)).2
      have set3 := (set_slice _ set3).2
      rw [at_] at set1 set2 set3
      refine ⟨hs ++ [h],by simp; omega,by simp; omega,by rw [same]; exact stop,?_,?_,by rw [set3]; simpa using h3,⟨reads,index,?_,?_,?_,?_,?_⟩⟩
      · rw [set1,h1,put_next (f := (·.align)) rfl (by omega) h]; simp
      · rw [set2,h2,put_next (f := (·.data)) rfl (by omega) h]; simp
      · rw [set3,List.map_set,cast]
        refine Located.more (l := slot.val) (a := al) (m := m) (known.located.grows (fun j lt => List.getElem?_set_ne (by omega)) addF.keeps) ?_ row le
        exact List.getElem?_set_self (by rw [List.length_map]; omega)
      · exact fun P all => addF.every P (all h (by simp)).1 (all h (by simp)).2 (known.every P fun x mx => all x (by simp [mx]))
      · rw [tally_append,f1,← known.frags]; exact addF.total
      · rw [tally_append,b1,← known.bytes]; exact addB.total
      · simp; omega

theorem read_chunk_sound (self : NameInputs) (first : Std.Usize) (aligns : Slice Std.U64) (data : Slice (Slice Std.U8)) (locals : Slice Std.U32)
    (one : data.val.length = aligns.val.length) (two : locals.val.length = aligns.val.length) (small : first.val + aligns.val.length < 2^32) (room : Room self first.val aligns.val.length) :
    Gives (self.read_chunk first aligns data locals ⟨alloc.vec.Vec.new _,⟨[]⟩⟩) fun r => r.2.1.val.length = aligns.val.length ∧ r.2.2.2.1.val.length = aligns.val.length ∧
      r.2.2.2.2.val.length = aligns.val.length ∧ ∀ u, r.1 = .Ok u → ∃ hs, hs.length = aligns.val.length ∧ r.2.1.val = hs.map (·.data) ∧ r.2.2.2.1.val = hs.map (·.align) ∧
        Read self first.val hs r.2.2.1 (r.2.2.2.2.val.map (·.val)) := by
  unfold NameInputs.read_chunk
  refine Gives.step fun r loop => ?_
  unfold NameInputs.read_chunk_loop at loop
  refine Gives.loops (post := ChunkEnd self first.val aligns.val.length) (fun x => ∃ hs, ChunkState self first.val aligns.val data.val x hs)
    (by 
      rintro ⟨a,b,c,d,e⟩ h r ran
      have := chunk_step self first aligns data one small room ⟨a,b,c,d,e⟩ h r ran
      cases r <;> exact this) ⟨[],Nat.zero_le _,rfl,by simp,by simp,by simp,two,⟨fun j h at_ => by simp at at_,by simpa [alloc.vec.Vec.new] using indexed_empty,fun j h at_ => by simp at at_,
      fun _ _ r mr => by simp [alloc.vec.Vec.new] at mr,by simp [total,tally,alloc.vec.Vec.new],by simp [total,tally,alloc.vec.Vec.new],by simp [alloc.vec.Vec.new]⟩⟩ r loop |> fun h => Gives.ret h

/-! ## All chunks -/

/-- Each input has the number of a row of its chunk. -/
def Spread (hs : List Header) (numbers : List Nat) (chunks : List (alloc.vec.Vec NameStats)) : Prop := ∀ (j : Nat) (h : Header), hs[j]? = some h →
  ∃ c l a m, chunks[j / 1024]? = some c ∧ numbers[j]? = some l ∧ (c.val.map fragRow)[l]? = some (keyOfH h,a,m) ∧ traitOfH h ≤ a

def grand (row : NameStats → Row) (chunks : List (alloc.vec.Vec NameStats)) : Nat := (chunks.map fun c => total (c.val.map row)).sum

/-- What all chunks know together. -/
structure ReadAll (inp : NameInputs) (first : Nat) (hs : List Header) (data : List (Slice Std.U8)) (aligns : List Std.U64) (numbers : List Nat)
    (chunks : List (alloc.vec.Vec NameStats)) : Prop where
  reads : Reads inp first hs
  data_ : data = hs.map (·.data)
  aligns_ : aligns = hs.map (·.align)
  long : numbers.length = hs.length
  spread : Spread hs numbers chunks
  every : ∀ P : Key → Nat → Prop, (∀ h ∈ hs, P (keyOfH h) 1 ∧ P (keyOfH h) h.align.val) → ∀ c ∈ chunks, Every P (c.val.map fragRow)
  frags : grand fragRow chunks = tally (fragsOf inp) first hs
  bytes : grand byteRow chunks = tally (bytesOf inp) first hs
  few : (chunks.map (·.val.length)).sum ≤ hs.length

theorem whole_same {T : Type} {l : List T} : Gives (NameInputs.read_all.whole l) fun s => s.val = l := by
  intro s ran
  unfold NameInputs.read_all.whole at ran
  split at ran
  · rw [← same_value ran]; simp
  · simp at ran

theorem part_cut {T : Type} {l : List T} : Gives (NameInputs.read_all.part l) fun s => s.1.val = l.take 1024 ∧ s.2 = l.drop 1024 := by
  intro s ran
  have size : NAME_CHUNK.val = 1024 := by unfold NAME_CHUNK; rfl
  unfold NameInputs.read_all.part at ran
  split at ran
  · rw [← same_value ran]; simp [size]
  · simp at ran

theorem read_all_empty (self : NameInputs) (first : Nat) {data aligns numbers} (none_ : aligns = ([] : List Std.U64)) (one : data = ([] : List (Slice Std.U8))) (two : numbers = ([] : List Nat)) :
    ReadAll self first [] data aligns numbers [] := by
  subst none_ one two
  exact ⟨fun j h at_ => by simp at at_,rfl,rfl,rfl,fun j h at_ => by simp at at_,fun _ _ _ mc => by simp at mc,by simp [grand,tally],by simp [grand,tally],by simp⟩

theorem index_same {n : Nat} : Gives (bald_par.index n) fun i => i.val = n := by
  intro i ran
  unfold bald_par.index at ran
  split at ran
  · rw [← same_value ran]; rfl
  · simp at ran

theorem vec_same {T : Type} {l : List T} : Gives (bald_par.vec l) fun v => v.val = l := by
  intro v ran
  unfold bald_par.vec at ran
  split at ran
  · rw [← same_value ran]; simp
  · simp at ran

/-- The next chunk, before the others. -/
theorem read_all_next {self : NameInputs} {first : Nat} {h1 h2 : List Header} {c : ChunkNames} {numbers1 : List Nat} (one : Read self first h1 c numbers1) (long1 : numbers1.length = h1.length)
    (most : h1.length ≤ 1024) (full : h1.length = 1024 ∨ h2 = []) {data aligns numbers2 chunks} (two : ReadAll self (first + h1.length) h2 data aligns numbers2 chunks) :
    ReadAll self first (h1 ++ h2) (h1.map (·.data) ++ data) (h1.map (·.align) ++ aligns) (numbers1 ++ numbers2) (c.stats :: chunks) := by
  refine ⟨fun j h at_ => ?_,by rw [two.data_]; simp,by rw [two.aligns_]; simp,by simp [long1,two.long],fun j h at_ => ?_,fun P all c' mc => ?_,?_,?_,?_⟩
  · by_cases lt : j < h1.length
    · rw [List.getElem?_append_left lt] at at_; exact one.reads j h at_
    · rw [List.getElem?_append_right (by omega)] at at_
      obtain ⟨s,a,b⟩ := two.reads _ h at_
      exact ⟨s,by rw [← a]; congr 1; omega,b⟩
  · by_cases lt : j < h1.length
    · rw [List.getElem?_append_left lt] at at_
      obtain ⟨l,a,m,x,y,z⟩ := one.located j h at_
      refine ⟨c.stats,l,a,m,?_,by rw [List.getElem?_append_left (by omega)]; exact x,y,z⟩
      have : j / 1024 = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; rfl
    · rw [List.getElem?_append_right (by omega)] at at_
      obtain ⟨c',l,a,m,w,x,y,z⟩ := two.spread _ h at_
      have eq : h1.length = 1024 := by
        rcases full with eq | rfl
        · exact eq
        · simp at at_
      refine ⟨c',l,a,m,?_,by rw [List.getElem?_append_right (by omega),long1]; exact x,y,z⟩
      rw [show j / 1024 = (j - h1.length) / 1024 + 1 by omega]
      exact w
  · rcases List.mem_cons.mp mc with rfl | mc
    · exact one.every P fun x mx => all x (List.mem_append_left _ mx)
    · exact two.every P (fun x mx => all x (List.mem_append_right _ mx)) c' mc
  · rw [tally_append]; simp only [grand,List.map_cons,List.sum_cons]; rw [one.frags]; exact congrArg _ two.frags
  · rw [tally_append]; simp only [grand,List.map_cons,List.sum_cons]; rw [one.bytes]; exact congrArg _ two.bytes
  · simp only [List.map_cons,List.sum_cons,List.length_append]; have := one.few; have := two.few; omega

theorem read_all_go (self : NameInputs) : ∀ (n first : Nat) (aligns : List Std.U64) (data : List (Slice Std.U8)) (locals : List Std.U32), aligns.length ≤ n →
    data.length = aligns.length → locals.length = aligns.length → first + aligns.length < 2^32 → Room self first aligns.length →
    Gives (NameInputs.read_all.go self n first aligns data locals) fun r => ∀ chunks, r.1 = .Ok chunks → ∃ hs, hs.length = aligns.length ∧
      ReadAll self first hs r.2.1.val r.2.2.1.val (r.2.2.2.val.map (·.val)) chunks.val := by
  have done (first : Nat) (aligns : List Std.U64) (data : List (Slice Std.U8)) (locals : List Std.U32) (none_ : aligns = []) (one : data.length = aligns.length) (two : locals.length = aligns.length) :
      Gives (do
        let data ← NameInputs.read_all.whole data; let aligns ← NameInputs.read_all.whole aligns; let locals ← NameInputs.read_all.whole locals
        ok ((.Ok (alloc.vec.Vec.new _) : core.result.Result (alloc.vec.Vec (alloc.vec.Vec NameStats)) anyhow.Error),data,aligns,locals)) fun r => ∀ chunks, r.1 = .Ok chunks → ∃ hs, hs.length = aligns.length ∧
          ReadAll self first hs r.2.1.val r.2.2.1.val (r.2.2.2.val.map (·.val)) chunks.val := by
    subst none_
    refine Gives.step fun d d_ => Gives.step fun a a_ => Gives.step fun l l_ => Gives.ret fun chunks is => ⟨[],rfl,?_⟩
    cases is
    refine read_all_empty self first (whole_same a a_) ?_ ?_
    · dsimp only; rw [whole_same d d_]; exact List.length_eq_zero_iff.mp one
    · dsimp only; rw [whole_same l l_,List.length_eq_zero_iff.mp two]; rfl
  intro n
  induction n with
  | zero =>
    intro first aligns data locals le one two _ _
    exact done first aligns data locals (List.length_eq_zero_iff.mp (by omega)) one two
  | succ n ih =>
    intro first aligns data locals le one two small room
    unfold NameInputs.read_all.go
    split
    · rename_i none_
      exact done first aligns data locals (by simpa using none_) one two
    · rename_i some_
      have some_ : 0 < aligns.length := List.length_pos_iff.mpr (by simpa using some_)
      refine Gives.step fun a a_ => Gives.step fun d d_ => Gives.step fun l l_ => Gives.step fun i i_ => Gives.step fun r ran => ?_
      obtain ⟨a,aligns2⟩ := a
      obtain ⟨d,data2⟩ := d
      obtain ⟨l,locals2⟩ := l
      obtain ⟨a_,rfl⟩ := part_cut _ a_
      obtain ⟨d_,rfl⟩ := part_cut _ d_
      obtain ⟨l_,rfl⟩ := part_cut _ l_
      obtain ⟨res,d1,found,a1,l1⟩ := r
      dsimp only at a_ d_ l_ ran ⊢
      have i_ := index_same i i_
      have size : a.val.length = min 1024 aligns.length := by rw [a_,List.length_take]
      have part : Room self i.val a.val.length := by
        rw [i_]; exact fun hs few reads => room hs (by omega) reads
      obtain ⟨e1,e2,e3,good⟩ := read_chunk_sound self i a d l (by rw [a_,d_]; simp [one]) (by rw [a_,l_]; simp [two]) (by omega) part _ ran
      dsimp only at e1 e2 e3 good
      refine Gives.step fun more more_ => ?_
      obtain ⟨rest,data3,aligns3,locals3⟩ := more
      refine Gives.step fun data4 data4_ => Gives.step fun aligns4 aligns4_ => Gives.step fun locals4 locals4_ => ?_
      have data4_ := whole_same _ data4_
      have aligns4_ := whole_same _ aligns4_
      have locals4_ := whole_same _ locals4_
      cases res with
      | Err e => exact Gives.ret fun chunks no => by cases no
      | Ok u =>
        cases rest with
        | Err e => exact Gives.ret fun chunks no => by cases no
        | Ok more =>
          refine Gives.step fun all all_ => Gives.ret fun chunks is => ?_
          cases is
          have all_ := vec_same _ all_
          obtain ⟨h1,n1,c1,c2,read⟩ := good u rfl
          rw [i_] at read
          obtain ⟨h2,n2,others⟩ := ih (first + a1.val.length) _ _ _ (by rw [List.length_drop]; omega) (by simp [one]) (by simp [two]) (by rw [List.length_drop]; omega)
            (fun hs few reads => by
              have := room (h1 ++ hs) (by rw [List.length_append]; rw [List.length_drop] at few; omega) (fun j h at_ => by
                by_cases lt : j < h1.length
                · rw [List.getElem?_append_left lt] at at_; exact read.reads j h at_
                · rw [List.getElem?_append_right (by omega)] at at_
                  obtain ⟨s,x,y⟩ := reads _ h at_
                  exact ⟨s,by rw [← x]; congr 1; omega,y⟩)
              rw [tally_append,tally_append] at this
              rw [show first + a1.val.length = first + h1.length by omega]
              omega) _ more_ more rfl
          dsimp only at others
          rw [show first + a1.val.length = first + h1.length by omega] at others
          rw [List.length_drop] at n2
          refine ⟨h1 ++ h2,by rw [List.length_append]; omega,?_⟩
          have joined := read_all_next read (by rw [List.length_map]; omega) (by omega) (by
            by_cases big : 1024 ≤ aligns.length
            · exact .inl (by omega)
            · exact .inr (List.length_eq_zero_iff.mp (by omega))) others
          dsimp only
          rw [data4_,aligns4_,locals4_,all_,c1,c2,List.map_append]
          exact joined

#print axioms tally_append
#print axioms index_placeOf
#print axioms read_chunk_sound
#print axioms read_all_next
#print axioms read_all_go
end bald_layout_bin_merge_names
