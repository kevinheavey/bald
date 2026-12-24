import MergeGroups
import MergeHashed

/-! The grouped route: one shard places its records of all sections, name by name. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
namespace bald_layout_bin_merge_dedup
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open bald_layout_bin_merge_core bald_layout_bin_merge_core.long_table bald_layout_bin_merge_grouped
variable {σ : Type} [Foreign σ]

theorem cut_bytes {data s frag : Slice Std.U8} {a l : Std.U32}
    (one : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) data { start := UScalar.cast .Usize a } = ok s)
    (two : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) s { «end» := UScalar.cast .Usize l } = ok frag) :
    frag.val = (data.val.drop a.val).take l.val ∧ frag.val.length = l.val := by
  simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeFromUsizeSlice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at one two
  split at one <;> simp at one
  split at two <;> simp at two
  rename_i lo hi
  subst one two
  simp only [small_size,Slice.length,Slice.getElem!_val_drop,List.length_drop] at lo hi
  have hi : l.val ≤ data.val.length - a.val := by simpa [UScalar.le_equiv,small_size] using hi
  exact ⟨by simp [small_size],by simp [small_size]; omega⟩

/-- An entry that has the place of this record. -/
def Has (kept : List (Owned Hashes)) (r : Rec) (align out : Nat) : Prop :=
  ∃ e ∈ kept, e.key = (r.h,r.h2) ∧ e.len = r.len.val ∧ e.out % align = 0 ∧ e.out = out

theorem Has.later {kept after : List (Owned Hashes)} {r : Rec} {align out : Nat} (h : Has kept r align out) (more : kept <:+ after) :
    Has after r align out := by
  obtain ⟨e,me,rest⟩ := h
  exact ⟨e,more.subset me,rest⟩

theorem place_record_sound {S : Type} (sinks : bald_layout_bin_merge_grouped.Sink S) (r : Rec) (inputs : Inputs) (n : Std.Usize) (align : Std.U64)
    (t : Table) (top : Std.U64) (sink : S) (pow : ∃ k, align.val = 2^k) (some_ : 0 < r.len.val) (room_ : top.val + (r.len.val + align.val) < 2^63) :
    Gives (place_record sinks r inputs n align t top sink) fun x => top.val ≤ x.2.2.1.val ∧
      x.2.2.1.val ≤ top.val + (r.len.val + align.val) ∧
      ∀ kept, Book kept top.val → Among (Known kept) t.slots → x.2.2.1.val ≤ 2^32 →
        ∃ after, kept <:+ after ∧ Book after x.2.2.1.val ∧ Among (Known after) x.2.1.slots ∧ Has after r align.val x.1.1.val := by
  have one : 0 < align.val := by obtain ⟨k,eq⟩ := pow; rw [eq]; positivity
  unfold place_record
  simp only [lift,bind_ok]
  refine Gives.step fun data _ => Gives.step fun s first => Gives.step fun frag second => ?_
  obtain ⟨_,length⟩ := cut_bytes first second
  -- Both copies of the probe say the same about their own alignment.
  have both : ∀ (check : Bool) (al : Std.U64), al.val = align.val → (check = false → align.val = 1) → ∀ p,
      Table.get_or_insert check t (r.h,r.h2) frag al top = ok p → top.val ≤ p.2.2.val ∧ p.2.2.val ≤ top.val + (r.len.val + align.val) ∧
      ∀ kept, Book kept top.val → Among (Known kept) t.slots → p.2.2.val ≤ 2^32 →
        ∃ after, kept <:+ after ∧ Book after p.2.2.val ∧ Among (Known after) p.2.1.slots ∧
          Has after r align.val (UScalar.cast .U32 p.1.1).val := by
    intro check al same plain p ran
    have sound (entries : Slot → Prop) (h : Among entries t.slots) :=
      get_or_insert_sound check t r.h r.h2 frag al top (by omega) entries h p ran
    obtain ⟨⟨out,owned⟩,table,local1⟩ := p
    dsimp only at sound ⊢
    have l64 : (UScalar.cast .U64 (Slice.len frag)).val = r.len.val := by
      have : (Slice.len frag).val = r.len.val := by simpa using length
      rw [UScalar.cast_val_eq,this]
      exact Nat.mod_eq_of_lt (by scalar_tac)
    have moves : top.val ≤ local1.val ∧ local1.val ≤ top.val + (r.len.val + align.val) := by
      rcases sound (fun _ => True) (fun _ _ _ => trivial) with ⟨_,end_,_⟩ | ⟨_,upped,sum,_⟩
      · subst end_
        exact ⟨le_refl _,Nat.le_add_right _ _⟩
      · obtain ⟨above,near,_⟩ := align_up_exact top al (by rw [same]; exact pow) (by omega) out upped
        have sum := sum.val (by rw [l64]; omega)
        rw [l64] at sum
        exact ⟨by omega,by omega⟩
    refine ⟨moves.1,moves.2,fun kept booked known fits => ?_⟩
    rcases sound (Known kept) known with ⟨old,end_,among',s,⟨e,me,k1,k2,k3,k4⟩,serves,out_eq⟩ | ⟨new,upped,sum,among'⟩
    · subst end_
      have below_ := booked.below e me
      have len_ : e.len = r.len.val := by rw [← k3,serves.len,length]
      have spot_ : e.out = out.val := by rw [← k4,out_eq]
      refine ⟨kept,List.suffix_refl _,booked,among',e,me,Prod.ext (by rw [← k1,serves.hash]) (by rw [← k2,serves.hash2]),len_,?_,?_⟩
      · cases check
        · rw [plain rfl]; exact Nat.mod_one _
        · rw [← k4]
          refine even_out pow ?_
          have := serves.aligned rfl
          rwa [same] at this
      · rw [UScalar.cast_val_eq,spot_]
        exact (Nat.mod_eq_of_lt (by show out.val < 2^32; omega)).symm
    · obtain ⟨above,near,even⟩ := align_up_exact top al (by rw [same]; exact pow) (by omega) out upped
      have sum := sum.val (by rw [l64]; omega)
      rw [l64] at sum
      have small : (UScalar.cast .U32 out).val = out.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by show out.val < 2^32; omega)
      let e : Owned Hashes := ⟨(r.h,r.h2),r.len.val,out.val⟩
      refine ⟨e :: kept,List.suffix_cons ..,booked.add e above (by dsimp only [e]; omega),?_,e,List.mem_cons_self ..,rfl,rfl,by rw [← same]; exact even,small.symm⟩
      refine among'.imp fun s hs => ?_
      rcases hs with ⟨x,mx,rest⟩ | rfl
      · exact ⟨x,List.mem_cons_of_mem _ mx,rest⟩
      · refine ⟨e,List.mem_cons_self ..,rfl,rfl,?_,small⟩
        have : (Slice.len frag).val = r.len.val := by simpa using length
        simp only [fresh,UScalar.cast_val_eq,this,e]
        exact Nat.mod_eq_of_lt (by scalar_tac)
  refine Gives.step fun x probed => ?_
  obtain ⟨table1,local1,out,owned⟩ := x
  have result : ∃ p, p = ((out,owned),table1,local1) ∧ top.val ≤ p.2.2.val ∧ p.2.2.val ≤ top.val + (r.len.val + align.val) ∧
      ∀ kept, Book kept top.val → Among (Known kept) t.slots → p.2.2.val ≤ 2^32 →
        ∃ after, kept <:+ after ∧ Book after p.2.2.val ∧ Among (Known after) p.2.1.slots ∧
          Has after r align.val (UScalar.cast .U32 p.1.1).val := by
    split at probed
    · rename_i eq
      obtain ⟨p,ran,probed⟩ := bound probed
      obtain ⟨p1,p2,p3⟩ := p
      dsimp only [uncurry] at probed
      simp only [ok.injEq,Prod.mk.injEq] at probed
      obtain ⟨rfl,rfl,rfl⟩ := probed
      exact ⟨_,rfl,both false 1#u64 (by rw [eq]) (fun _ => by rw [eq]; rfl) _ ran⟩
    · obtain ⟨p,ran,probed⟩ := bound probed
      obtain ⟨p1,p2,p3⟩ := p
      dsimp only [uncurry] at probed
      simp only [ok.injEq,Prod.mk.injEq] at probed
      obtain ⟨rfl,rfl,rfl⟩ := probed
      exact ⟨_,rfl,both true align rfl (fun no => by cases no) _ ran⟩
  obtain ⟨p,rfl,result⟩ := result
  dsimp only [uncurry] at result ⊢
  exact Gives.step fun _ _ => Gives.ret result

/-- The table row of a record of this shard, with its place before the shard's base is added. -/
structure RowFor (inputs : Inputs) (starts : List Std.Usize) (final : List bald_layout_merge_types.MergeFrag) (sh : Nat) (r : Rec) (out : Nat) : Prop where
  row : ∃ (s : Std.Usize) (row : bald_layout_merge_types.MergeFrag), starts[r.input.val]? = some s ∧ final[s.val + r.fragment.val]? = some row ∧
    row.in_off = r.in_off ∧ row.len = r.len ∧ row.out_off.val = out ∧ row.shard.val = sh

/-- The output name and the alignment of a record's section. -/
def At (inputs : Inputs) (r : Rec) (n al : Nat) : Prop :=
  (∃ x, inputs.name.val[r.input.val]? = some x ∧ x.val = n) ∧ ∃ y, inputs.align.val[r.input.val]? = some y ∧ y.val = al

/-- What a shard knows after it has placed some records, while `left` more bytes may come. It had the entries `old` before the first. -/
structure Shelf (inputs : Inputs) (starts : List Std.Usize) (final : List bald_layout_merge_types.MergeFrag) (sh B : Nat) (done_ : Rec → Prop) (left : Nat)
    (old : Nat → List (Owned Hashes)) (tables : List Table) (sizes aligns : List Std.U64) (current : Current) : Prop where
  names : tables.length = sizes.length
  spent : ∀ (n : Nat) (sz : Std.U64), sizes[n]? = some sz → sz.val + left ≤ B
  kept : ∃ kept : Nat → List (Owned Hashes), ∀ (n : Nat) (sz : Std.U64) (t : Table), sizes[n]? = some sz → tables[n]? = some t → sz.val ≤ 2^32 →
    old n <:+ kept n ∧ Book (kept n) sz.val ∧ Among (Known (kept n)) t.slots ∧
      ∀ r al, done_ r → At inputs r n al → ∃ out, Has (kept n) r al out ∧ RowFor inputs starts final sh r out
  aligned : ∀ (n : Nat) (a : Std.U64), aligns[n]? = some a → (∃ k, a.val = 2^k) ∧ ∀ r al, done_ r → At inputs r n al → al ≤ a.val
  current : current.input.val = 2^32 - 1 ∨ ((∃ x, inputs.name.val[current.input.val]? = some x ∧ x.val = current.name.val) ∧
    inputs.align.val[current.input.val]? = some current.align ∧ ∀ a, aligns[current.name.val]? = some a → current.align.val ≤ a.val)

/-- Bald's result writer stores each row in the slot that readers use after the join. -/
def Stores {R : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (frags : R) (final : List bald_layout_merge_types.MergeFrag) : Prop :=
  ∀ slot row, Gives (rows.put frags slot row) fun _ => final[slot.val]? = some row

/-- Records of sections that can be merged. -/
def Placeable (inputs : Inputs) (starts : List Std.Usize) (r : Rec) : Prop := r.input.val < 2^32 - 1 ∧ 0 < r.len.val ∧
  (∃ n al, At inputs r n al ∧ ∃ k, al = 2^k) ∧ ∀ s, starts[r.input.val]? = some s → s.val + r.fragment.val ≤ Std.Usize.max

theorem slice_mut {T : Type} {v : Slice T} {i : Std.Usize} :
    Gives (Slice.index_mut_usize v i) fun r => v.val[i.val]? = some r.1 ∧ ∀ y, (r.2 y).val = v.val.set i.val y := by
  unfold Slice.index_mut_usize
  refine Gives.step fun x ran => Gives.ret ⟨at_slice x ran,fun y => ?_⟩
  simp [Slice.setAtNat]

/-- The most bytes that a record can take. -/
def cost (inputs : Inputs) (r : Rec) : Nat := r.len.val + ((inputs.align.val[r.input.val]?.map (·.val)).getD 0)

/-- No entry gets smaller. -/
def Grown (before after : List Std.U64) : Prop := ∀ (n : Nat) (b : Std.U64), after[n]? = some b → ∃ a, before[n]? = some a ∧ a.val ≤ b.val

theorem Grown.same (l : List Std.U64) : Grown l l := fun n b here => ⟨b,here,le_refl _⟩

theorem Grown.trans {x y z : List Std.U64} (one : Grown x y) (two : Grown y z) : Grown x z := fun n c here => by
  obtain ⟨b,hb,le⟩ := two n c here
  obtain ⟨a,ha,le'⟩ := one n b hb
  exact ⟨a,ha,le'.trans le⟩

/-- What a shard has from the batches before: the entries `old`. A new shard has none (`held_new`). -/
structure Held (old : Nat → List (Owned Hashes)) (tables : List Table) (sizes aligns : List Std.U64) : Prop where
  names : tables.length = sizes.length
  kept : ∀ (n : Nat) (sz : Std.U64) (t : Table), sizes[n]? = some sz → tables[n]? = some t → sz.val ≤ 2^32 →
    Book (old n) sz.val ∧ Among (Known (old n)) t.slots
  even : ∀ a ∈ aligns, ∃ k, a.val = 2^k

theorem held_new {tables : List Table} {sizes aligns : List Std.U64} (names : tables.length = sizes.length) (fresh_ : ∀ sz ∈ sizes, sz.val = 0)
    (ones : ∀ a ∈ aligns, a.val = 1) (empty : ∀ t ∈ tables, Among (fun _ => False) t.slots) : Held (fun _ => []) tables sizes aligns :=
  ⟨names,fun _ _ t _ ht _ => ⟨trivial,(empty t (List.mem_of_getElem? ht)).imp fun s no => no.elim⟩,fun a m => ⟨0,by rw [ones a m]; rfl⟩⟩

theorem place_run_sound {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (run : Slice Rec) (sh : Std.Usize) (small_ : sh.val < 256)
    (starts : Slice Std.Usize) (inputs : Inputs) (frags : R) (final : List bald_layout_merge_types.MergeFrag) (stores : Stores rows frags final)
    (B : Nat) (bounded : B < 2^63) (later : Nat) (done_ : Rec → Prop) (good : ∀ r ∈ run.val, Placeable inputs starts.val r) (tables : Slice Table)
    (sizes aligns : Slice Std.U64) (current : Current) (sink : S) (old_ : Nat → List (Owned Hashes))
    (shelf : Shelf inputs starts.val final sh.val B done_ ((run.val.map (cost inputs)).sum + later) old_ tables.val sizes.val aligns.val current) :
    Gives (place_run rows sinks run sh starts inputs tables sizes aligns current frags sink) fun x =>
      Shelf inputs starts.val final sh.val B (fun r => done_ r ∨ r ∈ run.val) later old_ x.2.1.val x.2.2.1.val x.2.2.2.1.val x.1 ∧
        Grown sizes.val x.2.2.1.val ∧ Grown aligns.val x.2.2.2.1.val := by
  unfold place_run
  refine Gives.step fun a first => Gives.step fun it second => ?_
  have first := start_slice run a first
  have second := start_count _ a it second
  unfold place_run_loop
  refine Gives.loops (fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Rec) × Slice Table × Slice Std.U64 × Slice Std.U64 × Current × S =>
    ∃ k, x.1.iter = ⟨run,k⟩ ∧ k ≤ run.val.length ∧
      Shelf inputs starts.val final sh.val B (fun r => done_ r ∨ r ∈ run.val.take k) (((run.val.drop k).map (cost inputs)).sum + later) old_ x.2.1.val x.2.2.1.val
        x.2.2.2.1.val x.2.2.2.2.1 ∧
      Grown sizes.val x.2.2.1.val ∧ Grown aligns.val x.2.2.2.1.val) ?_
    ⟨0,by rw [second,first],Nat.zero_le _,by simpa using shelf,Grown.same _,Grown.same _⟩
  rintro ⟨it,tables,sizes1,aligns1,current,sink⟩ ⟨k,place,within,shelf,grown,risen⟩
  dsimp only at place shelf grown risen
  dsimp only [uncurry]
  unfold place_run_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨o,next,mapped⟩ := counted x next
  rw [place] at next
  obtain ⟨keep,stop,go⟩ := next_element _ next
  obtain ⟨p,it1⟩ := x
  dsimp only at mapped keep stop go
  subst mapped
  cases p with
  | none =>
    have := (stop rfl).1
    rw [List.take_of_length_le this,List.drop_of_length_le this] at shelf
    refine Gives.ret ⟨?_,grown,risen⟩
    simpa using shelf
  | some p =>
    obtain ⟨index,r⟩ := p
    obtain ⟨at_,fwd⟩ := go r rfl
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    have forward : it1.iter = ⟨run,k+1⟩ := by
      obtain ⟨⟨_,_⟩,_⟩ := it1
      simp_all
    simp only [lift,bind_ok]
    maybe_add
    refine Gives.step fun o1 _ => Gives.step fun it2 same => ?_
    have same : it2 = it1 := by
      cases o1 with
      | none => simpa [eq_comm] using same
      | some n => simpa [prefetch_record,eq_comm] using same
    subst same
    obtain ⟨known_,long_,⟨n,al,⟨⟨nm,hn,vn⟩,aw,ha,va⟩,pow⟩,fits_⟩ := good r (List.mem_of_getElem? at_)
    have price : cost inputs r = r.len.val + aw.val := by unfold cost; rw [ha]; rfl
    -- The section of the record, whether it is the one before or not.
    refine Gives.step fun x entered => ?_
    obtain ⟨aligns2,input1,name1,align1,sink1⟩ := x
    have entered : input1 = r.input ∧ name1.val = n ∧ align1 = aw ∧
        ∀ (m : Nat) (b : Std.U64), aligns2.val[m]? = some b → ∃ a, aligns1.val[m]? = some a ∧ a.val ≤ b.val ∧ (∃ k, b.val = 2^k) ∧
          (m = n → al ≤ b.val) := by
      split at entered
      · obtain ⟨i3,one,entered⟩ := bound entered
        obtain ⟨a1,two,entered⟩ := bound entered
        obtain ⟨i5,three,entered⟩ := bound entered
        obtain ⟨s3,four,entered⟩ := bound entered
        obtain ⟨sk,_,entered⟩ := bound entered
        simp only [ok.injEq,Prod.mk.injEq] at entered
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := entered
        have one := at_slice i3 one
        rw [small_size,hn] at one; cases one
        have two := at_slice a1 two
        rw [small_size,ha] at two; cases two
        have three := at_slice i5 three
        rw [small_size,vn] at three
        obtain ⟨inside,four⟩ := set_slice s3 four
        rw [small_size,vn] at inside four
        refine ⟨rfl,by rw [small_size,vn],rfl,fun m b hb => ?_⟩
        have most : (core.cmp.impls.OrdU64.max i5 aw).val = max i5.val aw.val := by
          simp [core.cmp.impls.OrdU64.max]
          (split <;> simp_all); omega
        rw [four,List.getElem?_set] at hb
        by_cases eq : n = m
        · subst eq
          rw [ite_eq_left rfl,ite_eq_left inside] at hb
          cases hb
          refine ⟨i5,three,by rw [most]; exact Nat.le_max_left _ _,?_,fun _ => by rw [most,← va]; exact Nat.le_max_right _ _⟩
          rw [most]
          obtain ⟨k1,e1⟩ := (shelf.aligned n i5 three).1
          obtain ⟨k2,e2⟩ := pow
          rcases Nat.le_total i5.val aw.val with le | le
          · exact ⟨k2,by rw [Nat.max_eq_right le,va,e2]⟩
          · exact ⟨k1,by rw [Nat.max_eq_left le,e1]⟩
        · rw [ite_eq_right eq] at hb
          exact ⟨b,hb,le_refl _,(shelf.aligned m b hb).1,fun h => absurd h.symm eq⟩
      · rename_i same
        have same : r.input = current.input := (UScalar.eq_equiv _ _).mpr (by simpa using same)
        simp only [ok.injEq,Prod.mk.injEq] at entered
        obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := entered
        rcases shelf.current with no | ⟨⟨x,hx,vx⟩,hal,least⟩
        · rw [← same] at no; omega
        rw [← same,hn] at hx; cases hx
        rw [← same,ha] at hal
        have hal : aw = current.align := by simpa using hal
        refine ⟨same.symm,by rw [← vx,vn],hal.symm,fun m b hb => ⟨b,hb,le_refl _,(shelf.aligned m b hb).1,fun h => ?_⟩⟩
        subst h
        rw [← va,hal]
        exact least b (by rw [← vx,vn]; exact hb)
    obtain ⟨rfl,named,rfl,aligns_⟩ := entered
    refine Gives.step fun x cell => Gives.step fun y cell' => ?_
    obtain ⟨t,back⟩ := x
    obtain ⟨top,back'⟩ := y
    obtain ⟨ht,backs⟩ := slice_mut _ cell
    obtain ⟨hs,backs'⟩ := slice_mut _ cell'
    dsimp only at ht backs hs backs'
    rw [named] at ht hs
    have spent := shelf.spent n top hs
    rw [List.drop_eq_getElem_cons lt,show run.val[k] = r by rw [List.getElem?_eq_getElem lt] at at_; simpa using at_,List.map_cons,List.sum_cons,price] at spent
    refine Gives.step fun x placed => ?_
    obtain ⟨up,less,book⟩ := place_record_sound sinks r _ name1 align1 t top sink1 (by rw [va]; exact pow) long_ (by omega) x placed
    obtain ⟨⟨out,owned⟩,t1,top1,sink2⟩ := x
    dsimp only at up less book ⊢
    refine Gives.step fun first_ begins => ?_
    have begins := at_slice first_ begins
    rw [small_size] at begins
    obtain ⟨slot_,ran,wraps,sum⟩ := Straight.plusSize first_ (UScalar.cast .Usize r.fragment) (by rw [small_size]; exact fits_ first_ begins)
    rw [small_size] at sum
    simp only [ran,wraps,lift,bind_ok]
    refine Gives.step fun _ stored => Gives.ret ?_
    have stored := stores _ _ _ stored
    rw [sum] at stored
    have mine : RowFor inputs starts.val final sh.val r out.val := by
      refine ⟨first_,_,begins,stored,rfl,rfl,rfl,?_⟩
      dsimp only
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt small_
    have taken (q : Rec) : (done_ q ∨ q ∈ run.val.take (k+1)) ↔ (done_ q ∨ q ∈ run.val.take k) ∨ q = r := by
      rw [List.take_add_one,at_]
      simp [or_assoc]
    have lone {m a : Nat} (h : At inputs r m a) : m = n ∧ a = al := by
      obtain ⟨⟨x,hx,vx⟩,y,hy,vy⟩ := h
      rw [hn] at hx; cases hx
      rw [ha] at hy; cases hy
      exact ⟨by omega,by omega⟩
    refine ⟨k+1,forward,lt,⟨?_,fun m sz hm => ?_,?_,fun m a hm => ?_,.inr ⟨⟨nm,hn,by rw [vn]; exact named.symm⟩,ha,fun a h => ?_⟩⟩,fun m b two => ?_,fun m b two => ?_⟩
    · dsimp only
      rw [backs,backs',List.length_set,List.length_set]
      exact shelf.names
    · dsimp only at hm
      rw [backs',named,List.getElem?_set] at hm
      by_cases eq : n = m
      · subst eq
        rw [ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp hs).1] at hm
        cases hm
        omega
      · rw [ite_eq_right eq] at hm
        have := shelf.spent m sz hm
        rw [List.drop_eq_getElem_cons lt,List.map_cons,List.sum_cons] at this
        omega
    · obtain ⟨kept,holds⟩ := shelf.kept
      by_cases fits : top1.val ≤ 2^32
      swap
      · -- Nothing is claimed about a name with too many bytes.
        refine ⟨kept,fun m sz t' hm ht' small => ?_⟩
        dsimp only at hm ht'
        rw [backs',named,List.getElem?_set] at hm
        rw [backs,named,List.getElem?_set] at ht'
        by_cases eq : n = m
        · subst eq
          rw [ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp hs).1] at hm
          cases hm
          exact absurd small fits
        · rw [ite_eq_right eq] at hm ht'
          obtain ⟨ex,b,a,rest⟩ := holds m sz t' hm ht' small
          refine ⟨ex,b,a,fun q aq hq where_ => ?_⟩
          rcases (taken q).mp hq with old | rfl
          · exact rest q aq old where_
          · exact absurd (lone where_).1.symm eq
      obtain ⟨ex0,b0,a0,rest0⟩ := holds n top t hs ht (by omega)
      obtain ⟨after,more,b1,a1,has⟩ := book (kept n) b0 a0 fits
      refine ⟨fun m => if m = n then after else kept m,fun m sz t' hm ht' small => ?_⟩
      dsimp only at hm ht'
      rw [backs',named,List.getElem?_set] at hm
      rw [backs,named,List.getElem?_set] at ht'
      by_cases eq : n = m
      · subst eq
        rw [ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp hs).1] at hm
        rw [ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp ht).1] at ht'
        cases hm
        cases ht'
        dsimp only
        rw [ite_eq_left rfl]
        refine ⟨ex0.trans more,b1,a1,fun q aq hq where_ => ?_⟩
        rcases (taken q).mp hq with old | rfl
        · obtain ⟨o,h,row⟩ := rest0 q aq old where_
          exact ⟨o,h.later more,row⟩
        · exact ⟨out.val,by rw [(lone where_).2,← va]; exact has,mine⟩
      · rw [ite_eq_right eq] at hm ht'
        dsimp only
        rw [ite_eq_right (Ne.symm eq)]
        obtain ⟨ex,b,a,rest⟩ := holds m sz t' hm ht' small
        refine ⟨ex,b,a,fun q aq hq where_ => ?_⟩
        rcases (taken q).mp hq with old | rfl
        · exact rest q aq old where_
        · exact absurd (lone where_).1.symm eq
    · obtain ⟨a0,h0,le,two,cover⟩ := aligns_ m a hm
      refine ⟨two,fun q aq hq where_ => ?_⟩
      rcases (taken q).mp hq with old | rfl
      · exact ((shelf.aligned m a0 h0).2 q aq old where_).trans le
      · rw [(lone where_).2]
        exact cover (lone where_).1
    · rw [va]
      dsimp only at h
      rw [named] at h
      obtain ⟨_,_,_,_,cover⟩ := aligns_ n a h
      exact cover rfl
    · dsimp only at two
      rw [backs',named,List.getElem?_set] at two
      by_cases eq : n = m
      · subst eq
        rw [ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp hs).1] at two
        cases two
        obtain ⟨a,one,le⟩ := grown n top hs
        exact ⟨a,one,le.trans up⟩
      · rw [ite_eq_right eq] at two
        exact grown m b two
    · obtain ⟨a0,h0,le,_⟩ := aligns_ m b two
      obtain ⟨a,one,le'⟩ := risen m a0 h0
      exact ⟨a,one,le'.trans le⟩

/-- One shard's part of the grouped route: after all groups, each of its records has its row, and an entry with its
hashes and length at that place. The entries that the shard had before are still there. -/
theorem place_groups_sound {R S : Type} (rows : bald_layout_bin_merge_grouped.Rows R) (sinks : bald_layout_bin_merge_grouped.Sink S) (groups : Slice Group) (records : List (List Rec))
    (sorted : List.Forall₂ Sorted records groups.val) (sh : Std.Usize) (small_ : sh.val < 32) (starts : Slice Std.Usize) (inputs : Inputs) (frags : R)
    (final : List bald_layout_merge_types.MergeFrag) (stores : Stores rows frags final) (good : ∀ r ∈ records.flatten, Placeable inputs starts.val r)
    (tables : Slice Table) (sizes aligns : Slice Std.U64) (sink : S) (old_ : Nat → List (Owned Hashes))
    (held : Held old_ tables.val sizes.val aligns.val) (B : Nat) (bounded : B < 2^63)
    (runs : List (Slice Rec)) (parts : List.Forall₂ (fun g run => Group.shard g sh = ok run) groups.val runs)
    (spent : ∀ sz ∈ sizes.val, sz.val + ((runs.flatMap (·.val)).map (cost inputs)).sum ≤ B) :
    Gives (place_groups rows sinks groups sh starts inputs tables sizes aligns frags sink) fun x =>
      (∃ current, Shelf inputs starts.val final sh.val B (fun r => r ∈ records.flatten ∧ shardOfRec r = sh.val) 0
        old_ x.1.val x.2.1.val x.2.2.1.val current) ∧ Grown sizes.val x.2.1.val ∧ Grown aligns.val x.2.2.1.val := by
  unfold place_groups
  refine Gives.step fun it start => ?_
  obtain rfl := into_slice groups it start
  unfold place_groups_loop
  have lens := parts.length_eq
  refine Gives.loops (fun x : core.slice.iter.Iter Group × Slice Table × Slice Std.U64 × Slice Std.U64 × S × Current => ∃ k, x.1 = ⟨groups,k⟩ ∧
    k ≤ groups.val.length ∧ Shelf inputs starts.val final sh.val B
      (fun r => r ∈ (records.take k).flatten ∧ shardOfRec r = sh.val) (((runs.drop k).flatMap (·.val)).map (cost inputs)).sum
        old_ x.2.1.val x.2.2.1.val x.2.2.2.1.val x.2.2.2.2.2 ∧ Grown sizes.val x.2.2.1.val ∧ Grown aligns.val x.2.2.2.1.val) ?_
    ⟨0,rfl,Nat.zero_le _,⟨held.names,fun n sz at_ => ?_,⟨old_,fun n sz t hs ht le => ?_⟩,
      fun n a at_ => ⟨held.even a (List.mem_of_getElem? at_),fun r al h => by simp at h⟩,.inl rfl⟩,Grown.same _,Grown.same _⟩
  rotate_left
  · simpa using spent sz (List.mem_of_getElem? at_)
  · obtain ⟨book,among⟩ := held.kept n sz t hs ht le
    exact ⟨List.suffix_refl _,book,among,fun r al h => by simp at h⟩
  rintro ⟨it,tables1,sizes1,aligns1,sink,current⟩ ⟨k,rfl,within,shelf,grown,risen⟩
  dsimp only at shelf grown risen
  dsimp only [uncurry]
  unfold place_groups_loop.body
  refine Gives.step fun x next => ?_
  obtain ⟨keep,stop,go⟩ := next_element x next
  obtain ⟨o,rest⟩ := x
  cases o with
  | none =>
    have := (stop rfl).1
    dsimp only at this
    rw [List.take_of_length_le (by rw [sorted.length_eq]; exact this),List.drop_of_length_le (by omega)] at shelf
    refine Gives.ret ⟨⟨current,?_⟩,grown,risen⟩
    simpa using shelf
  | some g =>
    obtain ⟨at_,fwd⟩ := go g rfl
    dsimp only at at_ fwd keep ⊢
    obtain ⟨lt,eq⟩ := List.getElem?_eq_some_iff.mp at_
    refine Gives.step fun run cut => ?_
    have mine : runs[k]? = some run := by
      have := (List.forall₂_iff_get.mp parts).2 k lt (by omega)
      simp only [List.get_eq_getElem,eq] at this
      rw [cut] at this
      rw [List.getElem?_eq_getElem (by omega)]
      simpa using this.symm
    have from_ : ∃ rs, records[k]? = some rs ∧ Sorted rs g := by
      have := (List.forall₂_iff_get.mp sorted).2 k (by rw [sorted.length_eq]; exact lt) lt
      simp only [List.get_eq_getElem,eq] at this
      exact ⟨_,List.getElem?_eq_getElem (by rw [sorted.length_eq]; exact lt),this⟩
    obtain ⟨rs,hrs,whole_⟩ := from_
    have members := (shard_run whole_ sh small_).gives' run cut
    have here : (runs.drop k).flatMap (·.val) = run.val ++ (runs.drop (k+1)).flatMap (·.val) := by
      obtain ⟨l,e⟩ := List.getElem?_eq_some_iff.mp mine
      rw [List.drop_eq_getElem_cons l,e]; rfl
    rw [here,List.map_append,List.sum_append] at shelf
    refine Gives.step fun x placed => ?_
    obtain ⟨next_,more,higher⟩ := place_run_sound rows sinks run sh (by omega) starts inputs frags final stores _ bounded _ _ (fun r mr =>
      good r (List.mem_flatten.mpr ⟨rs,List.mem_of_getElem? hrs,((members r).mp mr).1⟩)) tables1 sizes1 aligns1 current sink old_ shelf x placed
    obtain ⟨current1,tables2,sizes2,aligns2,sink1⟩ := x
    dsimp only at more higher
    refine Gives.ret ⟨k+1,by cases rest; simp_all,lt,?_,grown.trans more,risen.trans higher⟩
    dsimp only at next_ ⊢
    have same : (fun r => (r ∈ (records.take k).flatten ∧ shardOfRec r = sh.val) ∨ r ∈ run.val) =
        fun r => r ∈ (records.take (k+1)).flatten ∧ shardOfRec r = sh.val := by
      funext r
      rw [List.take_add_one,hrs]
      simp only [members r,Option.toList_some,List.flatten_append,List.mem_append,List.flatten_cons,List.flatten_nil,List.append_nil,eq_iff_iff]
      tauto
    rwa [same] at next_

#print axioms place_run_sound
#print axioms place_groups_sound
#print axioms place_record_sound
end bald_layout_bin_merge_dedup
