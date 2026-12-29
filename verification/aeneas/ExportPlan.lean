import ExportNames

/-! What Bald's export planner returns, and what the loader finds once the table is written: one export for each entry, with its ordinal, name
and target. -/
open Aeneas Aeneas.Std Result ControlFlow bald_pe_export
open PartialLoop (bound returns)
open ParseRun (same branched)
open PeParts (spelled Clean)
open ExportLayout ExportSlots ExportNames
namespace ExportPlan
set_option linter.unusedSimpArgs false
-- Each overflow mode leaves the other's steps unused.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev Plan := FunctionPlan (Slice Std.U8)

/-- A row without the place of its string. -/
def strip (g : Option Plan) : Option (Slice Std.U8 × (Option (Slice Std.U8) ⊕ bstr.bstring.BString)) :=
  g.map fun g => (g.name,match g.destination with | .Local t => .inl t | .Forward n _ => .inr n)

private theorem set_val {T : Type} (s : Slice T) (i : Nat) (y : T) : (s.setAtNat i y).val = s.val.set i y := by simp [Slice.setAtNat]

private theorem drop_set {T : Type} (l : List T) (i : Nat) (y : T) (h : i < l.length) : (l.set i y).drop i = y :: l.drop (i+1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h),List.getElem_set_self,List.drop_set_of_lt (by omega)]

/-- The strings of forwarders are placed one after another, and nothing else changes. -/
theorem forwards_ok {slots slots' : Slice (Option Plan)} {start last : Std.U64}
    (ran : place_forwarders slots start = ok (.Ok last,slots')) :
    slots'.val.map strip = slots.val.map strip ∧
      Strung (·.2.val) (·.1.bytes.val.length) start.val (slots'.val.filterMap forward?) last.val := by
  unfold place_forwarders at ran
  obtain ⟨⟨it,back0⟩,begin_,ran⟩ := bound ran
  cases same begin_
  obtain ⟨⟨r,back⟩,run,ran⟩ := bound ran
  cases same ran
  unfold place_forwarders_loop at run
  let IM := core.slice.iter.IterMut (Option Plan)
  have ends := returns (inv := fun (s : IM × (IM → IM) × Std.U64) => s.1.slice = slots ∧ s.1.i ≤ slots.val.length ∧
      ∃ pre : List (Option Plan), pre.map strip = (slots.val.take s.1.i).map strip ∧
        Strung (·.2.val) (·.1.bytes.val.length) start.val (pre.filterMap forward?) s.2.2.val ∧
        ∀ im : IM, im.slice.val.length = slots.val.length → (s.2.1 im).slice.val = pre ++ im.slice.val.drop s.1.i)
    (post := fun r => ∀ last, r.1 = .Ok last → r.2.slice.val.map strip = slots.val.map strip ∧
      Strung (·.2.val) (·.1.bytes.val.length) start.val (r.2.slice.val.filterMap forward?) last.val)
    ?_ ⟨rfl,by simp,[],by simp,by simp [Strung],by simp⟩ run last rfl
  · exact ends
  rintro ⟨⟨slice,i⟩,back,cur⟩ r ⟨is,low,pre,same_,strung,puts⟩ step
  dsimp only at is low same_ strung puts
  subst is
  simp only [place_forwarders_loop.body,core.slice.iter.IteratorIterMut.next] at step
  split at step
  · rename_i lt
    have lt : i < slice.val.length := by simpa using lt
    simp only [bind_ok] at step
    have at_ : slice.val[i]? = some slice[i] := List.getElem?_eq_getElem lt
    generalize slice[i] = old at step at_
    -- One more row, which is now `y`.
    have more : ∀ (y : Option Plan) (cur' : Std.U64), strip y = strip old →
        Strung (·.2.val) (·.1.bytes.val.length) start.val ((pre ++ [y]).filterMap forward?) cur'.val →
        ∀ back' : IM → IM, (∀ im : IM, back' im = back { im with slice := im.slice.setAtNat i y }) →
        (∃ pre : List (Option Plan), pre.map strip = (slice.val.take (i+1)).map strip ∧
          Strung (·.2.val) (·.1.bytes.val.length) start.val (pre.filterMap forward?) cur'.val ∧
          ∀ im : IM, im.slice.val.length = slice.val.length → (back' im).slice.val = pre ++ im.slice.val.drop (i+1)) := by
      intro y cur' like strung' back' is'
      refine ⟨pre ++ [y],?_,strung',fun im len => ?_⟩
      · rw [List.map_append,same_,List.take_add_one,at_]
        simp [like]
      · rw [is',puts _ (by simp [set_val,len])]
        dsimp only
        rw [set_val,drop_set _ _ _ (by omega)]
        simp
    -- A row that keeps what it had.
    have kept (none_ : forward? old = none) : ∃ pre : List (Option Plan), pre.map strip = (slice.val.take (i+1)).map strip ∧
          Strung (·.2.val) (·.1.bytes.val.length) start.val (pre.filterMap forward?) cur.val ∧
          ∀ im : IM, im.slice.val.length = slice.val.length →
            (back { im with slice := im.slice.setAtNat i old }).slice.val = pre ++ im.slice.val.drop (i+1) :=
      more old cur rfl (by simpa [List.filterMap_append,none_] using strung) _ fun _ => rfl
    cases old with
    | none =>
      cases same step
      exact ⟨rfl,lt,kept rfl⟩
    | some g =>
      obtain ⟨name_,dest⟩ := g
      cases dest with
      | Local t =>
        cases same step
        exact ⟨rfl,lt,kept rfl⟩
      | Forward n off =>
        obtain ⟨_,go,step⟩ := bound step
        cases same go
        obtain ⟨r1,after,step⟩ := bound step
        obtain ⟨cf,branch,step⟩ := bound step
        rcases branched.mp branch with ⟨v,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
        · cases same step
          have after := after_ok after
          rw [PeBytes.viewed] at after
          refine ⟨rfl,lt,more (some ⟨name_,.Forward n cur⟩) v rfl ?_ _ fun _ => rfl⟩
          rw [List.filterMap_append,after]
          exact strung.more (x := (n,cur)) rfl
        · obtain ⟨_,go,step⟩ := bound step
          cases same step
          intro _ eq
          dsimp only at eq
          subst eq
          exact (ParseRun.residual go).elim
  · rename_i ge
    have ge : slice.val.length ≤ i := by simpa using ge
    simp only [bind_ok] at step
    cases same step
    intro _ eq; cases eq
    dsimp only
    rw [puts _ rfl,List.drop_eq_nil_of_le ge,List.append_nil]
    rw [List.take_of_length_le ge] at same_
    exact ⟨same_,strung⟩

/-! ## The whole plan -/

theorem times64 {a b c : Std.U64} (h : a * b = ok c ∨ lift (Std.U64.wrapping_mul a b) = ok c) (fits : a.val*b.val < 2^64) : c.val = a.val*b.val := by
  rcases h with h | h
  · exact ParseRun.times h
  · rw [← same h,Std.U64.wrapping_mul_val_eq]; exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact fits)

theorem plus64 {a b c : Std.U64} (h : a + b = ok c ∨ lift (Std.U64.wrapping_add a b) = ok c) (fits : a.val+b.val < 2^64) : c.val = a.val+b.val := by
  rcases h with h | h
  · exact ParseRun.plus h
  · rw [← same h,Std.U64.wrapping_add_val_eq]; exact Nat.mod_eq_of_lt (by rw [UScalar.size_def]; exact fits)

theorem few {exports : List Entry} (once : (exports.map (·.ordinal.val)).Nodup) : exports.length ≤ 65536 := by
  have := (once.subperm (l₂ := List.range 65536) fun n mem => by
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr e.ordinal.hmax).length_le
  simpa using this

/-- Rows only depend on names and targets, not on where strings are. -/
theorem rows_strip {base : Nat} {exports : List Entry} {a b : List (Option Plan)} (rows : Rows base exports a) (like : b.map strip = a.map strip) :
    Rows base exports b := by
  have turn {x y : List (Option Plan)} (like : x.map strip = y.map strip) {i : Nat} {g : Plan} (there : x[i]? = some (some g)) :
      ∃ g', y[i]? = some (some g') ∧ strip (some g) = strip (some g') := by
    have := congrArg (fun l : List _ => l[i]?) like
    simp only [List.getElem?_map,there,Option.map_some] at this
    cases found : y[i]? with
    | none => simp [found] at this
    | some o =>
      cases o with
      | none => simp [found,strip] at this
      | some g' => exact ⟨g',rfl,by simpa [found] using this⟩
  have stands {g g' : Plan} {e : Entry} (like : strip (some g) = strip (some g')) (h : Stands g e) : Stands g' e := by
    obtain ⟨n,d⟩ := g
    obtain ⟨n',d'⟩ := g'
    obtain ⟨one,two⟩ := h
    cases d <;> cases d' <;> simp [strip] at like <;> obtain ⟨rfl,rfl⟩ := like <;> exact ⟨one,two⟩
  refine ⟨rows.low,fun e mem => ?_,fun i g there => ?_,rows.once⟩
  · obtain ⟨g,there,h⟩ := rows.all e mem
    obtain ⟨g',there,like⟩ := turn like.symm there
    exact ⟨g',there,stands like h⟩
  · obtain ⟨g',there,like⟩ := turn like there
    obtain ⟨e,mem,at_,h⟩ := rows.used i g' there
    exact ⟨e,mem,at_,stands like.symm h⟩

/-- **What a plan says.** -/
structure Planned (exports : List Entry) (dll : List Std.U8) (repeats : Bool) (ed : Edata (Slice Std.U8)) : Prop where
  rows : Rows ed.base_ordinal.val exports ed.functions.val
  names : ∃ named : List Entry, named.Perm (exports.filter fun e => !e.noname) ∧
    (named.Pairwise fun a b => ¬ spelled (bytes b) < spelled (bytes a)) ∧
    (repeats = false → named.Pairwise fun a b => spelled (bytes a) < spelled (bytes b)) ∧
    ed.names.val.map (fun n => (n.name.val,n.ordinal_index.val)) = named.map fun e => (bytes e,e.ordinal.val-ed.base_ordinal.val)
  laid : ∃ a b c, Laid id ed a b c
  title : ed.dllname.bytes.val = dll

/-- **The planner.** Rust's slices are shorter than 2^63. -/
theorem plan_ok {first : Bool} {exports : Slice Entry} {dll : Slice Std.U8} {repeats : Bool} {ed} (short : dll.val.length < 2^63)
    (ran : plan_inner first exports dll repeats = ok (.Ok ed)) : Planned exports.val dll.val repeats ed := by
  unfold plan_inner at ran
  obtain ⟨⟨base,count⟩,range,ran⟩ := bound ran
  have range := range_ok range
  obtain ⟨r1,go,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨slots,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  obtain ⟨rows,size⟩ := slots_ok (fun e mem => (range.1 e mem).1) go
  obtain ⟨i,start,ran⟩ := bound ran
  obtain ⟨f,kept,ran⟩ := bound ran
  obtain ⟨v,made,ran⟩ := bound ran
  obtain ⟨⟨s,back⟩,view,ran⟩ := bound ran
  cases same view
  obtain ⟨s1,sorted,ran⟩ := bound ran
  obtain ⟨perm,order⟩ := named_ok start kept made sorted
  have shown (s : Slice Entry) : (alloc.vec.Vec.deref ⟨s⟩).val = s.val := PeBytes.viewed _
  have counted (s : Slice Entry) : (alloc.vec.Vec.len (⟨s⟩ : alloc.vec.Vec Entry)).val = s.val.length := rfl
  dsimp only at ran
  obtain ⟨r1,go,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨_,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  have strict : repeats = false → s1.val.Pairwise fun a b => spelled (bytes a) < spelled (bytes b) := fun not_ =>
    strictly order (by have := repeats_ok go not_; rwa [shown] at this)
  obtain ⟨r1,eat,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨eat_off,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  have eat : eat_off.val = if first then 40+dll.val.length+1 else 40 := by
    unfold address_table_offset at eat
    cases first
    · cases same eat; rfl
    · exact after_ok eat
  have near : eat_off.val < 2^63+100 := by rw [eat]; split <;> omega
  have less : s1.val.length ≤ 65536 := by
    rw [perm.length_eq]; exact Nat.le_trans (List.length_filter_le _ _) (few rows.once)
  dsimp only at ran
  obtain ⟨i1,go,ran⟩ := bound ran
  cases same go
  obtain ⟨i2,go,ran⟩ := bound ran
  have e2 := times64 (by first | exact .inl go | exact .inr go) (by rw [ParseRun.widened64]; change 4*_ < _; omega)
  obtain ⟨nameptr,go,ran⟩ := bound ran
  rw [ParseRun.widened64] at e2
  replace e2 : i2.val = 4*count.val := e2
  have e3 := plus64 (by first | exact .inl go | exact .inr go) (by omega)
  obtain ⟨i4,go,ran⟩ := bound ran
  cases same go
  obtain ⟨i5,go,ran⟩ := bound ran
  have e5 := times64 (by first | exact .inl go | exact .inr go) (by rw [ParseRun.widened64,counted]; change 4*_ < _; omega)
  rw [ParseRun.widened64,counted] at e5
  replace e5 : i5.val = 4*s1.val.length := e5
  obtain ⟨ord,go,ran⟩ := bound ran
  have e6 := plus64 (by first | exact .inl go | exact .inr go) (by omega)
  obtain ⟨i7,go,ran⟩ := bound ran
  cases same go
  obtain ⟨i8,go,ran⟩ := bound ran
  have e8 := times64 (by first | exact .inl go | exact .inr go) (by rw [ParseRun.widened64,counted]; change 2*_ < _; omega)
  rw [ParseRun.widened64,counted] at e8
  replace e8 : i8.val = 2*s1.val.length := e8
  obtain ⟨strings,go,ran⟩ := bound ran
  have e9 := plus64 (by first | exact .inl go | exact .inr go) (by omega)
  obtain ⟨r1,go,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨⟨names,forwards⟩,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  obtain ⟨named,strung⟩ := names_ok (fun e mem => by
    rw [shown] at mem
    have mem := (List.mem_filter.mp (perm.subset mem)).1
    obtain ⟨g,there,stands⟩ := rows.all e mem
    exact ⟨rows.low e mem,g,by rw [PeBytes.viewed]; exact there,stands.named⟩) go
  rw [shown] at named
  dsimp only at ran
  obtain ⟨⟨s5,back1⟩,view,ran⟩ := bound ran
  cases same view
  obtain ⟨⟨r4,s6⟩,go,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨last,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  obtain ⟨like,strung'⟩ := forwards_ok go
  replace like : s6.val.map strip = slots.val.map strip := like
  have back_ : (⟨s6⟩ : alloc.vec.Vec (Option Plan)).val = s6.val := rfl
  obtain ⟨r1,go,ran⟩ := bound ran
  obtain ⟨cf,branch,ran⟩ := bound ran
  rcases branched.mp branch with ⟨⟨dll_off,size_⟩,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
  swap; · exact (ParseRun.residual ran).elim
  have library : if first then dll_off.val = 40 ∧ size_.val = last.val else dll_off.val = last.val ∧ size_.val = last.val+dll.val.length+1 := by
    unfold place_dll_name at go
    cases first
    · obtain ⟨r,after,go⟩ := bound go
      obtain ⟨cf,branch,go⟩ := bound go
      rcases branched.mp branch with ⟨_,rfl,rfl⟩ | ⟨x,rfl,rfl⟩
      · cases same go; exact ⟨rfl,after_ok after⟩
      · exact (ParseRun.residual go).elim
    · cases same go; exact ⟨rfl,rfl⟩
  obtain ⟨title,go,ran⟩ := bound ran
  cases same ran
  have title_ : title.bytes.val = dll.val := by
    change bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from dll = _ at go
    unfold bstr.bstring.BString.Insts.CoreConvertFromSharedASliceU8.from at go
    obtain ⟨v,copy,go⟩ := bound go
    cases same go
    exact copied copy
  have len : s6.val.length = count.val := by
    have := congrArg List.length like
    simpa [size] using this
  have len' : names.val.length = s1.val.length := by
    have := congrArg List.length named
    simpa using this
  refine ⟨rows_strip rows (by dsimp only; rw [back_]; exact like),⟨s1.val,perm,order,strict,named⟩,⟨strings.val,forwards.val,last.val,?_⟩,title_⟩
  refine ⟨rfl,?_,?_,?_,?_,strung,by dsimp only; rw [back_]; exact strung'⟩
  · dsimp only
    rw [title_]
    cases first
    · exact .inr ⟨eat,library.1,library.2⟩
    · exact .inl ⟨library.1,eat,library.2⟩
  · dsimp only; rw [back_,len]; omega
  · dsimp only; rw [len']; omega
  · dsimp only; rw [len']; omega

#print axioms forwards_ok
#print axioms plan_ok
end ExportPlan
