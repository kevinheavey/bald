import WasmReorder

/-! The rows by which the archive replay knows a file's symbols (`bald_wasm_resolution::rows::record`): one for each symbol that other
files see, in their order. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmRows
open WasmWinner (Object index_slice index_vec index_mut_vec)
open WasmPermute (next_enum)
open WasmReorder (Sym Syms symsOf)
set_option linter.unusedSectionVars false
-- The overflow modes differ in one step.
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
variable {σ : Type} [Foreign σ] [Calls σ]

def undefined (s : WasmWinner.Symbol) : Bool := decide (s.flags.val &&& 0x10 ≠ 0)
/-- Others see an undefined symbol, and a definition that is neither local nor a section. -/
def seen (s : WasmWinner.Symbol) : Bool := undefined s || (decide (s.flags.val &&& 3 ≠ 2) && decide (s.kind.val ≠ 3))

/-- Whoever numbers the names of an object keeps their numbers. `P m i z` says that number `i` stands for the name `z`, and `I m k` is what the
numbers need when it is the turn of symbol `k`. -/
structure Fair {N K E : Type} (inst : rows.Numbers N K E) (n : N) (o : Object) (P : K → Nat → Str → Prop) (I : K → Nat → Prop) : Prop where
  /-- A row has room for 32 bits of the number. -/
  wrap : ∀ {m i z}, P m i z → P m (i % 2^32) z
  skip : ∀ {m k s}, I m k → o.symbols.val[k]? = some s → seen s = false → I m (k+1)
  reference : ∀ {m k s id m'}, I m k → o.symbols.val[k]? = some s → undefined s = true → inst.reference n m s = ok (.Ok id,m') →
    P m' id.val s.«name» ∧ (∀ i z, P m i z → P m' i z) ∧ I m' (k+1)
  definition : ∀ {m k s i d id m'}, I m k → o.symbols.val[k]? = some s → undefined s = false → seen s = true →
    bald_wasm_object.object.Object.discarded o s = ok d → i.val = k → inst.definition n m s i d = ok (.Ok id,m') →
    P m' id.val s.«name» ∧ (∀ i z, P m i z → P m' i z) ∧ I m' (k+1)

/-- What a row says of the symbol with number `k`. -/
structure Row {N : Type} (P : N → Nat → Str → Prop) (m : N) (o : Object) (x : Sym) (e : WasmWinner.Symbol × Nat) : Prop where
  number : P m x.id.val e.1.«name»
  index : x.index.val = e.2
  definition : x.definition = !undefined e.1
  weak : x.weak = decide (e.1.flags.val &&& 3 = 1)
  grouped : if undefined e.1 = true then x.grouped = false else bald_wasm_object.object.Object.grouped o e.1 = ok x.grouped

def seenOf (o : Object) : List (WasmWinner.Symbol × Nat) := o.symbols.val.zipIdx.filter fun e => seen e.1

/-- Files that were recorded before keep their rows. -/
def Sound (t : Syms) : Prop := ∀ (f : Nat) r, t.ranges.val[f]? = some r → r.1.val ≤ r.2.val ∧ r.2.val ≤ t.symbols.val.length

theorem Row.later {N : Type} {P : N → Nat → Str → Prop} {m m' : N} {o x e} (h : Row P m o x e) (more : ∀ i z, P m i z → P m' i z) : Row P m' o x e :=
  ⟨more _ _ h.number,h.index,h.definition,h.weak,h.grouped⟩

theorem weak_is {s : WasmWinner.Symbol} {b} (run : bald_wasm_object.object.Symbol.weak s = ok b) : b = decide (s.flags.val &&& 3 = 1) := by
  rw [Bool.eq_iff_iff,decide_eq_true_eq]; exact WasmWinner.weak_exact run

theorem narrowed {x : Std.Usize} {y : Std.U32} (h : lift (UScalar.cast .U32 x) = ok y) (small : x.val < 2^32) : y.val = x.val := by
  rw [← same h,UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt small

theorem cut_ {x : Std.Usize} {y : Std.U32} (h : lift (UScalar.cast .U32 x) = ok y) : y.val = x.val % 2^32 := by
  rw [← same h,UScalar.cast_val_eq]; rfl

theorem push_exact {f f' : bald_wasm_load_symbols.FileSymbols} {x : Sym} {back} (run : bald_wasm_load_symbols.FileSymbols.push f x = ok (f',back))
    (room : f.symbols.symbols.val.length + 1 < 2^32) : f'.file = f.file ∧ f'.symbols.symbols.val = f.symbols.symbols.val ++ [x] ∧
      (∃ r r' : Std.U32 × Std.U32, f.symbols.ranges.val[f.file.val]? = some r ∧ f'.symbols.ranges.val = f.symbols.ranges.val.set f.file.val r' ∧ r'.1 = r.1 ∧
        r'.2.val = f.symbols.symbols.val.length + 1) ∧ ∀ g, back g = {f with symbols := g.symbols} := by
  unfold bald_wasm_load_symbols.FileSymbols.push at run
  obtain ⟨v,push,run⟩ := bind_ok.mp run
  have push := PartialLoop.pushed _ push
  obtain ⟨⟨p,put⟩,got,run⟩ := bind_ok.mp run
  obtain ⟨here,put⟩ := index_mut_vec got
  obtain ⟨n,cast_,run⟩ := bind_ok.mp run
  have len : (alloc.vec.Vec.len v).val = f.symbols.symbols.val.length + 1 := by
    have : (alloc.vec.Vec.len v).val = v.val.length := rfl
    rw [this,push]; simp
  have n_ := narrowed cast_ (by rw [len]; exact room)
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  exact ⟨rfl,push,⟨p,(p.1,n),here,put _,rfl,n_.trans len⟩,fun _ => rfl⟩

/-- The rows of a file as `Symbols::get` reads them. -/
def rangeOf (t : Syms) (f : Nat) : Std.U32 × Std.U32 := (t.ranges.val[f]?).getD (0#u32,0#u32)

theorem symsOf_is (t : Syms) (f : Nat) : symsOf t f = t.symbols.val.slice (rangeOf t f).1.val (rangeOf t f).2.val := rfl

theorem start_exact {t : Syms} {f : Std.Usize} {fs back} (run : bald_wasm_load_symbols.Symbols.start t f = ok (fs,back)) (room : t.symbols.val.length < 2^32) :
    fs.file = f ∧ fs.symbols.symbols = t.symbols ∧ (∃ r : Std.U32 × Std.U32, fs.symbols.ranges.val[f.val]? = some r ∧ r.1.val = t.symbols.val.length ∧
      r.2.val = t.symbols.val.length) ∧ (∀ g : Nat, g ≠ f.val → rangeOf fs.symbols g = rangeOf t g) ∧ ∀ g, back g = g.symbols := by
  unfold bald_wasm_load_symbols.Symbols.start at run
  obtain ⟨v,grown,run⟩ := bind_ok.mp run
  obtain ⟨n,cast_,run⟩ := bind_ok.mp run
  have n_ := narrowed cast_ room
  obtain ⟨⟨r,put⟩,got,run⟩ := bind_ok.mp run
  obtain ⟨here,put⟩ := index_mut_vec got
  have grown : ∀ g : Nat, (v.val[g]?).getD (0#u32,0#u32) = rangeOf t g := by
    intro g
    unfold rangeOf
    rcases tested grown with ⟨short,grown⟩ | ⟨long,grown⟩
    · obtain ⟨n,sum,grown⟩ := bind_ok.mp grown
      have sum := WasmWinner.next_size (by first | exact .inl sum | exact .inr sum)
      have short : t.ranges.val.length ≤ f.val := by simpa using short
      have : v.val = t.ranges.val.resize n (0#u32,0#u32) := by
        have := alloc.vec.Vec.resize_spec (core.clone.CloneTuple2 core.clone.CloneU32 core.clone.CloneU32) t.ranges n (0#u32,0#u32)
          (by simp [core.clone.CloneTuple2.clone])
        rw [grown] at this
        simpa using this
      have lt := (List.getElem?_eq_some_iff.mp here).1
      rw [this,List.resize_length] at lt
      have sum := sum.resolve_right (by omega)
      rw [this,List.resize,List.take_of_length_le (by omega),ite_eq_left (Nat.zero_le _)]
      by_cases c : g < t.ranges.val.length
      · rw [List.getElem?_append_left c]
      · rw [List.getElem?_append_right (by omega),List.getElem?_replicate,List.getElem?_eq_none (by omega : t.ranges.val.length ≤ g)]
        split <;> rfl
    · rw [same grown]
  have := same run
  simp only [Prod.mk.injEq] at this
  obtain ⟨rfl,rfl⟩ := this
  refine ⟨rfl,rfl,⟨(n,n),?_,n_,n_⟩,fun g ne => ?_,fun _ => rfl⟩
  · simp only
    rw [put,List.getElem?_set,ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp here).1]
  · unfold rangeOf
    simp only
    rw [put,List.getElem?_set,ite_eq_right (Ne.symm ne)]
    exact grown g

/-- What the loop has recorded after `k` symbols. -/
structure Made {N : Type} (P : N → Nat → Str → Prop) (t : Syms) (o : Object) (f : Nat) (k : Nat) (m : N) (s : Syms) : Prop where
  new : ∃ new : List Sym, s.symbols.val = t.symbols.val ++ new ∧ List.Forall₂ (Row P m o) new ((o.symbols.val.take k).zipIdx.filter fun e => seen e.1) ∧
    ∃ r, s.ranges.val[f]? = some r ∧ r.1.val = t.symbols.val.length ∧ r.2.val = t.symbols.val.length + new.length
  others : ∀ g : Nat, g ≠ f → rangeOf s g = rangeOf t g

theorem undefined_is {s : WasmWinner.Symbol} {b} (run : bald_wasm_object.object.Symbol.undefined s = ok b) : b = undefined s := by
  obtain ⟨i,e,run⟩ := bind_ok.mp run
  cases same e
  rw [← same run]
  have low : (s.flags &&& 16#u32).val = s.flags.val &&& 0x10 := by simp
  unfold undefined
  rw [Bool.eq_iff_iff,bne_iff_ne,decide_eq_true_eq,← low]
  exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩

theorem local_is {s : WasmWinner.Symbol} {b} (run : bald_wasm_object.object.Symbol.local s = ok b) : b = decide (s.flags.val &&& 3 = 2) := by
  obtain ⟨i,e,run⟩ := bind_ok.mp run
  cases same e
  rw [← same run,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact WasmWinner.low_bits (n := 2#u32)

section
variable {N : Type} {P : N → Nat → Str → Prop} {t : Syms} {o : Object} {f k : Nat} {m m' : N} {s : Syms}

theorem step_list {x : WasmWinner.Symbol} (hx : o.symbols.val[k]? = some x) :
    ((o.symbols.val.take (k+1)).zipIdx.filter fun e => seen e.1) = ((o.symbols.val.take k).zipIdx.filter fun e => seen e.1) ++ if seen x = true then [(x,k)] else [] := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  have long : (o.symbols.val.take k).length = k := by rw [List.length_take]; omega
  rw [List.take_add_one,hx,Option.toList_some,List.zipIdx_append,List.filter_append,long]
  cases h : seen x <;> simp [h]

/-- A symbol that nobody else sees has no row. -/
theorem Made.skip (h : Made P t o f k m s) {x : WasmWinner.Symbol} (hx : o.symbols.val[k]? = some x) (no : seen x = false) : Made P t o f (k+1) m s := by
  obtain ⟨new,a,b,c⟩ := h.new
  exact ⟨⟨new,a,by rw [step_list hx,no]; simpa using b,c⟩,h.others⟩

/-- Any other has one. -/
theorem Made.push (h : Made P t o f k m s) (more : ∀ i z, P m i z → P m' i z) {x : WasmWinner.Symbol} (hx : o.symbols.val[k]? = some x) (yes : seen x = true)
    {fs' : bald_wasm_load_symbols.FileSymbols} {file : Std.Usize} (file_ : file.val = f) {y : Sym} {back} (run : bald_wasm_load_symbols.FileSymbols.push ⟨s,file⟩ y = ok (fs',back))
    (room : t.symbols.val.length + o.symbols.val.length < 2^32) (row : Row P m' o y (x,k)) :
    Made P t o f (k+1) m' fs'.symbols ∧ fs'.file = file ∧ ∀ g, back g = ⟨g.symbols,file⟩ := by
  have lt := (List.getElem?_eq_some_iff.mp hx).1
  obtain ⟨new,a,b,r,at_,r1,r2⟩ := h.new
  have few : new.length ≤ k := by
    rw [b.length_eq]
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_zipIdx,List.length_take]; omega
  obtain ⟨e1,e2,⟨q,q',hq,e3,e4,e5⟩,e6⟩ := push_exact run (by simp only; rw [a,List.length_append]; omega)
  simp only at e1 e2 hq e3 e5 e6
  rw [file_] at hq e3
  rw [at_] at hq; cases hq
  refine ⟨⟨⟨new ++ [y],by rw [e2,a,List.append_assoc],?_,q',?_,by rw [e4]; exact r1,by rw [e5,a]; simp; omega⟩,fun g ne => ?_⟩,e1,e6⟩
  · rw [step_list hx,ite_eq_left yes]
    exact List.rel_append (b.imp fun _ _ h => h.later more) (.cons row .nil)
  · rw [e3,List.getElem?_set,ite_eq_left rfl,ite_eq_left (List.getElem?_eq_some_iff.mp at_).1]
  · unfold rangeOf
    rw [e3,List.getElem?_set,ite_eq_right (Ne.symm ne)]
    exact h.others g ne

theorem Made.finish (h : Made P t o f k m s) (all : o.symbols.val.length ≤ k) (sound : ∀ g : Nat, g ≠ f → (rangeOf t g).2.val ≤ t.symbols.val.length) :
    List.Forall₂ (Row P m o) (symsOf s f) (seenOf o) ∧ (∀ g : Nat, g ≠ f → symsOf s g = symsOf t g) ∧ (∀ g : Nat, (rangeOf s g).2.val ≤ s.symbols.val.length) := by
  obtain ⟨new,a,b,r,at_,r1,r2⟩ := h.new
  rw [List.take_of_length_le all] at b
  have here : rangeOf s f = r := by unfold rangeOf; rw [at_]; rfl
  refine ⟨?_,fun g ne => ?_,fun g => ?_⟩
  · rw [symsOf_is,here,a,r1,r2]
    have : (t.symbols.val ++ new).slice t.symbols.val.length (t.symbols.val.length + new.length) = new := by simp [List.slice]
    rw [this]; exact b
  · rw [symsOf_is,symsOf_is,h.others g ne,a]
    have := sound g ne
    unfold List.slice
    by_cases c : (rangeOf t g).1.val ≤ (rangeOf t g).2.val
    · rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by rw [List.length_drop]; omega)]
    · rw [Nat.sub_eq_zero_of_le (by omega)]; simp
  · by_cases e : g = f
    · rw [e,here,r2,a,List.length_append]
    · rw [h.others g e,a,List.length_append]
      have := sound g e
      omega
end

/-- **Bald records one row for each symbol of the file that others see,** in their order, and leaves the rows of other files alone. -/
theorem rows_exact {N K E : Type} {inst : rows.Numbers N K E} {n : N} {P : K → Nat → Str → Prop} {I : K → Nat → Prop} {t t' : Syms} {os : Slice Object}
    {f : Std.Usize} {m m' : K} (run : rows.record inst m t os f n = ok (.Ok (),m',t')) (sound : ∀ g : Nat, g ≠ f.val → (rangeOf t g).2.val ≤ t.symbols.val.length)
    {o : Object} (fair : Fair inst n o P I) (begin_ : I m 0) (ho : os.val[f.val]? = some o) (room : t.symbols.val.length + o.symbols.val.length < 2^32) :
    List.Forall₂ (Row P m' o) (symsOf t' f.val) (seenOf o) ∧ (∀ g : Nat, g ≠ f.val → symsOf t' g = symsOf t g) ∧ (∀ i z, P m i z → P m' i z) ∧
      (∀ g : Nat, (rangeOf t' g).2.val ≤ t'.symbols.val.length) ∧ I m' o.symbols.val.length := by
  unfold rows.record at run
  obtain ⟨⟨fs,back⟩,start,run⟩ := bind_ok.mp run
  obtain ⟨s1,s2,s3,s4,s5⟩ := start_exact start (by omega)
  obtain ⟨o',ho',run⟩ := bind_ok.mp run
  have : o' = o := Option.some.inj ((index_slice ho').symm.trans ho)
  subst this
  obtain ⟨it,i1,run⟩ := bind_ok.mp run
  cases same i1
  obtain ⟨en,i1,run⟩ := bind_ok.mp run
  cases same i1
  have syms_ : (alloc.vec.Vec.deref o'.symbols).val = o'.symbols.val := by simp [alloc.vec.Vec.deref]
  unfold rows.record_loop at run
  refine PartialLoop.returns (inv := fun x : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter WasmWinner.Symbol) × (Syms → Syms) × K × Syms × Std.Usize =>
      ∃ k, x.1.iter = ⟨alloc.vec.Vec.deref o'.symbols,k⟩ ∧ x.1.count.val = k ∧ (∀ s, x.2.1 s = s) ∧ Made P t o' f.val k x.2.2.1 x.2.2.2.1 ∧ x.2.2.2.2 = f ∧
        (∀ i z, P m i z → P x.2.2.1 i z) ∧ I x.2.2.1 k ∧ k ≤ o'.symbols.val.length)
    (post := fun r : core.result.Result Unit E × K × Syms => r.1 = .Ok () →
      List.Forall₂ (Row P r.2.1 o') (symsOf r.2.2 f.val) (seenOf o') ∧ (∀ g : Nat, g ≠ f.val → symsOf r.2.2 g = symsOf t g) ∧ (∀ i z, P m i z → P r.2.1 i z) ∧
        (∀ g : Nat, (rangeOf r.2.2 g).2.val ≤ r.2.2.symbols.val.length) ∧ I r.2.1 o'.symbols.val.length)
    ?_ ⟨0,rfl,rfl,fun _ => rfl,⟨⟨[],by rw [s2]; simp,by simp,s3⟩,s4⟩,s1,fun _ _ h => h,begin_,Nat.zero_le _⟩ run rfl
  rintro ⟨⟨it,c⟩,b,m1,s,file⟩ r ⟨k,rfl,c_,id_,made,rfl,more,turn,upto⟩ one
  simp only at c_ id_ made more one
  unfold rows.record_loop.body at one
  obtain ⟨⟨q,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨x,c',at_,rfl,rfl,c2⟩
  · cases same one
    intro _
    simp only
    rw [s5]
    simp only
    rw [id_]
    obtain ⟨a1,a2,a3⟩ := made.finish (by rw [← syms_]; exact full) sound
    have : k = o'.symbols.val.length := by rw [← syms_] at upto ⊢; exact Nat.le_antisymm upto full
    exact ⟨a1,a2,more,a3,this ▸ turn⟩
  · rw [syms_] at at_
    simp only at one
    obtain ⟨b1,u,one⟩ := bind_ok.mp one
    have u := undefined_is u
    have lt := (List.getElem?_eq_some_iff.mp at_).1
    rcases tested one with ⟨y,one⟩ | ⟨n,one⟩
    · have un : undefined x = true := by rw [← u]; exact y
      obtain ⟨⟨res,m2⟩,call,one⟩ := bind_ok.mp one
      obtain ⟨cf,br,one⟩ := bind_ok.mp one
      cases res with
      | Err e =>
        cases same br
        obtain ⟨r1,res_,one⟩ := bind_ok.mp one
        cases same one
        intro e; simp only at e; subst e
        exact (residual res_).elim
      | Ok id =>
        obtain ⟨p1,p2,p3⟩ := fair.reference turn at_ un call
        cases same br
        obtain ⟨y1,new_,one⟩ := bind_ok.mp one
        obtain ⟨w,weak_,one⟩ := bind_ok.mp one
        obtain ⟨y2,with_,one⟩ := bind_ok.mp one
        obtain ⟨⟨fs',pb⟩,push,one⟩ := bind_ok.mp one
        cases same one
        obtain ⟨i1,cast1,new_⟩ := bind_ok.mp new_
        obtain ⟨i2,cast2,new_⟩ := bind_ok.mp new_
        cases same new_
        cases same with_
        have row : Row P m2 o' ⟨i1,i2,false,w,false⟩ (x,k) :=
          ⟨by rw [cut_ cast1]; exact fair.wrap p1,by rw [narrowed cast2 (by omega)]; exact c_,by simp [un],weak_is weak_,by simp [un]⟩
        obtain ⟨n1,n2,n3⟩ := made.push p2 at_ (by simp [seen,un]) rfl push room row
        exact ⟨k+1,rfl,c2,fun s => by simp only; rw [n3]; exact id_ _,n1,n2,fun i z h => p2 i z (more i z h),p3,lt⟩
    · have un : undefined x = false := by rw [← u]; simpa using n
      obtain ⟨b2,l,one⟩ := bind_ok.mp one
      have l := local_is l
      rcases tested one with ⟨y,one⟩ | ⟨n2,one⟩
      · cases same one
        exact ⟨k+1,rfl,c2,id_,made.skip at_ (by simp [seen,un,← l,y]),rfl,more,fair.skip turn at_ (by simp [seen,un,← l,y]),lt⟩
      · rcases tested one with ⟨sec,one⟩ | ⟨sec,one⟩
        · obtain ⟨o1,ho1,one⟩ := bind_ok.mp one
          have : o1 = o' := Option.some.inj ((index_slice ho1).symm.trans ho)
          subst this
          obtain ⟨d,dis,one⟩ := bind_ok.mp one
          obtain ⟨⟨res,m2⟩,call,one⟩ := bind_ok.mp one
          obtain ⟨cf,br,one⟩ := bind_ok.mp one
          cases res with
          | Err e =>
            cases same br
            obtain ⟨r1,res_,one⟩ := bind_ok.mp one
            cases same one
            intro e; simp only at e; subst e
            exact (residual res_).elim
          | Ok id =>
            have kind_ : x.kind.val ≠ 3 := fun e => (by simpa using sec : x.kind ≠ 3#u8) (UScalar.eq_of_val_eq e)
            have see : seen x = true := by simp [seen,un,kind_]; simpa [l] using n2
            obtain ⟨p1,p2,p3⟩ := fair.definition turn at_ un see dis c_ call
            cases same br
            obtain ⟨y1,new_,one⟩ := bind_ok.mp one
            obtain ⟨w,weak_,one⟩ := bind_ok.mp one
            obtain ⟨y2,with_,one⟩ := bind_ok.mp one
            obtain ⟨gr,grouped_,one⟩ := bind_ok.mp one
            obtain ⟨y3,with2,one⟩ := bind_ok.mp one
            obtain ⟨⟨fs',pb⟩,push,one⟩ := bind_ok.mp one
            cases same one
            obtain ⟨i1,cast1,new_⟩ := bind_ok.mp new_
            obtain ⟨i2,cast2,new_⟩ := bind_ok.mp new_
            cases same new_
            cases same with_
            cases same with2
            have row : Row P m2 o1 ⟨i1,i2,true,w,gr⟩ (x,k) :=
              ⟨by rw [cut_ cast1]; exact fair.wrap p1,by rw [narrowed cast2 (by omega)]; exact c_,by simp [un],weak_is weak_,by simp [un,grouped_]⟩
            obtain ⟨n1,n2',n3⟩ := made.push p2 at_ see rfl push room row
            exact ⟨k+1,rfl,c2,fun s => by simp only; rw [n3]; exact id_ _,n1,n2',fun i z h => p2 i z (more i z h),p3,lt⟩
        · cases same one
          have kind_ : x.kind.val = 3 := by
            simpa using sec
          exact ⟨k+1,rfl,c2,id_,made.skip at_ (by simp [seen,un,kind_]),rfl,more,fair.skip turn at_ (by simp [seen,un,kind_]),lt⟩

#print axioms rows_exact
end WasmRows
