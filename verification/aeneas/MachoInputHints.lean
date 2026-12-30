import MachoInputNumbers
import MachoInputSections
import MachoLinkBaldRest

/-! The optimization hints of an object. -/
open Aeneas Aeneas.Std Result LinkBytes ParseRun ControlFlow bald_macho_atoms
open CoreLink (getUnsigned)
open Stub (field)
open MachoLink.Bald (Numbers Hinted usable)
open bald_macho_atoms.bald_macho_read
open bald_macho_atoms.bald_macho_read.hints (MachoLoh)
namespace MachoInput
variable {σ : Type} [Foreign σ] [Calls σ]
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-- Numbers of a part of the file that starts at `s`. -/
theorem unsigned_drop (l : List Std.U8) (s p bits : Nat) : (getUnsigned bits (bytes (l.drop s)) p).toOption = (getUnsigned bits (bytes l) (s+p)).toOption.map fun (v,q) => (v,q-s) := by
  rw [bald_binary_read.reference_leading,bald_binary_read.reference_leading,List.drop_drop,Option.map_map]
  congr 1
  funext ⟨v,n⟩
  simp only [Function.comp]
  congr 1; omega

theorem got_option {α ε : Type} {r : Except ε α} {a : α} : r.toOption = some a ↔ r = .ok a := by cases r <;> simp [Except.toOption]

/-- One number of a table, for both. -/
theorem uleb_table {d s : Slice Std.U8} {stop p q : Std.Usize} {start size k : Nat} {v} (room : start+size ≤ d.val.length) (stop_ : stop.val = start+size) (p_ : p.val = start+k)
    (cut : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8) d { «end» := stop } = ok s) (h : bald_macho_atoms.bald_binary_read.leb128.read_uleb128 s p = ok (.Ok v,q)) :
    ∃ n, q.val = start+n ∧ k < n ∧ n ≤ size ∧ MachoLink.Image.uleb (bytes (field d.val start size)) (bytes (field d.val start size)).size k = .ok (v.val,n) := by
  have part : s.val = d.val.take (start+size) := by
    simp only [core.slice.index.Slice.index,core.slice.index.SliceIndexRangeToUsizeSlice.index] at cut
    split at cut
    · cases same cut; simp [List.slice,stop_]
    · exact (failed cut).elim
  obtain ⟨read,up,within_⟩ := uleb_ok h
  have long : s.val.length = start+size := by rw [part,List.length_take]; omega
  have table : field d.val start size = s.val.drop start := by rw [part]; simp [field,List.drop_take]
  refine ⟨q.val-start,by omega,by omega,by omega,?_⟩
  have here := unsigned_drop s.val start k 64
  rw [← p_,read,← table] at here
  have here := got_option.mp here
  unfold MachoLink.Image.uleb CoreLink.Get.within
  rw [here]
  have size_ : (bytes (field d.val start size)).size = size := by simp [field_length room]
  show (CoreLink.require _ _ >>= fun _ => _) = _
  rw [size_]
  have : q.val-start ≤ size := by omega
  simp [CoreLink.require,this]

theorem uleb_end {t : ByteArray} {r} (h : MachoLink.Image.uleb t t.size t.size = .ok r) : False := by
  unfold MachoLink.Image.uleb CoreLink.Get.within at h
  obtain ⟨x,h,_⟩ := CoreLink.bind_ok.mp h
  rw [CoreLink.getUnsigned_step] at h
  simp at h

/-- The number that Bald takes next. -/
theorem taken_ok {d : Slice Std.U8} {stop p q : Std.Usize} {start size k : Nat} {r cf} (room : start+size ≤ d.val.length) (stop_ : stop.val = start+size) (p_ : p.val = start+k)
    (h : hints.decode.closure.Insts.CoreOpsFunctionFnTupleMut5UsizeResultU64Error.call (σ := σ) (d,stop) p = ok (r,q)) (tried : core.result.Result.Insts.CoreOpsTry.branch r = ok cf) :
    (∃ v n, r = .Ok v ∧ cf = .Continue v ∧ q.val = start+n ∧ k < n ∧ n ≤ size ∧ MachoLink.Image.uleb (bytes (field d.val start size)) (bytes (field d.val start size)).size k = .ok (v.val,n)) ∨
      ∃ e, cf = .Break (.Err e) := by
  rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exact .inr ⟨e,rfl⟩
  unfold hints.decode.closure.Insts.CoreOpsFunctionFnTupleMut5UsizeResultU64Error.call at h
  try dsimp only at h
  peel h with s cut
  two h with r1 q1 read
  peel h with r2 back
  cases same h
  obtain rfl := mapped back
  obtain ⟨n,a,b,c,e⟩ := uleb_table room stop_ p_ cut read
  exact .inl ⟨v,n,rfl,rfl,a,b,c,e⟩

/-- The first three arguments. -/
def Firsts (args : List Std.U64) (l : List Nat) : Prop := args.length = 3 ∧ ∀ (j : Nat) x, args[j]? = some x → x.val = (l[j]?).getD 0

theorem places_ok {d : Slice Std.U8} {stop p pos : Std.Usize} {start size k count e : Nat} {args args' : Std.Array Std.U64 3#usize} {places : List Nat} {last : Std.Usize} (room : start+size ≤ d.val.length) (stop_ : stop.val = start+size)
    (p_ : p.val = start+k) (last_ : last.val = count) (numbers : Numbers (bytes (field d.val start size)) k count places e) (empty : Firsts args.val [])
    (h : hints.decode_loop0_loop0 (σ := σ) { start := 0#usize, «end» := last } stop p d args = ok (pos,args',none)) : pos.val = start+e ∧ k ≤ e ∧ (k ≤ size → e ≤ size) ∧ Firsts args'.val places := by
  unfold hints.decode_loop0_loop0 at h
  refine loop_ok (Inv := fun x => x.1.end = last ∧ x.1.start.val ≤ count ∧ ∃ c done rest, x.2.1.val = start+c ∧ k ≤ c ∧ (k ≤ size → c ≤ size) ∧ Numbers (bytes (field d.val start size)) c (count-x.1.start.val) rest e ∧ places = done++rest ∧ done.length = x.1.start.val ∧ Firsts x.2.2.val done)
    (left := fun x => x.1.end.val - x.1.start.val) (Post := fun x => x.2.2 = none → x.1.val = start+e ∧ k ≤ e ∧ (k ≤ size → e ≤ size) ∧ Firsts x.2.1.val places) ?_ ?_ _ _
    ⟨rfl,Nat.zero_le _,k,[],places,p_,Nat.le_refl _,id,by simpa using numbers,rfl,rfl,empty⟩ h rfl
  · rintro ⟨it,p,args⟩ ⟨it',p',args'⟩ ⟨end_,low,c,done_,rest,pc,kc,cs,numbers,split_,long,first⟩ run
    dsimp only at end_ low pc numbers split_ long first ⊢
    unfold hints.decode_loop0_loop0.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
    try dsimp only at run e1 s1 lt
    two run with r p1 one
    peel run with cf tried
    rcases taken_ok room stop_ pc one tried with ⟨v,n,rfl,rfl,q_,up,ns,read⟩ | ⟨e,rfl⟩
    rotate_left
    · exfalso
      peel run with r1 back
      cases same run
    have lt : it.start.val < count := by rw [← last_,← end_]; exact lt
    obtain ⟨m,m_⟩ : ∃ m, count-it.start.val = m+1 := ⟨count-it.start.val-1,by omega⟩
    rw [m_] at numbers
    cases numbers with
    | @cons _ a q _ l _ one_ more =>
    rw [read] at one_
    cases one_
    have next : count-it1.start.val = m := by omega
    try dsimp only at run
    peel run with s e2
    have s_ : s.val.length = 3 := by rw [← same e2]; simp [Array.to_slice]
    have grown {args'' : Std.Array Std.U64 3#usize} (e : args''.val = if it.start.val < 3 then args.val.set it.start.val v else args.val) : Firsts args''.val (done_ ++ [v.val]) := by
      constructor
      · rw [e]; split <;> simp [first.1]
      · intro j x hx
        rw [e] at hx
        by_cases small : it.start.val < 3
        · rw [ite_eq_left small,List.getElem?_set] at hx
          by_cases here : it.start.val = j
          · rw [ite_eq_left here] at hx
            subst here
            split at hx <;> cases hx
            rw [← long]; simp
          · rw [ite_eq_right here] at hx
            rw [first.2 j x hx]
            by_cases old : j < done_.length
            · rw [List.getElem?_append_left old]
            · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by simp; omega)]
        · rw [ite_eq_right small] at hx
          have := (List.getElem?_eq_some_iff.mp hx).1
          rw [first.1] at this
          rw [first.2 j x hx,List.getElem?_append_left (by omega)]
    have done_1 {args'' : Std.Array Std.U64 3#usize} (e : Firsts args''.val (done_ ++ [v.val])) : it1.end = last ∧ it1.start.val ≤ count ∧ ∃ c done rest, p1.val = start+c ∧ k ≤ c ∧ (k ≤ size → c ≤ size) ∧
        Numbers (bytes (field d.val start size)) c (count-it1.start.val) rest _ ∧ places = done++rest ∧ done.length = it1.start.val ∧ Firsts args''.val done :=
      ⟨e1.trans end_,by omega,n,done_ ++ [v.val],l,q_,by omega,fun _ => ns,by rw [next]; exact more,by rw [split_]; simp,by simp; omega,e⟩
    have less : it1.end.val-it1.start.val < it.end.val-it.start.val := by rw [e1,s1,end_,last_]; omega
    rcases tested run with ⟨small,run⟩ | ⟨big,run⟩
    · peel run with a' e3
      cases same run
      have small : it.start.val < s.val.length := small
      exact ⟨done_1 (grown (by rw [ite_eq_left (by omega)]; exact (update_ok e3).2)),less⟩
    · cases same run
      have big : ¬it.start.val < s.val.length := big
      exact ⟨done_1 (grown (by rw [ite_eq_right (by omega)])),less⟩
  · rintro ⟨it,p,args⟩ ⟨p',args',o'⟩ ⟨end_,low,c,done_,rest,pc,kc,cs,numbers,split_,long,first⟩ run none_
    dsimp only at end_ low pc numbers split_ long first none_ ⊢
    subst none_
    unfold hints.decode_loop0_loop0.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,past⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
      have : count-it.start.val = 0 := by rw [← last_,← end_]; omega
      rw [this] at numbers
      cases numbers
      rw [List.append_nil] at split_
      subst split_
      exact ⟨pc,kc,cs,first⟩
    · exfalso
      try dsimp only at run
      two run with r p1 one
      peel run with cf tried
      rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
      · try dsimp only at run
        peel run with s e2
        rcases tested run with ⟨small,run⟩ | ⟨big,run⟩
        · peel run with a' e3
          cases same run
        · cases same run
      · peel run with r1 back
        cases same run

/-- A hint of Bald. -/
def hintOf (h : MachoLoh) : Nat × List Nat := (h.kind.val,(h.args.val.take (if h.kind.val ∈ [1,2,7,8] then 2 else 3)).map (·.val))

theorem firsts_take {args : List Std.U64} {l : List Nat} (h : Firsts args l) {n : Nat} (le : n ≤ 3) (long : l.length = n) : (args.take n).map (·.val) = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_map]
  by_cases lt : j < n
  · rw [List.getElem?_take_of_lt lt]
    have lt' : j < args.length := by rw [h.1]; omega
    rw [List.getElem?_eq_getElem lt',Option.map_some,h.2 j _ (List.getElem?_eq_getElem lt'),List.getElem?_eq_getElem (show j < l.length by omega)]; rfl
  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),List.getElem?_eq_none (by omega)]; rfl

/-- How many addresses a kind of hint has. -/
def wanted (kind : Nat) : Nat := if kind ∈ [1,2,7,8] then 2 else if kind ∈ [3,4,5,6] then 3 else 0

theorem usable_is (kind : Nat) (l : List Nat) : usable (kind,l) = decide (wanted kind ≠ 0 ∧ l.length = wanted kind) := by
  unfold usable wanted
  by_cases a : kind ∈ [1,2,7,8]
  · have b : kind ∉ [3,4,5,6] := by simp only [List.mem_cons,List.not_mem_nil,or_false] at a ⊢; omega
    simp only [a,b,List.contains_eq_mem,decide_true,decide_false,ite_true]; simp [Bool.beq_eq_decide_eq]
  · by_cases b : kind ∈ [3,4,5,6]
    · simp only [a,b,List.contains_eq_mem,decide_true,decide_false,ite_true,ite_false]; simp [Bool.beq_eq_decide_eq]
    · simp only [a,b,List.contains_eq_mem,decide_false,ite_false]; simp

theorem inner_err {d : Slice Std.U8} {stop p pos : Std.Usize} {args args' : Std.Array Std.U64 3#usize} {it r} (h : hints.decode_loop0_loop0 (σ := σ) it stop p d args = ok (pos,args',some r)) : r ≠ .Ok () := by
  unfold hints.decode_loop0_loop0 at h
  refine loop_ok (Inv := fun _ => True) (left := fun x => x.1.end.val - x.1.start.val) (Post := fun x => ∀ r, x.2.2 = some r → r ≠ .Ok ()) ?_ ?_ _ _ trivial h r rfl
  · rintro ⟨it,p,args⟩ ⟨it',p',args'⟩ _ run
    refine ⟨trivial,?_⟩
    dsimp only
    unfold hints.decode_loop0_loop0.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
    try dsimp only at run e1 s1 lt
    have less : it1.end.val-it1.start.val < it.end.val-it.start.val := by rw [e1,s1]; omega
    two run with r p1 one
    peel run with cf tried
    rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · try dsimp only at run
      peel run with s e2
      rcases tested run with ⟨small,run⟩ | ⟨big,run⟩
      · peel run with a' e3
        cases same run; exact less
      · cases same run; exact less
    · peel run with r1 back
      cases same run
  · rintro ⟨it,p,args⟩ ⟨p',args',o'⟩ _ run r some_
    dsimp only at some_
    subst some_
    unfold hints.decode_loop0_loop0.body at run
    two run with o it1 step
    rcases ParseRun.range_ok step with ⟨rfl,_⟩ | ⟨rfl,lt,e1,s1⟩
    · cases same run
    try dsimp only at run
    two run with r p1 one
    peel run with cf tried
    rcases branched.mp tried with ⟨v,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
    · try dsimp only at run
      peel run with s e2
      rcases tested run with ⟨small,run⟩ | ⟨big,run⟩
      · peel run with a' e3
        cases same run
      · cases same run
    · peel run with r1 back
      cases same run
      rintro rfl
      exact residual back

theorem hints_ok {d : Slice Std.U8} {stop p : Std.Usize} {start size : Nat} {hs0 hs0' : alloc.vec.Vec MachoLoh} {b} {out : List (Nat × List Nat)} (room : start+size ≤ d.val.length) (stop_ : stop.val = start+size) (p_ : p.val = start)
    (lean : Hinted (bytes (field d.val start size)) size 0 out) (h : hints.decode_loop0 (σ := σ) hs0 stop p d = ok (.Ok (),hs0',b)) :
    hs0'.val.map hintOf = hs0.val.map hintOf ++ out.filter usable := by
  have table : (bytes (field d.val start size)).size = size := by simp [field_length room]
  unfold hints.decode_loop0 at h
  refine loop_ok (Inv := fun x => ∃ n k more, x.2.val = start+k ∧ k ≤ size ∧ size-k ≤ n ∧ Hinted (bytes (field d.val start size)) n k more ∧ x.1.val.map hintOf ++ more.filter usable = hs0.val.map hintOf ++ out.filter usable)
    (left := fun x => stop.val - x.2.val) (Post := fun x => x.1 = .Ok () → x.2.1.val.map hintOf = hs0.val.map hintOf ++ out.filter usable) ?_ ?_ _ _
    ⟨size,0,out,p_,Nat.zero_le _,Nat.le_refl _,lean,rfl⟩ h rfl
  · rintro ⟨hs,p⟩ ⟨hs',p'⟩ ⟨n,k,more,pk,ks,fuel,lean,total⟩ run
    dsimp only at pk lean total ⊢
    unfold hints.decode_loop0.body at run
    rcases tested run with ⟨lt,run⟩ | ⟨_,run⟩
    rotate_left
    · cases same run
    have lt : p.val < stop.val := lt
    two run with r p1 one
    peel run with cf tried
    rcases taken_ok room stop_ pk one tried with ⟨kind,n1,rfl,rfl,q1,up1,ns1,read1⟩ | ⟨e,rfl⟩
    rotate_left
    · exfalso; peel run with r1 back; cases same run
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨some_,run⟩
    · cases same run
    two run with r2 p2 two_
    peel run with cf tried
    rcases taken_ok room stop_ q1 two_ tried with ⟨count,n2,rfl,rfl,q2,up2,ns2,read2⟩ | ⟨e,rfl⟩
    rotate_left
    · exfalso; peel run with r1 back; cases same run
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨few,run⟩
    · exfalso; peel run with a e1; peel run with er e2; cases same run
    have few : count.val ≤ 64 := by have few : ¬ (64#u64 : Std.U64).val < count.val := few; simpa using few
    peel run with last e1
    have last_ : last.val = count.val := by
      rw [← same e1,UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have := d.property; have : 2^32 ≤ 2^UScalarTy.Usize.numBits := by have := System.Platform.numBits_eq; simp; rcases this with e | e <;> rw [e] <;> decide
                                 omega)
    three run with p3 args o inner
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    cases lean with
    | stop done_ =>
      exfalso
      rcases done_ with e | ⟨q,e⟩
      · omega
      · exact some_ (UScalar.eq_of_val_eq (congrArg Prod.fst (Except.ok.inj (read1.symm.trans e))))
    | @more _ _ kind' q count' q' places e rest first_ _ second args_ then_ =>
    rw [read1] at first_; cases first_
    rw [read2] at second; cases second
    have empty : Firsts (Std.Array.repeat 3#usize 0#u64).val [] := by
      refine ⟨by simp,fun j x hx => ?_⟩
      have := List.mem_of_getElem? hx
      simp at this
      rw [this]; rfl
    cases o with
    | some r2 => exfalso; cases same run
    | none =>
    obtain ⟨p3_,le3,in3,first⟩ := places_ok room stop_ q2 last_ args_ empty inner
    try dsimp only at run
    have less : stop.val - p3.val < stop.val - p.val := by omega
    have keep {hs2 : alloc.vec.Vec MachoLoh} (e : hs2.val.map hintOf = hs.val.map hintOf ++ [(kind.val,places)].filter usable) :
        ∃ n k more, p3.val = start+k ∧ k ≤ size ∧ size-k ≤ n ∧ Hinted (bytes (field d.val start size)) n k more ∧ hs2.val.map hintOf ++ more.filter usable = hs0.val.map hintOf ++ out.filter usable :=
      ⟨m,_,rest,p3_,in3 ns2,by have := in3 ns2; omega,then_,by rw [e,← total,List.append_assoc,← List.filter_append]; rfl⟩
    have long : places.length = count.val := by
      have : ∀ {t p n l e}, Numbers t p n l e → l.length = n := by
        intro t p n l e h
        induction h with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      exact this args_
    peel run with r3 conv
    unfold U8.Insts.CoreConvertTryFromU64TryFromIntError.try_from at conv
    by_cases small : kind.val < 2^8
    rotate_left
    · rw [_root_.dite_eq_right small] at conv
      cases same conv
      cases same run
      refine ⟨keep ?_,less⟩
      have : wanted kind.val = 0 := by
        unfold wanted
        rw [ite_eq_right (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega),ite_eq_right (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)]
      rw [List.filter_cons_of_neg (by rw [usable_is,this]; simp)]; simp
    rw [_root_.dite_eq_left small] at conv
    obtain ⟨kind8,rfl,kind_⟩ : ∃ kind8 : Std.U8, r3 = .Ok kind8 ∧ kind8.val = kind.val := ⟨_,(same conv).symm,UScalar.ofNatCore_val_eq _⟩
    try dsimp only at run
    peel run with expected e4
    have expected_ : expected.val = wanted kind.val := by
      rw [← kind_]
      split at e4
      all_goals try (cases same e4; decide)
      rename_i a b c d e f g h
      cases same e4
      have no {x : Nat} (lt : x < 256) (n : ¬kind8 = ⟨BitVec.ofNat 8 x⟩) : kind8.val ≠ x := fun e => n (UScalar.eq_of_val_eq (e.trans (Nat.mod_eq_of_lt lt).symm))
      have a := no (by decide) a
      have b := no (by decide) b
      have c := no (by decide) c
      have d := no (by decide) d
      have e := no (by decide) e
      have f := no (by decide) f
      have g := no (by decide) g
      have h := no (by decide) h
      unfold wanted
      rw [ite_eq_right (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega),ite_eq_right (by simp only [List.mem_cons,List.not_mem_nil,or_false]; omega)]
      rfl
    rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
    rotate_left
    · cases same run
      refine ⟨keep ?_,less⟩
      have : wanted kind.val = 0 := by rw [← expected_]; simpa using no
      rw [List.filter_cons_of_neg (by rw [usable_is,this]; simp)]; simp
    have yes : wanted kind.val ≠ 0 := by rw [← expected_]; simpa using yes
    rcases tested run with ⟨eq,run⟩ | ⟨no,run⟩
    rotate_left
    · cases same run
      refine ⟨keep ?_,less⟩
      have : ¬places.length = wanted kind.val := by
        rw [← expected_,long,← last_]; exact fun e => no (UScalar.eq_of_val_eq e)
      rw [List.filter_cons_of_neg (by rw [usable_is]; simp [this])]; simp
    peel run with hs2 push
    cases same run
    refine ⟨keep ?_,less⟩
    have eq : places.length = wanted kind.val := by rw [← expected_,long,← last_,eq]
    rw [List.filter_cons_of_pos (by rw [usable_is]; simp [eq,yes]),List.filter_nil,pushed push,List.map_append]
    congr 1
    have which : (if kind.val ∈ [1,2,7,8] then 2 else 3) = wanted kind.val := by
      unfold wanted at yes ⊢
      split
      · rfl
      · rename_i no
        rw [ite_eq_right no] at yes
        split
        · rfl
        · rename_i no'; rw [ite_eq_right no'] at yes; exact absurd rfl yes
    simp only [List.map_cons,List.map_nil,hintOf,kind_,which]
    rw [firsts_take first (by rw [← which]; split <;> decide) eq]
  · rintro ⟨hs,p⟩ ⟨r',hs',b'⟩ ⟨n,k,more,pk,ks,fuel,lean,total⟩ run good
    dsimp only at pk lean total good ⊢
    subst good
    have over (h : more.filter usable = []) (e : hs' = hs) : hs'.val.map hintOf = hs0.val.map hintOf ++ out.filter usable := by rw [e,← total,h,List.append_nil]
    unfold hints.decode_loop0.body at run
    rcases tested run with ⟨lt,run⟩ | ⟨past,run⟩
    rotate_left
    · cases same run
      have past : ¬p.val < stop.val := past
      have : k = size := by omega
      subst this
      refine over ?_ rfl
      cases lean with
      | full => rfl
      | stop => rfl
      | more first_ => exact (uleb_end (t := bytes (field d.val start k)) (by rw [table] at first_ ⊢; exact first_)).elim
    have lt : p.val < stop.val := lt
    two run with r p1 one
    peel run with cf tried
    rcases taken_ok room stop_ pk one tried with ⟨kind,n1,rfl,rfl,q1,up1,ns1,read1⟩ | ⟨e,rfl⟩
    rotate_left
    · exfalso; peel run with r1 back; cases same run; exact residual back
    try dsimp only at run
    rcases tested run with ⟨none_,run⟩ | ⟨some_,run⟩
    · cases same run
      refine over ?_ rfl
      cases lean with
      | full => rfl
      | stop => rfl
      | more first_ nz => rw [read1] at first_; cases first_; exact absurd (by rw [none_]; rfl) nz
    exfalso
    two run with r2 p2 two_
    peel run with cf tried
    rcases taken_ok room stop_ q1 two_ tried with ⟨count,n2,rfl,rfl,q2,up2,ns2,read2⟩ | ⟨e,rfl⟩
    rotate_left
    · peel run with r1 back; cases same run; exact residual back
    try dsimp only at run
    rcases tested run with ⟨_,run⟩ | ⟨few,run⟩
    · peel run with a e1; peel run with er e2; cases same run
    peel run with last e1
    three run with p3 args o inner
    cases o with
    | some r2 =>
      cases same run
      exact inner_err inner rfl
    | none =>
    try dsimp only at run
    peel run with r3 conv
    cases r3 with
    | Err _ => cases same run
    | Ok kind8 =>
      try dsimp only at run
      peel run with expected e4
      rcases tested run with ⟨yes,run⟩ | ⟨no,run⟩
      · rcases tested run with ⟨eq,run⟩ | ⟨no,run⟩
        · peel run with hs2 push; cases same run
        · cases same run
      · cases same run

/-- **The hints that Bald keeps are the usable ones that the Lean linker reads.** -/
theorem decode_ok (pods : Pods σ) {d command : Slice Std.U8} {hs0 hs0' : alloc.vec.Vec MachoLoh} (h : hints.decode (σ := σ) d command hs0 = ok (.Ok (),hs0')) :
    num command.val 8 4 + num command.val 12 4 ≤ d.val.length ∧ ∀ out, Hinted (bytes (field d.val (num command.val 8 4) (num command.val 12 4))) (num command.val 12 4) 0 out →
      hs0'.val.map hintOf = hs0.val.map hintOf ++ out.filter usable := by
  unfold hints.decode at h
  peel h with r read
  peel h with cf tried
  rcases branched.mp tried with ⟨c,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exfalso; peel h with r1 back; cases same h; exact residual back
  obtain ⟨_,a,b⟩ := read_ok pods.linked read
  rw [num_part _ _ _ _ _ (by decide)] at a b
  have a : c.dataoff.val = num command.val 8 4 := by simpa using a
  have b : c.datasize.val = num command.val 12 4 := by simpa using b
  try dsimp only at h
  peel h with start e1
  cases same e1
  peel h with size e2
  cases same e2
  peel h with r1 bound
  peel h with cf1 tried1
  rcases branched.mp tried1 with ⟨stop,rfl,rfl⟩ | ⟨e,rfl,rfl⟩
  rotate_left
  · exfalso; peel h with r2 back; cases same h; exact residual back
  obtain ⟨sum,le⟩ := array_ok bound
  rw [widened,widened,a,b] at sum
  have sum : stop.val = num command.val 8 4 + num command.val 12 4 := by simpa using sum
  try dsimp only at h
  three h with r2 hs1 b1 all
  have : r2 = .Ok () ∧ hs1 = hs0' := by
    rcases tested h with ⟨_,h⟩ | ⟨_,h⟩ <;> (cases same h; exact ⟨rfl,rfl⟩)
  obtain ⟨rfl,rfl⟩ := this
  exact ⟨by omega,fun out lean => hints_ok (by omega) sum ((widened _).trans a) lean all⟩

#print axioms decode_ok
end MachoInput
