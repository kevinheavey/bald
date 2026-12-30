import WasmReorder

/-! The table of definitions when no archive member can matter: Bald then goes through the symbols of the objects
(`bald_wasm_resolution::winner::ordinary_definitions`), and gives names no numbers. -/
open Aeneas Aeneas.Std Result bald_wasm_archive_rounds bald_wasm_archive_rounds.bald_wasm_resolution ParseRun
namespace WasmDirect
open WasmWinner (Each Object Row row Records Native Counts learn strength symbol? ordinary_exact)
open WasmReorder (Call plain together)
open WasmPermute (next_enum)
set_option linter.unusedSectionVars false
variable {σ : Type} [Foreign σ] [Calls σ]

/-- The symbol defines a name that other files see. -/
def defines (s : WasmWinner.Symbol) : Bool := decide (s.flags.val &&& 0x10 = 0 ∧ s.flags.val &&& 3 ≠ 2 ∧ s.kind.val ≠ 3)

/-- A copy that a COMDAT group takes away doesn't count. -/
theorem offering_exact {o : Object} {s : WasmWinner.Symbol} {b : Bool} (run : winner.offers o s = ok b) :
    if defines s then ∃ gone, bald_wasm_object.object.Object.discarded o s = ok gone ∧ b = !gone else b = false := by
  unfold winner.offers at run
  obtain ⟨un,undefined,run⟩ := bind_ok.mp run
  have undefined : un = true ↔ s.flags.val &&& 0x10 ≠ 0 := by
    obtain ⟨i,e,k⟩ := bind_ok.mp undefined
    cases same e; cases same k
    simp only [bne_iff_ne,ne_eq]
    rw [← show (s.flags &&& 16#u32).val = s.flags.val &&& 0x10 by simp]
    exact not_congr ⟨fun e => by rw [e]; rfl,fun e => UScalar.eq_of_val_eq e⟩
  rcases tested run with ⟨y,run⟩ | ⟨n,run⟩
  · rw [ite_eq_right (by simp only [defines,decide_eq_true_eq]; exact fun h => undefined.mp y h.1),← same run]
  obtain ⟨loc,«local»,run⟩ := bind_ok.mp run
  have «local» : loc = true ↔ s.flags.val &&& 3 = 2 := by
    obtain ⟨i,e,k⟩ := bind_ok.mp «local»
    cases same e; cases same k
    rw [decide_eq_true_eq]; exact WasmWinner.low_bits
  rcases tested run with ⟨y,run⟩ | ⟨m,run⟩
  · rw [ite_eq_right (by simp only [defines,decide_eq_true_eq]; exact fun h => h.2.1 («local».mp y)),← same run]
  rcases tested run with ⟨k,run⟩ | ⟨k,run⟩
  · have k : s.kind.val ≠ 3 := fun e => (by simpa using k : ¬s.kind = 3#u8) (UScalar.eq_of_val_eq e)
    rw [ite_eq_left (by simp only [defines,decide_eq_true_eq]; exact ⟨Classical.not_not.mp fun c => n (undefined.mpr c),fun c => m («local».mpr c),k⟩)]
    obtain ⟨gone,dis,run⟩ := bind_ok.mp run
    exact ⟨gone,dis,by rw [← same run]; cases gone <;> simp⟩
  · have k : s.kind.val = 3 := by simpa using k
    rw [ite_eq_right (by simp only [defines,decide_eq_true_eq]; exact fun h => h.2.2 k),← same run]

/-- What `Definitions::meet` has to do, on top of `WasmWinner.Lookup`. -/
structure Meets (look : bald_wasm_definitions.definitions.Definitions → Str → Option Row) : Prop where
  meet : ∀ {d z r o back}, bald_wasm_definitions.definitions.Definitions.meet d z r = ok (o,back) → look d z = o.map row ∧
    (o = none → look (back none) = fun y => if y = z then some (row r) else look d y) ∧
    ∀ x new, o = some x → look (back (some new)) = fun y => if y = z then some (row new) else look d y

/-- The table has a definition by its name as the other one has it by its number. `K` are the names that have numbers. -/
def Holds (K : Str → Prop) (num : Str → Nat) (look : Str → Option Row) (t : Nat → Option Row) : Prop := ∀ z, K z → look z = t (num z)

variable {K : Str → Prop} {num : Str → Nat}

theorem met {os : Slice Object} {rules d z new d'} {look} (run : winner.meet_definition os rules d z new = ok (some (),d')) (native : Native rules) (meets : Meets look)
    (distinct : ∀ y z, K y → K z → num y = num z → y = z) (known : K z) {t : Nat → Option Row} (holds : Holds K num (look d) t) :
    Holds K num (look d') (learn os.val t (num z) (row new)) := by
  unfold winner.meet_definition at run
  obtain ⟨⟨o,back⟩,meet,run⟩ := bind_ok.mp run
  obtain ⟨there,none_,some_⟩ := meets.meet meet
  -- It is enough to know what the name gets.
  suffices h : ∃ r, look d' = (fun y => if y = z then some r else look d y) ∧ learn os.val t (num z) (row new) (num z) = some r by
    obtain ⟨r,e,l⟩ := h
    intro y ky
    rw [e]
    by_cases c : y = z
    · subst c; rw [l]; simp
    · simp only [c,ite_false]
      rw [holds y ky]
      unfold learn
      rw [ite_eq_right fun h => c (distinct _ _ ky known h)]
  have mine : t (num z) = o.map row := by rw [← holds z known,there]
  cases o with
  | none =>
    have := same run; simp only [Prod.mk.injEq,true_and] at this
    exact ⟨row new,by rw [← this]; exact none_ rfl,by simp [learn,mine]⟩
  | some old =>
    obtain ⟨w,won,run⟩ := bind_ok.mp run
    obtain ⟨cf,branch,run⟩ := bind_ok.mp run
    rcases tried.mp branch with ⟨r,rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have := same run; simp only [Prod.mk.injEq,true_and] at this
      obtain ⟨a,b,ha,hb,_,_,e⟩ := ordinary_exact won native
      refine ⟨row r,by rw [← this]; exact some_ _ _ rfl,?_⟩
      simp only [learn,mine,ite_true,Option.map_some,ha,hb,Option.getD_some]
      rw [e]; split <;> rfl
    · obtain ⟨o3,res,run⟩ := bind_ok.mp run
      have := same run; simp only [Prod.mk.injEq] at this
      rw [this.1] at res
      simp [core.option.FromResidual.from_residual] at res

/-- A definition is recorded under the number of its name, for the object with number `p`. -/
def callOf (num : Str → Nat) (p : Nat) (x : WasmWinner.Symbol × Nat) : Option (Nat × Row) := if defines x.1 then some (num x.1.«name»,(p,x.2)) else none

/-- What one object adds. -/
theorem object_exact {os : Slice Object} {rules d d'} {p : Std.Usize} {o : Object} {look} (run : winner.object_definitions os rules d p o = ok (some (),d'))
    (here : os.val[p.val]? = some o) (native : Native rules) (meets : Meets look) (distinct : ∀ y z, K y → K z → num y = num z → y = z)
    (known : ∀ s ∈ o.symbols.val, defines s = true → K s.«name») {t : Nat → Option Row} (holds : Holds K num (look d) t) :
    ∃ t' calls, Each (Records os) t calls t' ∧ Holds K num (look d') t' ∧ calls.map plain = o.symbols.val.zipIdx.filterMap (callOf num p.val) := by
  unfold winner.object_definitions at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  unfold winner.object_definitions_loop at run
  have list : (alloc.vec.Vec.deref o.symbols).val = o.symbols.val := by simp [alloc.vec.Vec.deref,alloc.vec.Vec.val]
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1.iter = ⟨alloc.vec.Vec.deref o.symbols,k⟩ ∧ x.1.count.val = k ∧ ∃ t' calls, Each (Records os) t calls t' ∧
      Holds K num (look x.2) t' ∧ calls.map plain = (o.symbols.val.zipIdx.take k).filterMap (callOf num p.val))
    (post := fun r => r.1 = some () → ∃ t' calls, Each (Records os) t calls t' ∧ Holds K num (look r.2) t' ∧ calls.map plain = o.symbols.val.zipIdx.filterMap (callOf num p.val))
    ?_ ⟨0,rfl,rfl,t,[],.nil,holds,by simp⟩ run rfl
  rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,t1,calls,each,sofar,made⟩ one
  simp only at c_ sofar made one
  unfold winner.object_definitions_loop.body at one
  obtain ⟨⟨x,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨s,c',at_,rfl,rfl,c2⟩
  · cases same one
    rw [list] at full
    rw [List.take_of_length_le (by simpa using full)] at made
    exact fun _ => ⟨t1,calls,each,sofar,made⟩
  · rw [list] at at_
    have so : (o.symbols.val.zipIdx.take (k+1)).filterMap (callOf num p.val) = (o.symbols.val.zipIdx.take k).filterMap (callOf num p.val) ++ (callOf num p.val (s,k)).toList := by
      rw [List.take_add_one,List.filterMap_append]
      have : o.symbols.val.zipIdx[k]? = some (s,k) := by simp [List.getElem?_zipIdx,at_]
      rw [this]; cases h : callOf num p.val (s,k) <;> simp [h]
    obtain ⟨b,offers,one⟩ := bind_ok.mp one
    have offers := offering_exact offers
    by_cases def_ : defines s = true
    · rw [ite_eq_left def_] at offers
      obtain ⟨gone,dis,rfl⟩ := offers
      -- With this entry, the calls are right.
      have more : ∀ {t2} {d2}, Records os t1 (num s.«name»,(p,c)) t2 → Holds K num (look d2) t2 → ∃ t' calls, Each (Records os) t calls t' ∧ Holds K num (look d2) t' ∧
          calls.map plain = (o.symbols.val.zipIdx.take (k+1)).filterMap (callOf num p.val) := fun {t2 d2} rec_ holds_ =>
        ⟨t2,calls ++ [(num s.«name»,(p,c))],each.snoc rec_,holds_,by rw [so,List.map_append,made]; simp [callOf,def_,plain,row,c_]⟩
      cases gone with
      | true =>
        cases same one
        refine ⟨k+1,rfl,c2,more (.inr ⟨?_,rfl⟩) sofar⟩
        rintro ⟨o',s',ho',hs',dis'⟩
        rw [here] at ho'; cases ho'
        rw [c_,at_] at hs'; cases hs'
        rw [dis] at dis'; cases same dis'
      | false =>
        obtain ⟨⟨o1,d1⟩,add,one⟩ := bind_ok.mp one
        obtain ⟨cf,branch,one⟩ := bind_ok.mp one
        cases o1 with
        | none =>
          cases same branch
          obtain ⟨o2,none2,one⟩ := bind_ok.mp one
          cases same none2
          cases same one
          exact fun e => by cases e
        | some u =>
          cases same branch
          cases same one
          exact ⟨k+1,rfl,c2,more (.inl ⟨⟨o,s,here,by rw [c_]; exact at_,dis⟩,rfl⟩) (met add native meets distinct (known s (List.mem_of_getElem? at_) def_) sofar)⟩
    · rw [ite_eq_right def_] at offers
      subst offers
      cases same one
      exact ⟨k+1,rfl,c2,t1,calls,each,sofar,by rw [so,made]; simp [callOf,def_]⟩

/-- What is recorded for these objects. -/
def callsOf (num : Str → Nat) (active : List Bool) (os : List Object) : List (Nat × Row) :=
  os.zipIdx.flatMap fun x => if active[x.2]? = some true then x.1.symbols.val.zipIdx.filterMap (callOf num x.2) else []

/-- **Bald's table without a replay:** it learns of all definitions in the order of the objects. -/
theorem definitions_exact {os : Slice Object} {active : Slice Bool} {rules d d'} {look} (run : winner.ordinary_definitions os active rules d = ok (some (),d'))
    (native : Native rules) (meets : Meets look) (distinct : ∀ y z, K y → K z → num y = num z → y = z) (empty : ∀ z, look d z = none)
    (known : ∀ (i : Nat) o, active.val[i]? = some true → os.val[i]? = some o → ∀ s ∈ o.symbols.val, defines s = true → K s.«name») :
    ∃ t calls, Each (Records os) (fun _ => none) calls t ∧ Holds K num (look d') t ∧ calls.map plain = callsOf num active.val os.val := by
  unfold winner.ordinary_definitions at run
  obtain ⟨it,start,run⟩ := bind_ok.mp run
  cases same start
  obtain ⟨en,start,run⟩ := bind_ok.mp run
  cases same start
  unfold winner.ordinary_definitions_loop at run
  refine PartialLoop.returns (inv := fun x => ∃ k, x.1.iter = ⟨os,k⟩ ∧ x.1.count.val = k ∧ ∃ t calls, Each (Records os) (fun _ => none) calls t ∧
      Holds K num (look x.2) t ∧ calls.map plain = callsOf num active.val (os.val.take k))
    (post := fun r => r.1 = some () → ∃ t calls, Each (Records os) (fun _ => none) calls t ∧ Holds K num (look r.2) t ∧ calls.map plain = callsOf num active.val os.val)
    ?_ ⟨0,rfl,rfl,_,[],.nil,fun z _ => empty z,by simp [callsOf]⟩ run rfl
  rintro ⟨⟨it,c⟩,w⟩ r ⟨k,rfl,c_,t1,calls,each,sofar,made⟩ one
  simp only at c_ sofar made one
  unfold winner.ordinary_definitions_loop.body at one
  obtain ⟨⟨x,e'⟩,next,one⟩ := bind_ok.mp one
  rcases next_enum next c_ with ⟨rfl,full⟩ | ⟨o,c',at_,rfl,rfl,c2⟩
  · cases same one
    rw [List.take_of_length_le full] at made
    exact fun _ => ⟨t1,calls,each,sofar,made⟩
  · have so : callsOf num active.val (os.val.take (k+1)) = callsOf num active.val (os.val.take k) ++
        if active.val[c.val]? = some true then o.symbols.val.zipIdx.filterMap (callOf num c.val) else [] := by
      have := (List.getElem?_eq_some_iff.mp at_).1
      have : min k os.val.length = k := by omega
      rw [List.take_add_one,at_,Option.toList_some,callsOf,List.zipIdx_append,List.flatMap_append]
      simp [callsOf,this,c_]
    obtain ⟨b1,on_,one⟩ := bind_ok.mp one
    have on_ := WasmWinner.index_slice on_
    rcases tested one with ⟨on,one⟩ | ⟨off,one⟩
    · obtain ⟨⟨o1,d1⟩,file,one⟩ := bind_ok.mp one
      obtain ⟨cf,branch,one⟩ := bind_ok.mp one
      have on : active.val[c.val]? = some true := by rw [on_,on]
      cases o1 with
      | none =>
        cases same branch
        obtain ⟨o2,none2,one⟩ := bind_ok.mp one
        cases same none2
        cases same one
        exact fun e => by cases e
      | some u =>
        cases same branch
        cases same one
        have here : os.val[c.val]? = some o := by rw [c_]; exact at_
        obtain ⟨t2,more,each',holds',made'⟩ := object_exact file here native meets distinct (known _ o on here) sofar
        exact ⟨k+1,rfl,c2,t2,calls ++ more,together each each',holds',by rw [so,ite_eq_left on,List.map_append,made,made']⟩
    · cases same one
      exact ⟨k+1,rfl,c2,t1,calls,each,sofar,by rw [so,ite_eq_right (by rw [on_]; simpa using off),List.append_nil,made]⟩

#print axioms offering_exact
#print axioms definitions_exact
end WasmDirect
