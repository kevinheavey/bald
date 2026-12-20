import DynScanSynthetic

/-! Exact accounting from raw scan leads through data and coalesced GOT lanes. -/
namespace Relr.Dynamic.Scan
open Wire Backend

def Ordinary (f : Ref) : Prop :=
  (∃ (g : Bool) (v : Nat), f = {isGlobal := g, moving := true, value := v}) ∨
  (∃ (d : Bool) (idx : Nat), f = {isGlobal := true, undef := d, dynamic := d, preemptible := !d, interpose := true, index := idx})

theorem resolved {o : UnitFile} {p : Nat} {s : Symbol} {f : Ref}
    (h : resolve o p s = .ok f) : Ordinary f := by
  unfold resolve at h
  obtain ⟨_,_,h⟩ := Dir.bound h
  split at h
  · obtain ⟨_,_,h⟩ := Dir.bound h
    cases h
    exact .inl ⟨_,_,rfl⟩
  · split at h
    · obtain ⟨_,_,h⟩ := Dir.bound h
      cases h
      exact .inr ⟨s.shndx == 0,_,rfl⟩
    · contradiction

def contributes (a : Arch) (lld : Bool) (s : Site) :=
  ∃ r, Backend.emit a {lld} s = .write r ∧ r.site = s.address

theorem writes (a : Arch) (lld : Bool) (s : Site) (e : s.eh = false)
    (k : s.kind = (layout a).t.absolute) (h : Ordinary s.sym) :
    contributes a lld s := by
  have tp : Backend.Mir.tp_word a s.kind = false := by rw [k]; cases a <;> decide
  have tls : Backend.Mir.module_tls_word a s.kind = false := by rw [k]; cases a <;> decide
  have got : Backend.Mir.got_address_site a s.kind = false := by rw [k]; cases a <;> decide
  simp only [contributes,Backend.emit,e,Bool.and_false,Bool.false_eq_true,ite_false]
  rcases h with ⟨g,v,f⟩ | ⟨d,idx,f⟩
  · have b : base a s := by
      cases g <;> simp [base,Backend.Mir.useBase,Backend.Mir.baseGlobal,Backend.Mir.rejectGlobal,
        Backend.Mir.rejectLocal,tp,f]
    simp only [Backend.action,ite_true,Backend.Mir.piePath,b,route,Backend.Mir.route,
      Bool.false_and,Bool.false_eq_true,ite_false]
    split <;> try exact ⟨_,rfl,rfl⟩
    rename_i h
    split at h <;> first | contradiction | split at h <;> contradiction
  · have b : base a s = false := by
      simp [base,Backend.Mir.useBase,Backend.Mir.baseGlobal,Backend.Mir.rejectGlobal,tp,f,got]
    have sym : symbolic a {lld} s := by cases d <;> simp [symbolic_policy,f]
    simp only [Backend.action,ite_true,Backend.Mir.piePath,b,sym,tls,Bool.false_eq_true,ite_false]
    exact ⟨_,rfl,rfl⟩

def Routed (a : Arch) (p : Nat) (r : Row) (s : Step Use) :=
  s.consume = 0 ∧
  ((∃ t, s.output = some (.data t) ∧ t.address = p+r.offset ∧ t.kind = r.kind ∧
      t.addend = r.addend ∧ ∀ lld, contributes a lld t) ∨
   (∃ f, s.output = some (.got r.index f) ∧ r.kind = Scan.Mir.gotCode a ∧ Ordinary f))

theorem routed {o : UnitFile} {p : Nat} {r : Row} {s : Step Use}
    (ok : advance (policy o p) r = .ok s) : Routed o.arch p r s := by
  unfold advance at ok
  split at ok
  · contradiction
  · cases h : (policy o p).classify r with
    | error e => simp [h] at ok
    | ok cl =>
      rw [h] at ok
      change classify o p r = .ok cl at h
      unfold classify at h
      split at h
      · obtain ⟨_,_,h⟩ := Dir.bound h
        obtain ⟨ref,refOk,h⟩ := Dir.bound h
        split at h
        · rename_i k
          cases h
          cases ok
          exact ⟨rfl,.inl ⟨_,rfl,rfl,rfl,rfl,fun l => writes _ l _ rfl (eq_of_beq k) (resolved refOk)⟩⟩
        · split at h
          · rename_i k
            cases h
            cases ok
            exact ⟨rfl,.inr ⟨_,rfl,eq_of_beq k,resolved refOk⟩⟩
          · contradiction
      · contradiction

theorem coverage {o : UnitFile} {p : Nat} {rs : List Row} {gs : List (Group Row Use)}
    (h : Trace (policy o p) rs gs) (lld : Bool) :
    gs.map Group.lead = rs ∧
    (dataSites gs).length + (gotUses gs).length = rs.length ∧
    (Backend.runs o.arch {lld} [dataSites gs]).flatten.length = (dataSites gs).length ∧
    ∀ d ∈ gotUses gs, Ordinary d.2 := by
  induction h with
  | nil => simp [dataSites,gotUses,Backend.runs]
  | @cons i s before after gs one span _ ih =>
    obtain ⟨none,cases⟩ := routed one
    have len := span.trans none
    have emp := List.length_eq_zero_iff.mp len
    subst before
    obtain ⟨same,account,files,all⟩ := ih
    have count : ((dataSites gs).filterMap (fun x => (Backend.emit o.arch {lld} x).row)).length =
        (dataSites gs).length := by simpa [Backend.runs] using files
    rcases cases with ⟨t,k,_,_,_,ok⟩ | ⟨f,k,_,ok⟩
    · obtain ⟨r,hw,_⟩ := ok lld

      have d : dataSites (⟨i,s,[]⟩::gs) = t::dataSites gs := by simp [dataSites,k]
      have g : gotUses (⟨i,s,[]⟩::gs) = gotUses gs := by simp [gotUses,k]
      rw [d,g]
      refine ⟨by simp [same],by simp; omega,?_,all⟩
      simp only [Backend.runs,List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,
        List.append_nil,List.filterMap_cons,hw,Decision.row,List.length_cons]
      exact congrArg (· + 1) count
    · have d : dataSites (⟨i,s,[]⟩::gs) = dataSites gs := by simp [dataSites,k]
      have g : gotUses (⟨i,s,[]⟩::gs) = (i.index,f)::gotUses gs := by simp [gotUses,k]
      rw [d,g]
      refine ⟨by simp [same],by simp [← Nat.add_assoc,account],files,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|later
      · exact ok
      · exact all _ later

theorem allocated {a : Arch} {lld : Bool} {b i : Nat} {gs : List (Group Row Use)} {s : Slot}
    (h : (prepare a lld b gs).slots[i]? = some s) :
    s.pos = placed a lld b i ∧ s.atOffset = false ∧ s.addend = 0 ∧
    (gotUses gs).find? (fun d => d.1 == s.key) = some (s.key,s.ref) := by
  simp only [prepare,List.getElem?_map,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,Option.map_map] at h
  cases hit : (allocate a b (gotUses gs))[i]? with
  | none => simp [hit] at h
  | some d =>
    simp [hit] at h
    subst s
    have sound := (position _ _ _ _ _ hit).2
    simp only [allocate,List.getElem?_map,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,Option.map_map] at hit
    cases eq : (distinct (gotUses gs))[i]? <;> simp [eq] at hit
    subst d
    exact ⟨rfl,rfl,rfl,sound⟩

def imported (s : Slot) := s.ref.dynamic || s.ref.preemptible

theorem first {a : Arch} {lld : Bool} {b : Nat} {gs : List (Group Row Use)} {s : Slot}
    (h : s ∈ (prepare a lld b gs).slots) :
    primary (prepare a lld b gs) s.key = some s := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨_,off,_,_⟩ := allocated hi
  have found : (primary (prepare a lld b gs) s.key).isSome :=
    List.find?_isSome.mpr ⟨s,h,by simp [off]⟩
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨eq,pre,post,split,_⟩ := List.find?_eq_some_iff_append.mp hw
  have hm : w ∈ (prepare a lld b gs).slots := by rw [split]; simp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have same : w.key = s.key := eq_of_beq (Bool.and_eq_true _ _ |>.mp eq).1
  have get : ∀ (k : Nat) (z : Slot), (prepare a lld b gs).slots[k]? = some z →
      ((distinct (gotUses gs)).map Prod.fst)[k]? = some z.key := by
    intro k z hz
    simp only [prepare,allocate,List.getElem?_map,List.indexed, List.getElem?_indexedFrom, Nat.zero_add,Option.map_map] at hz
    cases es : (distinct (gotUses gs))[k]? <;> simp [es] at hz
    subst z
    simp [es]
  have id : i = j := by
    have x := get i s hi
    have y := get j w hj
    rw [same] at y
    exact (List.Nodup.getElem?_inj (List.getElem?_eq_some_iff.mp x).choose (keys _)).mp (x.trans y.symm)
  subst j
  rw [hi] at hj
  cases hj
  exact hw

theorem prepared (a : Arch) (lld : Bool) (b : Nat) (gs : List (Group Row Use)) :
    let f := prepare a lld b gs
    valid f ∧ globalsAt a f = (f.slots.filter imported).map fun s =>
      symbolRow (layout a).t.glob s.pos s.ref.index 0 := by
  let f := prepare a lld b gs
  have loader : f.loader = (f.slots.filter imported).map Slot.key := rfl
  have acts : ∀ s ∈ f.slots, Scan.action f s.key = 1 := by
    intro s hs
    have eq : primary f s.key = some s := first hs
    simp [Scan.action,Scan.Mir.importRoute,eq]
  constructor
  · have no : missing f = none := by
      rw [missing,loader,List.find?_eq_none]
      intro k hk
      obtain ⟨s,hm,rfl⟩ := List.mem_map.mp hk
      simp [acts _ (List.mem_filter.mp hm).1]
    change (missing f).isNone && true = true
    simp [no]
  · change globalsAt a f = _
    rw [globalsAt,loader,List.filterMap_map]
    have subset : ∀ s ∈ f.slots.filter imported, s ∈ f.slots :=
      fun _ h => (List.mem_filter.mp h).1
    generalize f.slots.filter imported = xs at subset ⊢
    induction xs with
    | nil => rfl
    | cons s ss ih =>
      have hs := subset s (by simp)
      have eq : primary f s.key = some s := first hs
      simp only [List.filterMap_cons,Function.comp_apply,acts _ hs,eq,List.map_cons]
      rw [ih (fun t ht => subset t (List.mem_cons_of_mem _ ht))]; rfl

private theorem complement (xs : List Slot) :
    (xs.filter (fun s => !imported s)).length + (xs.filter imported).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons s ss ih =>
    cases h : imported s <;> simp [h] <;> omega

theorem generated {a : Arch} {lld : Bool} {b : Nat} {gs : List (Group Row Use)}
    (h : ∀ d ∈ gotUses gs, Ordinary d.2) (files : Order.Runs) :
    (pool a (prepare a lld b gs) files false).additional.length =
      (distinct (gotUses gs)).length := by
  let f := prepare a lld b gs
  have loc : f.slots.filter (localSlot f) = f.slots.filter (fun s => !imported s) := by
    apply List.filter_congr
    intro s hs
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨_,_,_,found⟩ := allocated hi
    obtain ⟨_,pre,post,split,_⟩ := List.find?_eq_some_iff_append.mp found
    have ord : Ordinary s.ref := h (s.key,s.ref) (by rw [split]; simp)
    have load : f.loader.contains s.key = imported s := by
      have loader : f.loader = (f.slots.filter imported).map Slot.key := rfl
      rw [loader]
      apply Bool.eq_iff_iff.mpr
      simp
      constructor
      · rintro ⟨w,⟨hw,imp⟩,hwk⟩
        have eq : primary f w.key = some w := first hw
        rw [hwk,show primary f s.key = some s from first hs] at eq
        cases eq
        exact imp
      · exact fun h => ⟨s,⟨hs,h⟩,rfl⟩
    have pack : f.pack = false := rfl
    simp only [localSlot,load]
    rcases ord with ⟨g,v,ref⟩ | ⟨d,idx,ref⟩
    · cases g <;> simp [pack,imported,ref]
    · cases d <;> simp [pack,imported,ref]
  have empty : extraAt a f = [] := by
    unfold extraAt
    simp only [show f.resolverWords = false from rfl,Scan.Mir.extra,Bool.not_false,
      Bool.not_true,Bool.and_false,Bool.or_false]
    split
    · apply List.filterMap_eq_nil_iff.mpr
      intro s hs
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hs
      obtain ⟨_,_,_,found⟩ := allocated hi
      obtain ⟨_,pre,post,split,_⟩ := List.find?_eq_some_iff_append.mp found
      have ord : Ordinary s.ref := h (s.key,s.ref) (by rw [split]; simp)
      rcases ord with ⟨g,v,ref⟩ | ⟨d,idx,ref⟩ <;> simp [ref]
    · rfl
  have glob : globalsAt a f = (f.slots.filter imported).map (fun s =>
      symbolRow (layout a).t.glob s.pos s.ref.index 0) := (prepared a lld b gs).2
  change (pool a f files false).additional.length = _
  simp only [Order.Pool.additional,pool,Bool.false_eq_true,ite_false,glob,localAt,loc,empty,
    show specialAt a f = [] from rfl,show copyAt a f = [] from rfl,
    show descriptors a f = [] from rfl,List.append_nil,List.length_append,List.length_map,complement]
  simp [f,prepare,allocate]

end Relr.Dynamic.Scan
