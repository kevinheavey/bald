import DynPublish

/-! Count and identify all live input references. On this path no
per-file selector may silently skip, duplicate or pack an input. -/
namespace Relr.Dynamic.Link.Complete
open Elf Flow.Input Wire

theorem present (xs : List Merge.Slot) (o : Gc.UnitFile) (e : Source) :
    e ∈ references xs o ↔ e.table ∈ o.headers ∧ e.table.kind = 4 ∧
      slotAt xs (Gc.node o.id e.table.info) = some e.slot ∧ e.index < e.table.size/24 := by
  obtain ⟨r,s,i⟩ := e
  simp only [references,List.mem_bind]
  constructor
  · rintro ⟨a,ha,m⟩
    split at m
    · contradiction
    · rename_i kind
      split at m
      · contradiction
      · rename_i src hit
        obtain ⟨j,hj,eq⟩ := List.mem_map.mp m
        cases eq
        exact ⟨ha,by simpa using kind,hit,List.mem_range.mp hj⟩
  · rintro ⟨hr,hk,hs,hi⟩
    exact ⟨r,hr,by simp [hk,hs,hi]⟩

def expected (s : Backend.Site) : Record :=
  if s.sym.dynamic then ⟨s.address,s.sym.index <<< 32 ||| 1,Backend.signed s.addend⟩
  else ⟨s.address,8,Backend.signed (s.sym.value+s.addend)⟩

private theorem passed {test : Bool} {err : String} {x : Unit}
    (ok : need test err = .ok x) : test := by
  cases test
  · cases ok
  · rfl

set_option maxRecDepth 8000 in
private theorem branch (lld ext : Bool) (addr off align val idx : Nat) (add : Int) :
    let f : Backend.Ref := if ext then
       { isGlobal := true, dynamic := true, interpose := true, index := idx }
      else { isGlobal := true, moving := true, value := val }
    let s : Backend.Site := {address := addr, offset := off, kind := 1, addend := add, sym := f, align := align}
    (Backend.emit .X86_64 {lld := lld} s).row.map Prod.snd = some (expected s) := by
  intro f s
  cases ext
  · let req : Backend.Request := ⟨.relative,addr,0,8,Int.ofNat val + add⟩
    have eq : Backend.emit .X86_64 {lld := lld} s = .write req := by
      apply And.left ((Backend.ordinary _ _ _ req).mpr ?_)
      refine ⟨rfl,?_,?_,?_⟩
      · simp only [s,f,Backend.action,Backend.base]
        generalize (add == 0) = z
        cases z <;> rfl
      · cases lld <;> rfl
      · rfl
    rw [eq]
    simp only [Backend.Decision.row,req,Backend.Request.record,Option.map,expected,s,f,if_false,Bool.false_eq_true]
    rfl
  · cases lld <;> simp only [s,f,expected,Backend.emit,Backend.action,Backend.base,
      Backend.Mir.unaligned_type] <;> generalize (add == 0) = e <;>
    generalize (addr % (layout .X86_64).t.width == 0) = a <;>
    cases e <;> cases a <;> rfl

theorem emitted (c : Cmd) (os : List Gc.UnitFile) (xs : List Merge.Slot)
    (row : Place.Row) (o : Gc.UnitFile) (e : Source) (s : Backend.Site)
    (ok : translate c.imports os xs row o e = .ok s) :
    s.address = row.v+e.slot.start+(relAt o.b e.table e.index).offset ∧
    ((Backend.emit .X86_64 c.options s).row.map Prod.snd) = some (expected s) := by
  unfold translate at ok
  generalize relAt o.b e.table e.index = r at ok ⊢
  unfold site at ok
  split at ok
  · obtain ⟨_,h,ok⟩ := Dir.bound ok
    have k := passed h
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    have kind := k.1.1
    split at ok
    · rename_i i _ _
      obtain ⟨_,_,ok⟩ := Dir.bound ok
      cases ok
      rw [kind]
      constructor
      · rfl
      · exact branch c.lld true _ _ _ 0 (i+1) _
    · obtain ⟨_,_,ok⟩ := Dir.bound ok
      obtain ⟨⟨start,off⟩,_,ok⟩ := Dir.bound ok
      cases ok
      rw [kind]
      constructor
      · rfl
      · exact branch c.lld false _ _ _ (row.v+start+off) 0 _
  · contradiction

def outputs (c : Cmd) (ss : List Backend.Site) :=
  ss.filterMap fun s => (Backend.emit .X86_64 c.options s).row

def projection (c : Cmd) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row)
    (o : Gc.UnitFile) (e : Source) :=
  (translate c.imports os xs row o e).toOption.map expected

theorem file (c : Cmd) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row)
    (o : Gc.UnitFile) (es : List Source) (ss : List Backend.Site)
    (ok : es.mapM (translate c.imports os xs row o) = .ok ss) :
    (outputs c ss).length = es.length ∧
    (outputs c ss).map Prod.snd = es.filterMap (projection c os xs row o) := by
  induction es generalizing ss with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons e es ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨s,hs,ok⟩ := Dir.bound ok
    obtain ⟨rest,hr,ok⟩ := Dir.bound ok
    cases ok
    have h := (emitted c os xs row o e s hs).2
    obtain ⟨len,eq⟩ := ih _ hr
    unfold outputs at *
    cases f : (Backend.emit .X86_64 c.options s).row with
    | none => simp [f] at h
    | some r =>
      have pr : projection c os xs row o e = some r.2 := by
        rw [projection,hs]
        exact (h.symm.trans (by rw [f]; rfl))
      rw [List.filterMap_cons,List.filterMap_cons,pr,f]
      exact ⟨congrArg Nat.succ len,congrArg (List.cons _) eq⟩

def raw (c : Cmd) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row)
    (o : Gc.UnitFile) := (references xs o).filterMap (projection c os xs row o)

theorem allFiles (c : Cmd) (os : List Gc.UnitFile) (xs : List Merge.Slot) (row : Place.Row)
    (fs : List Gc.UnitFile) (ss : List (List Backend.Site))
    (ok : fs.mapM (fun o => (references xs o).mapM (translate c.imports os xs row o)) = .ok ss) :
    let emitted := (Backend.runs .X86_64 c.options ss).join
    emitted.length = (fs.bind (references xs)).length ∧
    emitted.map Prod.snd = fs.bind (raw c os xs row) := by
  induction fs generalizing ss with
  | nil => cases ok; exact ⟨rfl,rfl⟩
  | cons o fs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨head,hh,ok⟩ := Dir.bound ok
    obtain ⟨rest,hr,ok⟩ := Dir.bound ok
    cases ok
    obtain ⟨len,eq⟩ := file c os xs row o _ head hh
    obtain ⟨n,m⟩ := ih _ hr
    change (outputs c head ++ (Backend.runs .X86_64 c.options rest).join).length = _ ∧
      (outputs c head ++ (Backend.runs .X86_64 c.options rest).join).map Prod.snd = _
    rw [List.length_append,len,n,List.map_append,eq,m]
    simp [raw]

theorem published {c : Cmd} {x : Input} {b : ByteArray} {p : Plan}
    {img : Portable.Image} {qs : List Parity.Request}
    (ok : verify c x b = .ok (p,img,qs)) :
    let rs := rows .X86_64 c.options c.mode img p.files
    let xs := slots c p.os
    rs.Perm (p.os.bind (raw c p.os xs p.row)) ∧
    qs.length = (p.os.bind (references xs)).length ∧
    ∀ i r, rs[i]? = some r → ∃ q, qs[i]? = some q ∧ q.ordinal = i ∧ q.plt = false ∧
      Decoded (layout .X86_64).t r q := by
  obtain ⟨_,hp,_,_,_,_,perm,count,read⟩ := verified ok
  obtain ⟨len,eq⟩ := allFiles c p.os _ _ p.os p.files hp.records
  have n := perm.length_eq
  rw [List.length_map,len] at n
  rw [eq] at perm
  exact ⟨perm,count.trans n,fun i r h => (read i r h).2⟩


open Demand Select

private theorem uniqueNames (xs acc : List NameBytes) (ha : acc.Nodup) :
    (List.eraseDups.loop xs acc).Nodup ∧
    ∀ n, n ∈ List.eraseDups.loop xs acc ↔ n ∈ xs ∨ n ∈ acc := by
  induction xs generalizing acc with
  | nil => exact ⟨(List.reverse_perm acc).symm.nodup ha,by simp [List.eraseDups.loop]⟩
  | cons x xs ih =>
    have has : List.elem x acc = true ↔ x ∈ acc := by
      change acc.contains x ↔ _
      simp
    rw [List.eraseDups.loop]
    cases e : List.elem x acc with
    | true =>
      refine ⟨(ih acc ha).1,fun n => ?_⟩
      rw [(ih acc ha).2,List.mem_cons]
      constructor
      · rintro (a|a)
        · exact .inl (.inr a)
        · exact .inr a
      · rintro ((rfl|a)|a)
        · exact .inr (has.mp e)
        · exact .inl a
        · exact .inr a
    | false =>
      have fresh : (x::acc).Nodup := List.nodup_cons.mpr ⟨fun h => by
        have bad := has.mpr h
        rw [e] at bad
        contradiction,ha⟩
      refine ⟨(ih _ fresh).1,fun n => ?_⟩
      rw [(ih _ fresh).2,List.mem_cons,List.mem_cons]
      simp [or_assoc,or_left_comm]

theorem imports (c : Options) (os : List Gc.UnitFile) :
    (Publish.imports c os).Nodup ∧ ∀ n, n ∈ Publish.imports c os ↔
      Wanted c os n ∧ alive os c.cmd.gc n := by
  have h := uniqueNames ((names c os).filter (alive os c.cmd.gc)) [] (by simp)
  simpa [Publish.imports,List.eraseDups,Demand.demand] using h

theorem versioned {c : Options} {x : Input} {ds : List Library} {b : ByteArray}
    {r : Publish.Result} (ok : Publish.verify c x ds b = .ok r)
    {src : Rust.Nested.Source} (prog : Rust.Nested.Program src)
    (ids : (ds.map Library.id).Nodup) :
    let os := r.plan.os
    let cmd := Publish.command c os
    let xs := slots cmd os
    let rs := rows .X86_64 cmd.options cmd.mode r.image r.plan.files
    rs.Perm (os.bind (raw cmd os xs r.plan.row)) ∧
    r.records.length = (os.bind (references xs)).length ∧
    (∀ n, (∃ i : Nat, cmd.imports[i]? = some n) ↔ Wanted c os n ∧ alive os c.cmd.gc n) ∧
    ∀ (i : Nat) n, cmd.imports[i]? = some n →
      Publish.Bound c (scope c os ds) r.mixed (i,n) ∧
      ∃ (sym : DynSym) (m : Meta), r.mixed.raw[i+1]? = some sym ∧ sym.name = n ∧ sym.info = 16+m.kind ∧
        Rust.Nested.select src (marked c os ds) (query c n) = some (m : Meta) := by
  intro os cmd xs rs
  obtain ⟨_,_,_,bind,hp,_,perm,count,_⟩ := Publish.verified ok
  obtain ⟨len,eq⟩ := allFiles cmd os xs r.plan.row os r.plan.files hp.records
  have h := perm.length_eq
  rw [List.length_map,len] at h
  rw [eq] at perm
  refine ⟨perm,count.trans h,fun n => ?_,fun i n hn => ?_⟩
  · rw [← (imports c os).2]
    exact List.mem_iff_getElem?.symm
  · have hit := bind (i,n) (List.mem_enum_iff_getElem?.mpr hn)
    refine ⟨hit,?_⟩
    obtain ⟨_,_,sym,_,_,_,row,nm,info,_⟩ := hit
    exact ⟨sym,_,row,nm,info,(selection c os ds ids prog (query c n) n).1⟩

end Relr.Dynamic.Link.Complete
