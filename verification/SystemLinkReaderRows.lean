import SystemLinkOriginInput
import LinkCrelProofs

/-! Read ordinary RELA rows in place and compact rows at their expanded
addresses. Compare ordered lists, including duplicates, after dropping NONE. -/
namespace SystemLink.Reader
open Relr.Elf Relr.Elf.Objects LinkReference.StaticRelocations
open CoreLink (bind_ok)
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem halves (b : ByteArray) (p : Nat) :
    number b p 8 / 2^32 = number b (p+4) 4 ∧ number b p 8 % 2^32 = number b p 4 := by
  have bound := (Relr.Elf.Metadata.number_octets b p 4).1
  have join : number b p 8 = number b p 4 + 2^32 * number b (p+4) 4 := by
    simp [number,Relr.Store.read,List.range_succ,Relr.value,Nat.add_assoc]
    omega
  omega

/-- RELA records as the older reader sees them, before filtering NONE. -/
def ordinary (b : ByteArray) (t : Section) : List LinkCrel.Record :=
  (List.range (t.size/24)).map fun i => row b (t.start+24*i)

/-- The original locations for RELA, and the directory slot rewritten
by expand for CREL. A successful expansion supplies that slot. -/
def rows (b out : ByteArray) (g : FileInfo) (t : Section) : List LinkCrel.Record :=
  if t.kind == crelKind then ((g.sections[t.index]?).map (ordinary out)).getD [] else ordinary b t

def active (xs : List LinkCrel.Record) : List Reloc :=
  (xs.map Reloc.ofCrel).filter (·.code != 0)

theorem mapped_rows {α β : Type} {step : α → Result β} {xs : List α} {ys : List β} (fn : α → β)
    (each : ∀ a b, step a = .ok b → b = fn a) (ok : xs.mapM step = .ok ys) : ys = xs.map fn := by
  induction xs generalizing ys with
  | nil => cases ok; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,one,ok⟩ := bind_ok.mp ok
    obtain ⟨tail,rest,ok⟩ := bind_ok.mp ok
    cases ok
    rw [List.map_cons,each _ _ one,ih rest]

theorem explicit_rows {b : ByteArray} {f : FileInfo} {t : Section} {table : LinkCrel.Table} {rs : List LinkCrel.Record}
    (kind : t.kind = crelKind) (read : LinkCrel.decode (b.extract t.start (t.start+t.size)) = .ok table)
    (addends : table.hasAddends = true) (old : records b f t = .ok rs) : rs = table.rows := by
  unfold records at old
  split at old
  · obtain ⟨_,_,old⟩ := bind_ok.mp old
    obtain ⟨d,decoded,old⟩ := bind_ok.mp old
    unfold decodeTable at decoded
    rw [ite_eq_left (by simp [kind])] at decoded
    obtain ⟨_,_,decoded⟩ := bind_ok.mp decoded
    rw [read] at decoded
    cases decoded
    obtain ⟨_,_,old⟩ := bind_ok.mp old
    simp only [addends,Bool.true_or,ite_true] at old
    obtain ⟨⟨_,_⟩,_,old⟩ := bind_ok.mp old
    suffices eq : rs = table.rows.map id by simpa using eq
    refine mapped_rows id ?_ old
    intro a b ok
    obtain ⟨_,_,ok⟩ := bind_ok.mp ok
    cases ok
    rfl
  · cases old

/-- Even NONE rows match at their original ordinal, before readRelocs filters them. -/
theorem compact {b out : ByteArray} {f g : FileInfo} {t : Section} {rs : List Reloc}
    (expanded : expand b f = .ok (out,g)) (mem : t ∈ f.sections) (kind : t.kind = crelKind)
    (ok : readCrel .x86 b f t = .ok rs) : rs = (rows b out g t).map Reloc.ofCrel := by
  unfold readCrel at ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨table,read,ok⟩ := bind_ok.mp ok
  obtain ⟨addends,ok⟩ := need_ok ok
  obtain ⟨xs,u,old,slot,_,_,_,_,_,len,_,all⟩ :=
    expand_checked expanded t (Array.mem_toList_iff.mpr mem) (by simp [encoded,kind])
  have eq := explicit_rows kind read addends old
  subst xs
  have same : rows b out g t = table.rows := by
    simp only [rows,kind,beq_self_eq_true,ite_true,slot,Option.map_some,Option.getD_some,ordinary]
    apply List.ext_getElem
    · simp [len]
    · intro i hi hj
      rw [List.getElem_map,List.getElem_range]
      exact all _ i (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hj))
  rw [same]
  refine mapped_rows _ ?_ ok
  intro a b ok
  obtain ⟨_,ok⟩ := need_ok ok
  cases ok
  rfl


private theorem collect {α : Type} {xs : List α} {step : α → Array Reloc → Result (ForInStep (Array Reloc))}
    {init last : Array Reloc} (emit : α → List Reloc)
    (each : ∀ x ∈ xs, ∀ a r, step x a = .ok r → ∃ d, r = .yield d ∧ d.toList = a.toList ++ emit x)
    (ok : forIn xs init step = .ok last) : last.toList = init.toList ++ xs.flatMap emit := by
  induction xs generalizing init with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨r,one,ok⟩ := bind_ok.mp ok
    obtain ⟨d,rfl,eq⟩ := each x List.mem_cons_self init r one
    rw [ih (fun y hy => each y (List.mem_cons_of_mem _ hy)) ok,eq,List.flatMap_cons,List.append_assoc]

attribute [local irreducible] Relr.Elf.number

private def direct (b : ByteArray) (p : Nat) : Reloc :=
  ⟨number b p 8,number b (p+8) 8 % 2^32,number b (p+8) 8 / 2^32,CoreLink.signed 8 (number b (p+16) 8),none,none⟩

private theorem direct_eq (b : ByteArray) (p : Nat) : direct b p = Reloc.ofCrel (row b p) := by
  obtain ⟨hi,lo⟩ := halves b (p+8)
  unfold direct
  rw [hi,lo]
  rfl

private def firstRows (b : ByteArray) (t : Section) (n : Nat) :=
  active ((List.range n).map fun i => row b (t.start+24*i))

private theorem more (b : ByteArray) (t : Section) (i : Nat) :
    firstRows b t (i+1) = firstRows b t i ++
      (if (direct b (t.start+24*i)).code != 0 then [direct b (t.start+24*i)] else []) := by
  simp only [firstRows,active,List.range_succ,direct_eq,List.map_append,List.map_cons,List.map_nil,List.filter_append,List.filter_cons,List.filter_nil]

/-- All tables in traversal order, for any view `r` of the records in one table. -/
theorem agreement_by {b : ByteArray} {f : FileInfo} {ts : Array Section} {s : Section} {rs : Array Reloc} (r : Section → List LinkCrel.Record)
    (plain : ∀ t ∈ ts, t.kind ≠ crelKind → r t = ordinary b t)
    (packed : ∀ t ∈ ts, t.kind = crelKind → ∀ xs, readCrel .x86 b f t = .ok xs → xs = (r t).map Reloc.ofCrel)
    (ok : readRelocs .x86 b f ts s = .ok rs) : rs.toList = ts.toList.flatMap fun t => active (r t) := by
  unfold readRelocs at ok
  dsimp only at ok
  obtain ⟨last,ran,ok⟩ := bind_ok.mp ok
  cases ok
  rw [← Array.forIn_toList] at ran
  refine collect (fun t => active (r t)) ?_ ran
  intro t ht a r' step
  split at step
  · rename_i kind
    obtain ⟨xs,read,step⟩ := bind_ok.mp step
    cases step
    rw [packed t (Array.mem_toList_iff.mp ht) (eq_of_beq kind) xs read]
    exact ⟨_,rfl,by simp [active]⟩
  rename_i usual
  obtain ⟨_,step⟩ := need_ok step
  obtain ⟨d,loop,step⟩ := bind_ok.mp step
  cases step
  refine ⟨d,rfl,?_⟩
  rw [plain t (Array.mem_toList_iff.mp ht) (by simpa using usual)]
  refine counted_loop (I := fun n acc => acc.toList = a.toList ++ firstRows b t n) ?_ loop (by simp [firstRows,active])
  intro i _ acc z inv one
  let x := direct b (t.start+24*i)
  change (do
    require (x.symbol < f.symbols.size || x.code == 0) "invalid relocation symbol"
    if x.code != 0 then pure (ForInStep.yield (acc.push x)) else pure (ForInStep.yield acc)) = Except.ok z at one
  obtain ⟨_,one⟩ := need_ok one
  rw [more,← List.append_assoc,← inv]
  split at one <;> rename_i cond <;> cases one
  · rw [ite_eq_left cond]
    exact ⟨_,rfl,by simp [x]⟩
  · rw [ite_eq_right cond]
    exact ⟨_,rfl,by simp⟩

/-- All tables in traversal order, including repeated rows. Only encoded
tables move. Ordinary rows are compared at their original byte addresses. -/
theorem agreement {b out : ByteArray} {f g : FileInfo} {ts : Array Section} {s : Section} {rs : Array Reloc}
    (expanded : expand b f = .ok (out,g)) (listed : ∀ t ∈ ts, t ∈ f.sections)
    (ok : readRelocs .x86 b f ts s = .ok rs) :
    rs.toList = ts.toList.flatMap fun t => active (rows b out g t) :=
  agreement_by (rows b out g) (fun _ _ no => ite_eq_right (by simpa using no))
    (fun t mem kind _ read => compact expanded (listed t mem) kind read) ok

#print axioms compact
#print axioms agreement
end SystemLink.Reader
