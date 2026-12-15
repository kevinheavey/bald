import RelrColdTables

/-!
Re-entry into the entire ELF parser after adaptive edits. The previous
file alone is assumed to have parsed. The final descriptors are read
afresh, including their new table addresses and lengths.
-/
namespace Relr.Elf.Cold

open Store Mixed Mapping
open Metadata (Sound)
open Dual.Rebuild (countKey)

variable {b c : ByteArray} {ts ys : Tags} {e : Parsed} {d : Dual.Layouts}
  {p q : Dual.Plan} {idx : Option Nat} {ws : List Write}

private def allowed : List Nat :=
  [4,5,6,10,11,21,30,35,36,37,0x6ffffef5,0x6ffffffb] ++ [7,8,9,countKey]

private def body (c : ByteArray) (e : Parsed) (ys : Tags) : Except String Parsed := do
  let packed ← table c e.segments ys 36 35 37 8
  let other ← table c e.segments ys 7 8 9 24
  need (ys.all (fun t => allowed.contains t.1)) "outside relative-only ELF subset"
  let tail ← match other with
    | none => pure []
    | some t => unpacked c 8 t
  need ((ys.lookup countKey).getD 0 ≤ tail.length) "relative count exceeds table"
  let front := (readWire 8 false (payload c packed)).map (fun p => Action.mk p none)
  return ⟨8, e.segments, e.dynamic, packed, other, front ++ tail⟩

private theorem skip {α : Type} {cond : Bool} {msg : String} {k : Unit → Except String α}
    (ok : cond = true) : (need cond msg >>= k) = k () := by rw [ok]; rfl

private theorem start (s : Sound b e ts) (wide : e.width = 8)
    (size : c.size = b.size)
    (same : ∀ o n, o+n ≤ 64 → number c o n = number b o n)
    (headers : Metadata.headers c 8 = Metadata.headers b 8)
    (read : tags c 8 e.dynamic = .ok ys) : parse c = body c e ys := by
  have h := s.machine
  have eh := s.eh
  have ph := s.ph
  have ss := s.exactHeaders
  rw [wide] at h eh ph ss
  change number b 4 1 = 2 ∧ number b 16 2 = 3 ∧ number b 18 2 = 62 ∧ number b 20 4 = 1 at h
  change 64 ≤ b.size ∧ number b 52 2 = 64 at eh
  change number b 54 2 = 56 ∧ 64 ≤ number b 32 8 ∧ number b 56 2 < 65535 ∧
    number b 32 8 + number b 56 2 * 56 ≤ b.size at ph
  have width : (if number c 4 1 == 1 then (4 : Nat) else 8) = 8 := by
    rw [same _ _ (by decide),h.1];rfl
  have front : 52 ≤ c.size := by omega
  rw [parse,directory]
  rw [skip (by simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
               exact ⟨⟨front,(same _ _ (by decide)).trans s.ident.1⟩,(same _ _ (by decide)).trans s.ident.2⟩)]
  dsimp only
  rw [width]
  simp only [show ((8:Nat) == 4) = false by decide, Bool.false_eq_true,if_false]
  rw [skip (by simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
               exact ⟨⟨⟨⟨⟨(same _ _ (by decide)).trans h.1,(same _ _ (by decide)).trans h.2.1⟩,
                 (same _ _ (by decide)).trans h.2.2.1⟩,(same _ _ (by decide)).trans h.2.2.2⟩,
                 by rw [size]; exact eh.1⟩,(same _ _ (by decide)).trans eh.2⟩)]
  rw [skip (by simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
                 same (24+8) 8 (by decide),same (64-8) 2 (by decide),size]
               exact ⟨⟨⟨(same _ _ (by decide)).trans ph.1,ph.2.1⟩,ph.2.2.1⟩,ph.2.2.2⟩)]
  have seg : (List.range (number c (64-8) 2)).map
      (fun i => header c 8 (number c (24+8) 8+i*56)) = e.segments :=
    headers.trans ss.symm
  rw [seg, skip (by rw [size]; exact s.ok),s.dynamic]
  dsimp only
  rw [skip (by rw [size];exact (beq_iff_eq _ _).mpr s.mapped),read]
  rfl


private theorem admitted (ok : body b e ts = .ok e)
    (same : ys.map Prod.fst = ts.map Prod.fst) :
    ys.all (fun t => allowed.contains t.1) := by
  have present : ts.all (fun t => allowed.contains t.1) := by
    unfold body at ok
    cases left : table b e.segments ts 36 35 37 8 with
    | error => rw [left] at ok; cases ok
    | ok l =>
      rw [left] at ok
      cases right : table b e.segments ts 7 8 9 24 with
      | error => rw [right] at ok; cases ok
      | ok r =>
        rw [right] at ok
        cases test : ts.all (fun t => allowed.contains t.1) with
        | true => rfl
        | false => rw [test] at ok; cases ok
  rw [List.all_eq_true] at present ⊢
  intro y hy
  have occurs : y.1 ∈ ts.map Prod.fst := same ▸ List.mem_map.mpr ⟨y,hy,rfl⟩
  obtain ⟨t,ht,h⟩ := List.mem_map.mp occurs
  rw [← h]
  exact present t ht

private theorem parser (ok : ys.all (fun t => allowed.contains t.1)) {l r : Table}
    (data : Tables c e.segments ys p l r) :
    body c e ys = .ok ⟨8,e.segments,e.dynamic,some l,some r,p.actions⟩ := by
  rw [body,data.left,data.right]
  simp only [ok,need,if_true,bind,Except.bind,data.residual,List.length_map,
    decide_eq_true data.count,data.bitmap]
  rfl

/-- The entire relative-only ELF parser accepts the result with both
tables present and the precise new operation order. No parse success,
sort order or unchanged table positions are required of the result. -/
theorem reparse (parsed : parse b = .ok e) (wide : e.width = 8)
    (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e)
    (ready : Dual.Ready d p (bytes b)) (cnt : Dual.Rebuild.Counter d (bytes b) idx p.rela)
    {xs : List Dual.Edit} {policy : Policy} {i : Nat} {rs : List Dual.Report}
    (tr : Trace b d idx xs policy i c rs ws)
    (final : Dual.Ready d q (bytes c)) (num : Dual.Rebuild.Counter d (bytes c) idx q.rela) :
    ∃ l r, parse c = .ok ⟨8,e.segments,e.dynamic,some l,some r,q.actions⟩ := by
  obtain ⟨tagsOld,s⟩ := Metadata.parse_sound parsed
  have frame := Restart.directory_of_confined ready (style := .rebuild) cnt tr.confined
  rw [← tr.written] at frame
  have rows := s.rows
  have room := s.room
  rw [wide] at rows room
  have keys := frame.keys
  rw [reg] at keys
  obtain ⟨ys,changed,order⟩ := rows.new_values (c := c)
    (fun i hi => congrArg value (keys i hi))
  have before := rows.tags_exact room.1 room.2
  have after := changed.tags_exact room.1 (by rw [tr.size]; exact room.2)
  have first := start s wide rfl (fun _ _ _ => rfl) rfl before
  have valid := admitted (first.symm.trans parsed) order
  obtain ⟨l,r,data⟩ := tables s wide seg reg ready.tags final frame num (length.trans tr.size.symm) changed
  have same (o n : Nat) (bound : o+n ≤ 64) : number c o n = number b o n := by
    rw [number,tr.written,Restart.header_frame tr.kept o n (.inl bound)];rfl
  have last := start s wide tr.size same (Restart.headers_eq tr.kept tr.written).2.2 after
  exact ⟨l,r,last.trans (parser valid data)⟩

/-- Strong publication with a postcondition on the executable parser. -/
theorem publication_parsed (parse : Elf.parse b = .ok e) (wide : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e)
    (static : Dual.Static d) (ready : Dual.Ready d p (bytes b))
    (cnt : Dual.Rebuild.Counter d (bytes b) idx p.rela)
    (xs : List Dual.Edit) (ok : ∀ x ∈ xs, Dual.Allowed d x ∧ RustEdit.Feasible d x)
    (ranges : Protected b d xs) (policy : Policy) :
    let v := Dual.forecast d p xs
    ∃ q final ws l r, Trace b d idx xs policy 0 final v.2 ws ∧
      Post b d idx v.1 q final ∧
      Elf.parse final = .ok ⟨8,e.segments,e.dynamic,some l,some r,q.actions⟩ := by
  obtain ⟨q,final,ws,tr,post⟩ :=
    publication parse wide size length seg reg static ready cnt xs ok ranges policy
  obtain ⟨l,r,done⟩ := reparse parse wide length seg reg ready cnt tr post.result.ready post.count
  exact ⟨q,final,ws,l,r,tr,post,done⟩


/-- Apply the ordinary observation function to the descriptors and
action list the parser returned. Positions may be in any source order. -/
theorem observed (seg : d.relr.segments = e.segments) (l r : Table)
    (anchor : Nat) (positions : List Nat) (bias : Nat) (ops : List Action) :
    Elf.observe c ⟨8,e.segments,e.dynamic,some l,some r,q.actions⟩ anchor bias ops positions =
      positions.map (Pipeline.sample d (bytes c) anchor bias ops) := by
  have same : MappedHistory.virtual d.relr (bytes c) =
      mapped c ⟨8,e.segments,e.dynamic,some l,some r,q.actions⟩ := by
    funext x; simp only [MappedHistory.virtual,mapped,seg]
  apply List.map_congr_left
  intro a _
  simp only [Elf.observe,Elf.loaded,Pipeline.sample,Dual.applied,same]

theorem observations (seg : d.relr.segments = e.segments)
    (post : Post b d idx p q c) (l r : Table)
    (anchor : Nat) (positions : List Nat) (selected : ∀ a ∈ positions, a ∈ d.relr.fields)
    (bias : Nat) (ops : List Action) (perm : ops.Perm q.actions) :
    Elf.observe c ⟨8,e.segments,e.dynamic,some l,some r,q.actions⟩ anchor bias ops positions =
      positions.map (Pipeline.expected p anchor) := by
  rw [observed seg]
  exact List.map_congr_left fun a ha => (post.observe bias ops perm).2 anchor a (selected a ha)


/-- A process may stop at any boundary. The machine can discard all
state except the file and restart index. Workers can be reassigned
independently on each side of the cut, even if the policy reads file
bytes to select subsequent writes. Both files pass the full parser. -/
theorem checkpoint (parsed : Elf.parse b = .ok e) (wide : e.width = 8)
    (size : b.size + 16 < 2^64) (length : d.relr.size = b.size)
    (seg : d.relr.segments = e.segments) (reg : d.region = Metadata.region e)
    (static : Dual.Static d) (ready : Dual.Ready d p (bytes b))
    (cnt : Dual.Rebuild.Counter d (bytes b) idx p.rela)
    (xs ys : List Dual.Edit)
    (ok : ∀ x ∈ xs ++ ys, Dual.Allowed d x ∧ RustEdit.Feasible d x)
    (ranges : Protected b d (xs ++ ys)) (policy : Policy) :
    let first := Dual.forecast d p xs
    let all := Dual.forecast d p (xs ++ ys)
    ∃ mid final a z l r l' r',
      Post b d idx first.1 a mid ∧ Post b d idx all.1 z final ∧
      parse mid = .ok ⟨8,e.segments,e.dynamic,some l,some r,a.actions⟩ ∧
      parse final = .ok ⟨8,e.segments,e.dynamic,some l',some r',z.actions⟩ ∧
      (∀ choose, run d.relr.fields policy choose 0 b xs = some (mid,first.2)) ∧
      (∀ choose, run d.relr.fields policy choose xs.length mid ys =
        some (final,all.2.drop xs.length)) ∧
      (∀ choose, run d.relr.fields policy choose 0 b (xs ++ ys) = some (final,all.2)) := by
  obtain ⟨a,mid,_,l,r,tr,state,checkMid⟩ :=
    publication_parsed parsed wide size length seg reg static ready cnt xs
      (List.forall_mem_append.mp ok).1
      ⟨ranges.1, (List.forall_mem_append.mp ranges.2).1⟩ policy
  obtain ⟨z,final,_,l',r',whole,out,checkEnd⟩ :=
    publication_parsed parsed wide size length seg reg static ready cnt (xs ++ ys) ok ranges policy
  refine ⟨mid,final,a,z,l,r,l',r',state,out,checkMid,checkEnd,tr.raw,?_,whole.raw⟩
  intro choose
  have done := whole.raw choose
  rw [resume,tr.raw choose,Nat.zero_add] at done
  simp only [Option.bind_eq_bind,Option.some_bind] at done
  cases h : run d.relr.fields policy choose xs.length mid ys with
  | none => rw [h] at done; cases done
  | some pair =>
    obtain ⟨g,rs⟩ := pair
    rw [h] at done
    change some (g,(Dual.forecast d p xs).2 ++ rs) = some _ at done
    obtain ⟨rfl,log⟩ := Prod.mk.inj (Option.some.inj done)
    rw [← log,List.drop_left' (Dual.log_length d p xs)]

end Relr.Elf.Cold
