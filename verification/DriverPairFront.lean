import DriverImageOpen
import DriverImageHeaders
import DriverEntrySymbolField

/-! The stripped pair's final header job. Last stores determine the front,
even with earlier overwrites and later stores to the section directory. -/
namespace LinkReference.Equivalence.DriverPairFront
open DriverProductionObserve DriverPositiveExample SystemLink SystemLink.Meaning
open DriverImageOpen LinkRoutes Relr.Elf DriverReadPages
open DriverImageHeaders

/-- Replaying an installed prefix preserves the entire image, including
all the bytes past the program table. -/
theorem replay {b : ByteArray} {xs rest : List UInt8}
    (installed : b.data.toList = xs ++ rest) : write b (DriverWriters.emit 0 xs) = b := by
  suffices ∀ p, (∀ i, i < xs.length → b.data[p+i]? = xs[i]?) →
      write b (DriverWriters.emit p xs) = b by
    apply this 0
    intro i hi
    rw [Nat.zero_add,← Array.getElem?_toList,installed,List.getElem?_append_left hi]
  clear installed
  induction xs with
  | nil => intros; rfl
  | cons x xs ih =>
    intro p eq
    have first : b.data[p]? = some x := eq 0 (by simp)
    have same : store b (p,x) = b := by
      apply ByteArray.ext
      apply Array.ext_getElem?
      intro i
      by_cases atPos : p = i
      · subst i
        simp only [store,Array.getElem?_setIfInBounds,ite_true,first]
        rw [ite_eq_left (Array.getElem?_eq_some_iff.mp first).choose]
      · simp [store,atPos]
    change write (store b (p,x)) (DriverWriters.emit (p+1) xs) = b
    rw [same]
    apply ih
    intro i hi
    rw [show p+1+i = p+(i+1) by omega,eq _ (by simpa using hi),List.getElem?_cons_succ]

variable {h : Front} {site : DriverImageOpen.Placement} {n : Nat}

/-- The two copies in ELF64 put can be followed by directory stores.
The reservation and split already put these past both copies. -/
theorem copies (prod : Produced site h n) (pre post : Stores) (elf table : List UInt8)
    (size : elf.length = 64) (bytes : elf ++ table = h.front)
    (directory : ∀ y ∈ post, h.shoff ≤ y.1) :
    Writes (pre ++ DriverWriters.emit 0 elf ++ DriverWriters.emit 64 table ++ post) h.front := by
  rw [← bytes]
  apply Writes.copies _ _ _ _ size
  intro y m
  have len := congrArg List.length bytes
  rw [List.length_append,size,Front.length] at len
  rw [len]
  exact Nat.le_trans prod.reserved (Nat.le_trans prod.split (directory y m))

private theorem row : Front.row = encoded := by
  funext s
  simp [Front.row,encoded,DriverReadPages.program,DriverNoUnwindHeader.joined,
    Format.writeProgram,Format.encode]

/-- The same Ehdr and Phdr bytes supply the layout reader's encoding. -/
theorem encoding {ws : Stores} (fixed : h.pie = false) (writes : Writes ws h.front) :
    Encoding ws h.rows := by
  refine ⟨digits 7 0x00010102464c457f ++ [h.os,h.abi] ++ List.replicate 7 0,
    digits 2 h.machine ++ digits 4 1 ++ digits 8 h.entry,h.middle,h.last,
    by simp [digits_length],by simp [digits_length],by simp [Front.middle,digits_length],
    by simp [Front.last,digits_length],?_⟩
  simpa only [Front.front,Front.first,fixed,Bool.false_eq_true,ite_false,row,List.append_assoc]
    using writes

def native (s : DriverImageOpen.Placement) := s.loads.map loadRow

/-- Recover the ordered LOAD projection, including offsets of empty LOADs. -/
theorem loaded (push : Pushed site h) : h.rows.filter (·.kind == 1) = native site := by
  unfold native
  rw [← push.table.2,List.filter_map,List.map_map]
  change _ = (h.rows.filter (·.kind == 1)).map (loadRow ∘ Front.project)
  conv => lhs; rw [← List.map_id (h.rows.filter (·.kind == 1))]
  apply List.map_congr_left
  intro s m
  have k : s.kind = 1 := eq_of_beq (List.mem_filter.mp m).2
  simp only [_root_.id_eq,Function.comp_apply,loadRow,Front.project,← k]

theorem serializedRows {b : ByteArray} {rest : List UInt8}
    (installed : b.data.toList = h.front ++ rest) : Serialized b h.rows :=
  ⟨h.first,h.middle,h.last,rest,by simp [Front.first,digits_length],
    by simp [Front.middle,digits_length],by simp [Front.last,digits_length],
    by simpa only [Front.front,row] using installed⟩

/-- Open without any permission, front coverage or stack assumption. -/
theorem opened {b : ByteArray} {rest : List UInt8} (sites : Sited site)
    (prod : Produced site h n) (len : b.size = n) (installed : b.data.toList = h.front ++ rest)
    (point : Nat) :
    DriverImageOpen.Readback site b ∧ ∃ f, File.open b (some (point,point)) = .ok f ∧
      f.bytes = b ∧ DriverReadPages.Readback f.view h.rows := by
  have read := DriverImageOpen.readback sites prod b len
  rw [replay installed] at read
  obtain ⟨f,ok,bytes,_⟩ := read.headers.opened point
  have := prod.few
  exact ⟨read,f,ok,bytes,DriverReadPages.readback (serializedRows installed) (by omega) prod.fits ok⟩

/-- Additional GNU constraints. These concern native rows, independently
of whether the reader can open their serialized bytes. -/
structure Policy (s : DriverImageOpen.Placement) (h : Front) : Prop where
  permissions : ∀ p ∈ native s, p.flags = 4 ∨ p.flags = 5 ∨ p.flags = 6
  covered : ∃ p ∈ native s, p.offset = 0 ∧ 64 + 56*h.rows.length ≤ p.filesz
  stack : ∃ stack, stack.kind = 0x6474e551 ∧ stack.flags = 6 ∧
    (h.rows.filter (·.kind != 1) = [stack] ∨
      ∃ r, h.rows.filter (·.kind != 1) = [r,stack] ∧ TableRow (native s) h.rows.length r)

theorem placement (prod : Produced site h n) (policy : Policy site h) :
    DriverImageHeaders.Placement (native site) h.rows :=
  ⟨by have := prod.few; omega,prod.fits,loaded prod.pushed,
    policy.permissions,policy.covered,policy.stack⟩

variable {T : LinkRoutes.Types} {ε G P R D L : Type} {calls : LinkRoutes.Calls T}
  {x : T.Settings} {us : List T.Object} {r : Sites T ε G P R D L}
  {p : DriverProductionObserve.Prepared calls x us} {a : R} {d : D} (o : Output r p a d)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- One checked return and one open. Supply the header field immediately,
and the layout only under the other eight checks on this same file. -/
theorem pair (project : T.Addresses → DriverImageOpen.Placement) (frontOf : L → Front)
    (sites : Sited (project o.plan.addresses))
    (prod : Produced (project o.plan.addresses) (frontOf o.native) o.jobs.size)
    (writes : Writes o.jobs.five (frontOf o.native).front)
    (policy : Policy (project o.plan.addresses) (frontOf o.native))
    (extra : List Section) (w : SystemLink.Meaning.Places) {point : Nat}
    (empty : w.startup = some (point,point)) :
    r.checked d = .ok o.jobs.image ∧
    DriverImageOpen.Readback (project o.plan.addresses) o.jobs.image ∧
    ∃ f, File.open o.jobs.image w.startup = .ok f ∧ f.bytes = o.jobs.image ∧
      f.view.start = (project o.plan.addresses).entry ∧
      DriverReadPages.Readback f.view (frontOf o.native).rows ∧
      let c := Case.mk (PC.program.grown extra) w f
      c.headers = true ∧
      (c.listed = true → c.apart = true → c.required = true → c.enters = true →
       c.ranges = true → c.walked = true → c.stepped = true → c.pages = true →
       DriverOwesJoin.Layout c) := by
  have len : o.jobs.image.size = o.jobs.size := by
    rw [← o.jobs.serial,DriverOpenStatic.write_size]
    exact Array.size_replicate ..
  obtain ⟨rest,installed⟩ := DriverImageHeaders.front o writes
  obtain ⟨read,f,ok,bytes,view⟩ := DriverPairFront.opened sites prod len installed point
  rw [← empty] at ok
  refine ⟨o.result,read,f,ok,bytes,(DriverEntrySymbol.opened ok).2.trans read.entry,view,?_⟩
  have placed := placement prod policy
  have stores := encoding prod.fixed writes
  let loadsOf := native ∘ project
  let rowsOf := Front.rows ∘ frontOf
  constructor
  · apply DriverImageHeaders.pilot o loadsOf rowsOf _ stores extra w empty ok
    rw [o.addresses]
    exact placed
  · apply DriverImageHeaders.layout o loadsOf rowsOf placed _ extra w empty ok
    intro ws returned
    rw [o.addresses,o.jobs.headers] at returned
    cases returned
    exact stores

#print axioms copies
#print axioms replay
#print axioms encoding
#print axioms loaded
#print axioms opened
#print axioms placement
#print axioms pair
end LinkReference.Equivalence.DriverPairFront
