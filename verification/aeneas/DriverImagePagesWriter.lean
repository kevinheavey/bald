import DriverHeaderReturnPc
import DriverReadPagesBytes
import DriverImagePages
import DriverPositiveExampleCommand

/-! Decode the actual two prefix copies of DriverHeaderReturn.run.
The segment projection is applied to the returned mutable operand.
The table writer may have left arbitrary bytes beyond the prefix. -/
namespace LinkReference.Equivalence.DriverImagePages
open DriverHeaderReturn DriverHeaderTransport DriverTypedHeader
open DriverReadPages DriverNoUnwindHeader Relr.Elf SystemLink.Meaning

private theorem digits_eq (n v : Nat) : little n v = digits n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [digits,← ih,little,little,List.range_succ_eq_map,List.map_cons,List.map_map]
    simp [Function.comp_def,Nat.div_div_eq_div_mul,Nat.pow_succ']

/-- All fields of the native LOAD, including its physical address. -/
def native (s : Segment) : Program :=
  ⟨⟨1,s.offset.toNat,s.vaddr.toNat,s.filesz.toNat,s.memsz.toNat⟩,
    s.flags.toNat,max 4096 s.align.toNat,s.paddr.toNat⟩

private def fields (s : Segment) : SystemLink.Segment :=
  ⟨1,s.flags.toNat,s.offset.toNat,s.vaddr.toNat,s.filesz.toNat,s.memsz.toNat,
    max 4096 s.align.toNat,s.paddr.toNat⟩

private def stack : SystemLink.Segment := ⟨0x6474e551,6,0,0,0,0,16,0⟩

private theorem encodedLoad (s : Segment) : load 4096 s = encoded (fields s) := by
  simp [load,row,digits_eq,encoded,fields,DriverReadPages.program,joined,
    Format.writeProgram,Format.encode]

private theorem fits (s : Segment) : Fits (fields s) := by
  simp only [Fits,fields]
  exact ⟨by decide,s.flags.toNat_lt,s.offset.toNat_lt,s.vaddr.toNat_lt,s.paddr.toNat_lt,
    s.filesz.toNat_lt,s.memsz.toNat_lt,Nat.max_lt.mpr ⟨by decide,s.align.toNat_lt⟩⟩

variable {ss : List Segment} {e : Extra} {t b : ByteArray} {ε : Type} {err : ε}

set_option maxHeartbeats 800000

private theorem writtenPrefix (three : ss.length = 3)
    (wrote : copy err (encodePc e 62 4 4096 ss) t = .ok b) :
    Serialized b (ss.map fields ++ [stack]) := by
  let h := encodePc e 62 4 4096 ss
  have size : h.front.length ≤ t.size := by
    apply Classical.byContradiction
    intro bad
    rw [copy,ite_eq_right bad] at wrote
    contradiction
  rw [copied err h t size] at wrote
  have out := splice h t size
  rw [Except.ok.inj wrote] at out
  let n := e.shnum.toNat
  refine ⟨[127,69,76,70,2,1,1,e.osabi,e.abi,0,0,0,0,0,0,0] ++
      digits 2 2 ++ digits 2 62 ++ digits 4 1 ++ digits 8 e.entry.toNat,
    digits 8 e.shoff.toNat ++ digits 4 e.flags.toNat ++ digits 2 64,
    digits 2 64 ++ digits 2 (if n ≥ 0xff00 then 0 else n) ++
      digits 2 (if n-1 ≥ 0xff00 then 0xffff else n-1),
    t.data.toList.drop h.front.length,?_,?_,?_,?_⟩
  · simp [digits_length]
  · simp [digits_length]
  · simp [digits_length]
  · rw [out]
    generalize t.data.toList.drop h.front.length = rest
    have table : ss.flatMap (load 4096) = (ss.map fields).flatMap encoded := by
      rw [List.flatMap_map]
      exact congrArg (fun f => ss.flatMap f) (funext encodedLoad)
    have nx : row 0x6474e551 6 0 0 0 0 0 16 = encoded stack := by
      simp [row,digits_eq,encoded,stack,DriverReadPages.program,joined,Format.writeProgram,Format.encode]
    simp only [h,Bytes.front,encodePc,elf,digits_eq,table,nx,List.flatMap_append,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,
      List.length_map,three,List.append_assoc]
    rfl

private def projectRow (h : Format.Program) : Program :=
  ⟨⟨h.kind,h.offset,h.addr,h.filesz,h.memsz⟩,h.flags,h.align,h.load⟩

attribute [local irreducible] number in
theorem readback (three : ss.length = 3)
    (wrote : copy err (encodePc e 62 4 4096 ss) t = .ok b) :
    number b 56 2 = 4 ∧ (loads b).filter (·.segment.kind == 1) = ss.map native := by
  let rows := ss.map fields ++ [stack]
  have len : rows.length = 4 := by simp [rows,three]
  have bytes := writtenPrefix three wrote
  have ok : ∀ s ∈ rows, Fits s := by
    intro s m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
      exact fits x
    · obtain rfl := List.mem_singleton.mp m
      simp [Fits,stack]
  have small : rows.length < 65536 := by omega
  have table := decode bytes small ok
  obtain ⟨a,d,z,rest,first,middle,_,out⟩ := bytes
  obtain ⟨_,stride,count⟩ := locator (b := b) a d (z ++ rows.flatMap encoded ++ rest)
    first middle (by simpa only [List.append_assoc] using out) small
  refine ⟨count.trans len,?_⟩
  change (List.range (number b 56 2)).map
    (fun i => Format.readProgram {} b (number b 32 8 + 56*i)) = rows.map DriverReadPages.program at table
  have same : loads b = (rows.map DriverReadPages.program).map projectRow := by
    rw [← table,List.map_map,loads]
    apply List.map_congr_left
    intro i _
    rw [readProgram,stride,Nat.mul_comm i 56]
    simp only [Function.comp_apply,projectRow,Format.readProgram,Format.number,header,
      Nat.add_assoc,Nat.reduceAdd,Nat.reduceMul]
    rfl
  rw [same]
  simp only [rows,List.map_append,List.map_cons,List.map_nil,List.map_map,List.filter_append]
  change (ss.map native).filter (·.segment.kind == 1) ++ [] = _
  rw [List.append_nil,List.filter_eq_self.mpr]
  intro p m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  rfl

open DriverPositiveExample

/-- Use the header call on the actual table result. The last three
placement hypotheses are the page, low and pairwise projections of
Sited and Alone at the native 4096-byte load alignment. -/
theorem pc {A S I Z M : Type} {src : DriverTypedHeader.Source S I Z M}
    {last : List Z} {seg : Z → Segment} {arch : A}
    {x : Fields A S I Z M} {call : Option (Nat × List Z)}
    (policy : Pc src last seg e) (returned : call = some (4096,last))
    (join : Joined src arch call x)
    (wrote : DriverHeaderReturn.run err e seg x t = .ok b)
    (headers : DriverOpenStatic.Headers b)
    (perm : ((last.map seg).map native).map (·.flags) = [4,5,6])
    (page : ∀ h ∈ (last.map seg).map native, h.segment.offset % 4096 = h.segment.vaddr % 4096)
    (low : ∀ h ∈ (last.map seg).map native, h.segment.vaddr + h.segment.memsz < 2^47)
    (alone : ((last.map seg).map native).Pairwise Before)
    (extra : List Section) (w : SystemLink.Meaning.Places) {point : Nat}
    (empty : w.startup = some (point,point)) :
    DriverProtectPair.wx (DriverLoadAlign.rows b) = true ∧
      ∀ f, File.open b w.startup = .ok f →
        (Case.mk (PC.program.grown extra) w f).pages = true := by
  rw [transported err policy returned join] at wrote
  obtain ⟨four,loaded⟩ := readback (by rw [List.length_map,policy.three]) wrote
  refine ⟨permissions headers loaded perm alone,?_⟩
  intro f read
  rw [empty] at read
  exact pages headers four loaded perm page low alone read _ _

#print axioms readback
#print axioms pc
end LinkReference.Equivalence.DriverImagePages
