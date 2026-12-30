import FrameImage
import FrameWalk
import LinkReferenceFramePool

/-! **The reference finds Bald's unwind records.** A file with the cells of `FrameImage` gives the reference's reader one
correct entry for each live function: `Frames.Audit.Indexed`, which the runtime contract asks for. -/
open Aeneas Aeneas.Std Result
open LinkObjects LinkObjects.Unwind LinkReference LinkReference.Frames Relr.Elf Relr.Mapping
open FrameCells FrameImage FrameWalk
namespace FrameIndexed

/-- The file `b` holds these cells. -/
def InFile (b : ByteArray) (cells : List Cell) : Prop := ∀ c ∈ cells, number b c.pos c.width = c.val

variable {b : ByteArray}

/-- A displacement in range leads back to its target. -/
theorem address_back {pos base dest : Nat} (near : ∃ v, Frames.relative dest base = .ok v) (small : dest < 2^64)
    (is : number b pos 4 = FrameCells.offset dest base) : Stream.address b pos base = .ok dest := by
  obtain ⟨v,near⟩ := near
  have range : -2147483648 ≤ (dest : Int)-base ∧ (dest : Int)-base < 2147483648 := by
    cases c : (decide (-2147483648 ≤ (dest : Int)-base) && decide ((dest : Int)-base < 2147483648)) with
    | false => simp only [Frames.relative,c] at near; cases near
    | true => simpa using c
  have back : (base : Int) + LinkLayout.Form.signed.extend (FrameCells.offset dest base) = dest := by
    simp only [FrameCells.offset,LinkLayout.Form.extend,LinkLayout.Form.bits,LinkLayout.Form.width]
    norm_num
    split <;> omega
  have fits : (decide (0 ≤ (dest : Int)) && decide ((dest : Int) < 2^64)) = true := by
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    exact ⟨Int.natCast_nonneg _,by exact_mod_cast small⟩
  unfold Stream.address
  rw [is,back]
  simp only [need,fits,ite_true]
  rfl

theorem byte_number (p : Nat) : number b p 1 = bytes b p := by
  simp [number,Relr.Store.read,Relr.value]

theorem InFile.append {xs ys : List Cell} (h : InFile b (xs ++ ys)) : InFile b xs ∧ InFile b ys :=
  ⟨fun c hc => h c (List.mem_append_left _ hc),fun c hc => h c (List.mem_append_right _ hc)⟩

theorem InFile.literal {p : Nat} {l : List Nat} (h : InFile b (literalCells p l)) :
    Relr.Store.read (bytes b) p l.length = l := by
  apply List.ext_getElem
  · simp [Relr.Store.read]
  · intro i hi hl
    have := h ⟨p+i,1,l[i]⟩ (by
      simp only [literalCells,List.indexed,List.indexedFrom,List.map_map,List.mem_map]
      refine ⟨(l[i],i),?_,rfl⟩
      rw [List.mem_zipIdx_iff_getElem?]
      exact List.getElem?_eq_getElem hl)
    rw [byte_number] at this
    simpa [Relr.Store.read] using this

/-- The reference reads a CIE only if it is this one. -/
theorem InFile.cie {p : Nat} (h : InFile b (literalCells p Cfi.cie)) :
    Cfi.isCie b p = true ∧ number b p 4 = 20 ∧ number b (p+4) 4 = 0 := by
  have all := h.literal
  refine ⟨by unfold Cfi.isCie; exact beq_iff_eq.mpr all,?_,?_⟩
  all_goals
    simp only [Cfi.cie,List.length_cons,List.length_nil,Relr.Store.read,List.range_succ,List.range_zero,List.nil_append,
      List.cons_append,List.map_cons,List.map_nil,List.cons.injEq,Nat.add_zero] at all
    simp only [number,Relr.Store.read,Relr.value,List.range_succ,List.range_zero,List.nil_append,List.cons_append,
      List.map_cons,List.map_nil,Nat.add_assoc,Nat.reduceAdd,Nat.add_zero]
    simp [all]

def item : Piece → Item
  | .cie _ => .cie
  | .fde _ origin r => .fde origin r

/-- What the reader asks of the records beside their bytes. `fresh` says that the last CIE has no FDE yet. -/
def Regular : Bool → List Piece → Prop
  | fresh, [] => fresh = false
  | fresh, .cie c :: ps => fresh = false ∧ c = Cfi.cie ∧ Regular true ps
  | _, .fde _ _ r :: ps => 4 ≤ r.instructions.length ∧ r.instructions.length%4 = 0 ∧ r.instructions.head? = some 0 ∧
      0 < r.span.size ∧ r.span.size < 2^31 ∧ r.span.start < 2^64 ∧ Regular false ps

theorem spots_from : ∀ (ps : List Piece) (off : Nat), ∀ p ∈ spots off ps, off ≤ p.1
  | [], _, _, h => by simp [spots] at h
  | q :: ps, off, p, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_refl _
    · have := spots_from ps _ p h; omega

theorem ends_at : ∀ (ps : List Piece) (off : Nat), (∀ p ∈ ps, ∀ c, p = .cie c → c.length = 24) →
    stop off (ps.map item) = off+(ps.map Piece.size).sum
  | [], _, _ => rfl
  | p :: ps, off, h => by
    rw [List.map_cons,FrameWalk.stop,ends_at ps _ fun q hq => h q (List.mem_cons_of_mem _ hq),List.map_cons,List.sum_cons]
    have : (item p).size = p.size := by
      cases p with
      | cie c => exact (h _ List.mem_cons_self c rfl).symm
      | fde => rfl
    omega

/-- Bald's records satisfy the reader. `pre` are the records before `off`, whose CIEs the reader has seen. -/
theorem walks (file base size : Nat) : ∀ (ps : List Piece) (pre : List (Nat × Piece)) (off : Nat) (cies : List Nat) (fresh : Bool),
    InFile b (pieceCells base file (spots off ps)) → Regular fresh ps → Joined base (pre ++ spots off ps) →
    (∀ o c, (o,Piece.cie c) ∈ pre → o ∈ cies) → off+(ps.map Piece.size).sum ≤ size →
    (off+(ps.map Piece.size).sum = size ∨ off+(ps.map Piece.size).sum+4 ≤ size ∧
      number b (file+(off+(ps.map Piece.size).sum)) 4 = 0) →
    Walks b file base size off cies fresh (ps.map item)
  | [], _, off, _, _, _, regular, _, _, _, last => ⟨regular,by simpa using last⟩
  | p :: ps, pre, off, cies, fresh, held, regular, joined, seen, fit, last => by
    simp only [spots,pieceCells,List.flatMap_cons] at held
    obtain ⟨mine,others⟩ := InFile.append held
    simp only [List.map_cons,List.sum_cons] at fit last
    have again (cies' : List Nat) (seen' : ∀ o c, (o,Piece.cie c) ∈ pre ++ [(off,p)] → o ∈ cies') (fresh' : Bool) (reg : Regular fresh' ps) :
        Walks b file base size (off+p.size) cies' fresh' (ps.map item) :=
      walks file base size ps (pre ++ [(off,p)]) (off+p.size) cies' fresh' others reg (by simpa [spots] using joined) seen'
        (by omega) (by rw [← Nat.add_assoc] at last; exact last)
    cases p with
    | cie c =>
      obtain ⟨notFresh,rfl,regular⟩ := regular
      obtain ⟨is,len,zero⟩ := InFile.cie mine
      have size_ : (Piece.cie Cfi.cie).size = 24 := rfl
      rw [size_] at again fit
      refine ⟨notFresh,by omega,len,zero,is,again (off :: cies) ?_ true regular⟩
      intro o c h
      rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ (seen o c h)
      · simp only [List.mem_singleton,Prod.mk.injEq] at h; simp [h.1]
    | fde c origin r =>
      obtain ⟨four,mod_,zero,pos,small,start,regular⟩ := regular
      obtain ⟨cie_,before,near⟩ := joined off c origin r (by simp [spots])
      have size_ : (Piece.fde c origin r).size = 16+r.instructions.length := rfl
      rw [size_] at again fit
      have known : origin ∈ cies := by
        rcases List.mem_append.mp cie_ with h | h
        · exact seen _ _ h
        · rcases List.mem_cons.mp h with h | h
          · simp at h
          · have := spots_from ps _ _ h; rw [size_] at this; simp only at this; omega
      simp only [Piece.cells,record] at mine
      obtain ⟨words,lit⟩ := InFile.append mine
      have w0 := words _ (List.mem_cons_self)
      have w1 := words _ (List.mem_cons_of_mem _ List.mem_cons_self)
      have w2 := words _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      have w3 := words _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
      simp only at w0 w1 w2 w3
      have program := lit.literal
      refine ⟨by omega,by omega,by omega,by omega,known,before,w1,?_,address_back near start w2,w3,pos,small,program,
        again cies ?_ false regular⟩
      · rw [byte_number]
        cases is : r.instructions with
        | nil => simp [is] at zero
        | cons x xs =>
          rw [is] at zero program
          simp only [List.head?_cons,Option.some.injEq] at zero
          rw [List.length_cons,Relr.Store.read,List.range_succ_eq_map,List.map_cons] at program
          have := (List.cons.inj program).1
          simpa [zero] using this
      · intro o c' h
        rcases List.mem_append.mp h with h | h
        · exact seen o c' h
        · simp at h

theorem rows_items (base : Nat) : ∀ (ps : List Piece) (off : Nat), (∀ p ∈ ps, ∀ c, p = .cie c → c.length = 24) →
    FrameWalk.rows base off (ps.map item) = pieceRows base (spots off ps)
  | [], _, _ => rfl
  | p :: ps, off, h => by
    have ih := rows_items base ps (off+p.size) fun q hq => h q (List.mem_cons_of_mem _ hq)
    cases p with
    | cie c =>
      have : (Piece.cie c).size = 24 := h _ List.mem_cons_self c rfl
      rw [this] at ih
      simpa [FrameWalk.rows,item,spots,pieceRows,Piece.row,this] using ih
    | fde c o r => simpa [FrameWalk.rows,item,spots,pieceRows,Piece.row,Piece.size] using ih

theorem lives_items : ∀ (ps : List Piece), lives (ps.map item) = (owned ps).map (·.2)
  | [] => rfl
  | .cie _ :: ps => by simpa [lives,item,owned] using lives_items ps
  | .fde .. :: ps => by simpa [lives,item,owned] using lives_items ps

theorem Regular.cies : ∀ {ps : List Piece} {fresh : Bool}, Regular fresh ps → ∀ p ∈ ps, ∀ c, p = .cie c → c.length = 24
  | [], _, _, _, h => by simp at h
  | .cie c :: ps, _, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · intro c' e; cases e; rw [h.2.1]; rfl
    · exact Regular.cies h.2.2 p hp
  | .fde .. :: ps, _, h, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · intro c' e; cases e
    · exact Regular.cies h.2.2.2.2.2.2 p hp

/-- The rows of the search table, as the reader looks for them. -/
theorem table_row (hdr p : Nat) : ∀ (rs : List Unwind.Row) (k i : Nat) (r : Unwind.Row), rs[i]? = some r →
    (⟨p+12+8*(k+i),4,FrameCells.offset r.span.start hdr⟩ : Cell) ∈ FrameCells.table hdr p k rs ∧
    (⟨p+16+8*(k+i),4,FrameCells.offset r.fde hdr⟩ : Cell) ∈ FrameCells.table hdr p k rs
  | [], _, _, _, h => by simp at h
  | x :: rs, k, 0, r, h => by
    simp only [List.getElem?_cons_zero,Option.some.injEq] at h
    subst h
    simp [FrameCells.table]
  | x :: rs, k, i+1, r, h => by
    have := table_row hdr p rs (k+1) i r (by simpa using h)
    rw [show k+1+i = k+(i+1) by omega] at this
    exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.1),List.mem_cons_of_mem _ (List.mem_cons_of_mem _ this.2)⟩

/-- What the program headers of the file have to say about the two sections: `.eh_frame` at address `base` and file
position `file`, with `size` bytes to the end of its load, and a search table of `count` rows. -/
structure Loaded (b : ByteArray) (base file size stop count : Nat) (h : Program) (shared : Bool := false) : Prop where
  bounded : Stripped.bounded b = true
  sound : layoutOk (segments b) b.size = true
  sole : (loads b).filter (·.segment.kind == 0x6474e550) = [h]
  mapped : ∃ rest, Stream.readonly b h.segment.vaddr (12+count*8) shared = .ok ⟨h.segment.vaddr,h.segment.offset,rest⟩
  exact : h.segment.filesz = 12+count*8 ∧ h.segment.memsz = 12+count*8
  flags : h.flags = 4
  records : Stream.readonly b base 24 shared = .ok ⟨base,file,size⟩
  inside : file+size ≤ b.size
  apart : base+(stop+4) ≤ h.segment.vaddr ∨ h.segment.vaddr+(12+count*8) ≤ base

/-- **The bridge.** If the file has the cells of `image_in_any_order` for records that the reader accepts, and its headers
lead there, then the reference finds exactly one correct entry for each of the functions. -/
theorem indexed (x : Audit.Input) (l : LinkPlan.Layout) (base file size : Nat) (ps : List Piece) (h : Program)
    (regular : Regular false ps) (starts : ∃ c rest, ps = .cie c :: rest) (joined : Joined base (spots 0 ps))
    (held : InFile b (pieceCells base file (spots 0 ps) ++ [⟨file+(ps.map Piece.size).sum,4,0⟩] ++
      header base h.segment.vaddr h.segment.offset (index (pieceRows base (spots 0 ps)))))
    (room : (ps.map Piece.size).sum+4 ≤ size)
    (loaded : Loaded b base file size (ps.map Piece.size).sum x.records.length h x.job.options.sharedCode)
    (same : (x.records.map (Audit.placed l)).Perm ((owned ps).map (·.2)))
    (sorted : (index (pieceRows base (spots 0 ps))).Pairwise Before)
    (low : base < 2^64) (rowsLow : ∀ r ∈ pieceRows base (spots 0 ps), r.span.start < 2^64 ∧ r.fde < 2^64)
    (back : ∃ v, Frames.relative base (h.segment.vaddr+4) = .ok v)
    (near : ∀ r ∈ pieceRows base (spots 0 ps),
      (∃ v, Frames.relative r.span.start h.segment.vaddr = .ok v) ∧ ∃ v, Frames.relative r.fde h.segment.vaddr = .ok v) :
    Nonempty (Audit.Indexed x l b) := by
  obtain ⟨c,rest,rfl⟩ := starts
  obtain ⟨_,rfl,regular⟩ := regular
  have sizes := regular.cies
  have rowsAre : FrameWalk.rows base 24 (rest.map item) = pieceRows base (spots 0 (.cie Cfi.cie :: rest)) := by
    rw [rows_items base rest 24 sizes]; simp [spots,pieceRows,Piece.row,Piece.size,Cfi.cie]
  have livesAre : lives (rest.map item) = (owned (.cie Cfi.cie :: rest)).map (·.2) := by
    rw [lives_items]; simp [owned]
  have total : ((Piece.cie Cfi.cie :: rest).map Piece.size).sum = 24+(rest.map Piece.size).sum := by
    simp [Piece.size,Cfi.cie]
  have perm : (index (pieceRows base (spots 0 (.cie Cfi.cie :: rest)))).Perm (pieceRows base (spots 0 (.cie Cfi.cie :: rest))) :=
    List.mergeSort_perm ..
  have count : (index (pieceRows base (spots 0 (.cie Cfi.cie :: rest)))).length = x.records.length := by
    rw [perm.length_eq,← rowsAre,FrameWalk.rows_length,← List.length_map (f := Audit.placed l),same.length_eq,← livesAre]
    generalize rest.map item = is
    induction is with
    | nil => rfl
    | cons i is ih => cases i <;> simp [fdes,lives,ih]
  obtain ⟨held,head⟩ := InFile.append held
  obtain ⟨held,zero⟩ := InFile.append held
  have zero := zero _ (List.mem_singleton_self _)
  simp only [spots,pieceCells,List.flatMap_cons] at held
  obtain ⟨first,others⟩ := InFile.append held
  rw [total] at zero room loaded
  generalize idx_ : index (pieceRows base (spots 0 (.cie Cfi.cie :: rest))) = idx at *
  obtain ⟨words,tab⟩ := InFile.append head
  have w0 := words _ List.mem_cons_self
  have w1 := words _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have w2 := words _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  simp only at w0 w1 w2 zero
  have ended : ends size (stop 24 (rest.map item)) ≤ 24+(rest.map Piece.size).sum+4 := by
    rw [ends_at rest 24 sizes]; unfold ends; split <;> omega
  have serves : Serves b base file size (rest.map item) idx h x.job.options.sharedCode := by
    rw [← count] at loaded
    refine ⟨loaded.bounded,loaded.sound,loaded.sole,loaded.mapped,loaded.exact,loaded.flags,w0,w2,address_back back low w1,
      loaded.records,loaded.inside,(InFile.cie first).1,?_,?_,by rw [rowsAre]; exact perm,?_⟩
    · exact walks file base size rest [(0,.cie Cfi.cie)] 24 [0] true others regular joined
        (by simp) (by omega) (.inr ⟨by omega,zero⟩)
    · rcases loaded.apart with a | a
      · left; omega
      · right; exact a
    · intro i r hr
      obtain ⟨a,c⟩ := table_row h.segment.vaddr h.segment.offset idx 0 i r hr
      have mem := perm.mem_iff.mp (List.mem_of_getElem? hr)
      have a := tab _ a
      have c := tab _ c
      simp only [Nat.zero_add] at a c
      exact ⟨address_back (near r mem).1 (rowsLow r mem).1 a,
        address_back (near r mem).2 (rowsLow r mem).2 (by rw [← c]; congr 1; omega)⟩
  have some_ : 0 < idx.length := by
    have := serves.walks.short
    rw [serves.same.length_eq,FrameWalk.rows_length]
    simp only [Bool.toNat_true] at this
    omega
  obtain ⟨regions,read⟩ := reads serves some_
  rw [count] at read
  exact ⟨⟨_,regions,read,correct serves sorted (by rw [livesAre]; exact same)⟩⟩

/-- The file has the bytes `out` at position `p`. -/
def Has (b : ByteArray) (p : Nat) (out : List U8) : Prop := ∀ (i : Nat) x, out[i]? = some x → bytes b (p+i) = x.val

theorem Has.number {p : Nat} {out : List U8} (h : Has b p out) : ∀ (n k : Nat), k+n ≤ out.length →
    number b (p+k) n = Stub.unsigned ((out.drop k).take n)
  | 0, _, _ => rfl
  | n+1, k, fit => by
    have := Has.number h n (k+1) (by omega)
    rw [List.drop_eq_getElem_cons (show k < out.length by omega),List.take_succ_cons,Stub.unsigned,← this,
      ← h k _ (List.getElem?_eq_getElem (by omega))]
    simp only [Relr.Elf.number,Relr.Store.read,List.range_succ_eq_map,List.map_cons,List.map_map,Relr.value,Nat.add_zero]
    congr 3
    apply List.map_congr_left
    intro i _
    simp only [Function.comp,Nat.succ_eq_add_one]
    congr 1; omega

theorem Has.cells {p : Nat} {out : List U8} {cells : List Cell} (h : Has b p out) (held : FrameImage.Holds out p cells) :
    InFile b cells := by
  intro c hc
  obtain ⟨le,fit,is⟩ := held c hc
  rw [← is,← h.number _ _ fit]
  congr 1; omega

theorem placed_length (frames : Nat) : ∀ (ps : List Piece) (off : Nat) (out : List U8), Placed frames off ps out →
    frames+off+out.length+8 < 18446744073709551616 → off+out.length+4 < 4294967296 →
    (∀ at_ c origin r, (at_,Piece.fde c origin r) ∈ spots off ps →
      origin ≤ at_ ∧ ∃ v, Frames.relative r.span.start (frames+at_+8) = .ok v) → out.length = (ps.map Piece.size).sum
  | [], _, _, h, _, _, _ => by rw [h]; rfl
  | p :: ps, off, out, h, room, short, reach => by
    obtain ⟨a,b,rfl,rest,mine⟩ := h
    simp only [List.length_append] at room short
    have first : a.length = p.size := by
      cases p with
      | cie c => simp only at mine; subst mine; simp [Piece.size]
      | fde c origin r =>
        obtain ⟨after,near⟩ := reach off c origin r (by simp [spots])
        exact (record_holds frames 0 origin off r a mine after (by omega) (by omega) near).1
    have := placed_length frames ps _ b rest (by omega) (by omega) fun at_ c origin r h =>
      reach at_ c origin r (List.mem_cons_of_mem _ h)
    rw [List.length_append,List.map_cons,List.sum_cons,first,this]

/-- The rows are for functions that are not empty, and for records of the section. -/
theorem row_facts (base : Nat) : ∀ (ps : List Piece) (off : Nat) (fresh : Bool), Regular fresh ps →
    ∀ r ∈ pieceRows base (spots off ps), r.span.start < 2^64 ∧ 0 < r.span.size ∧ r.fde ≤ base+off+(ps.map Piece.size).sum
  | [], _, _, _, _, h => by simp [spots,pieceRows] at h
  | .cie c :: ps, off, _, h, r, hr => by
    have := row_facts base ps _ _ h.2.2 r (by simpa [spots,pieceRows,Piece.row] using hr)
    refine ⟨this.1,this.2.1,?_⟩
    simp only [List.map_cons,List.sum_cons]; omega
  | .fde c o v :: ps, off, _, h, r, hr => by
    simp only [spots,pieceRows,List.filterMap_cons,Piece.row,List.mem_cons] at hr
    simp only [List.map_cons,List.sum_cons]
    rcases hr with rfl | hr
    · exact ⟨h.2.2.2.2.2.1,h.2.2.2.1,by simp only; omega⟩
    · have := row_facts base ps _ _ h.2.2.2.2.2.2 r hr
      exact ⟨this.1,this.2.1,by omega⟩

/-- **Bald's unwind sections in a linked file.** `body` is what the assumed glue leaves of the records `ps`, and Bald's header
writer makes the search table. If the file has both, a zero after the records, and program headers for them, then the
reference finds exactly one correct entry for each live function of the program. -/
theorem written (par : bald_par.Par) (x : Audit.Input) (l : LinkPlan.Layout) (frames hdr : U64) (file : Nat)
    (body : List U8) (ps : List Piece) (wrote : Placed frames.val 0 ps body)
    (regular : Regular false ps) (starts : ∃ c rest, ps = .cie c :: rest) (joined : Joined frames.val (spots 0 ps))
    (same : (x.records.map (Audit.placed l)).Perm ((owned ps).map (·.2)))
    (sorted : (index (pieceRows frames.val (spots 0 ps))).Pairwise Before)
    (room : frames.val+body.length+8 < 18446744073709551616) (short : body.length+4 < 4294967296)
    (low : hdr.val+4 < 2^64) (back : ∃ v, Frames.relative frames.val (hdr.val+4) = .ok v)
    (near : ∀ r ∈ pieceRows frames.val (spots 0 ps),
      (∃ v, Frames.relative r.span.start hdr.val = .ok v) ∧ ∃ v, Frames.relative r.fde hdr.val = .ok v)
    (table : Slice (U64 × U64)) (count : U32) (rows : Sorted (pieceRows frames.val (spots 0 ps)) table.val)
    (counted : count.val = table.val.length) (out : Slice U8) (size : out.val.length = 12+8*table.val.length) :
    ∃ r, bald_eh_frame_hdr.write false false par out hdr frames table count = ok (.Ok (),r) ∧
      ∀ (b : ByteArray) (h : Program) (rest : Nat), h.segment.vaddr = hdr.val →
        Has b file (body ++ [0#u8,0#u8,0#u8,0#u8]) → Has b h.segment.offset r.val →
        Loaded b frames.val file rest body.length x.records.length h x.job.options.sharedCode → body.length+4 ≤ rest →
        Nonempty (Audit.Indexed x l b) := by
  have reach := fun at_ c origin r h => (joined at_ c origin r h).2
  have length := placed_length frames.val ps 0 body wrote (by omega) (by omega) reach
  have facts := row_facts frames.val ps 0 false regular
  have kept : (index (pieceRows frames.val (spots 0 ps))).Perm (pieceRows frames.val (spots 0 ps)) := List.mergeSort_perm ..
  obtain ⟨r,run,head⟩ := header_holds par frames hdr _ sorted (fun r hr => (facts r hr).2.1) back
    (fun r hr => near r (kept.mem_iff.mp hr)) low table count rows counted out size
  refine ⟨r,run,fun b h rest at_ hasBody hasHead loaded fits => ?_⟩
  have held := pieces_hold frames.val file ps 0 body wrote (by omega) (by omega) reach
  rw [length] at loaded fits
  refine indexed x l frames.val file rest ps h regular starts joined (fun c hc => ?_) fits loaded same sorted
    (by omega) (fun r hr => ⟨(facts r hr).1,by have := (facts r hr).2.2; omega⟩) (by rw [at_]; exact back) (by rw [at_]; exact near)
  rcases List.mem_append.mp hc with hc | hc
  · refine hasBody.cells ?_ c hc
    refine .append ?_ ?_
    · have := FrameImage.Holds.within [] [0#u8,0#u8,0#u8,0#u8] (show FrameImage.Holds body (file+([] : List U8).length) _ from held)
      simpa only [List.nil_append] using this
    · have := holds_cell body [0#u8,0#u8,0#u8,0#u8] [] file _ 4 0 rfl rfl (by decide)
      rw [List.append_nil,length] at this
      exact this
  · rw [at_] at hc
    exact hasHead.cells (head _) c hc

#print axioms indexed
#print axioms written
end FrameIndexed
