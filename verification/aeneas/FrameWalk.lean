import LinkReferenceFrameStream

/-! What the reference's reader of unwind sections accepts. `Stream.read` finds the records of an image
by its program headers and walks them. Here are conditions on the bytes under which it succeeds, and
the rows that it then returns. -/
open LinkObjects LinkObjects.Unwind LinkReference LinkReference.Frames Relr.Elf Relr.Mapping
namespace FrameWalk

/-- A record after the first CIE. An FDE names the offset of its CIE. -/
inductive Item where
  | cie
  | fde (origin : Nat) (r : Live)

def Item.size : Item → Nat
  | .cie => 24
  | .fde _ r => 16+r.instructions.length

def fdes : List Item → Nat
  | [] => 0
  | .cie :: is => fdes is
  | .fde .. :: is => fdes is + 1

/-- The FDEs from `off` on, by address. -/
def rows (base : Nat) : Nat → List Item → List Unwind.Row
  | _, [] => []
  | off, .cie :: is => rows base (off+24) is
  | off, .fde _ r :: is => ⟨r.span,base+off⟩ :: rows base (off+(16+r.instructions.length)) is

/-- The functions that they describe. -/
def lives : List Item → List Live
  | [] => []
  | .cie :: is => lives is
  | .fde _ r :: is => r :: lives is

def stop : Nat → List Item → Nat
  | off, [] => off
  | off, i :: is => stop (off+i.size) is

/-- The section at file position `file` holds these records from `off` on, and the reader accepts them after
the CIEs at `cies`. `fresh` says that no FDE has followed the last CIE, which may be neither the end
nor before another CIE. The stream ends with the readable data or with a zero. -/
def Walks (b : ByteArray) (file base size : Nat) : Nat → List Nat → Bool → List Item → Prop
  | off, _, fresh, [] => fresh = false ∧ (off = size ∨ off+4 ≤ size ∧ number b (file+off) 4 = 0)
  | off, cies, fresh, .cie :: is => fresh = false ∧ off+24 ≤ size ∧ number b (file+off) 4 = 20 ∧
      number b (file+off+4) 4 = 0 ∧ Cfi.isCie b (file+off) = true ∧ Walks b file base size (off+24) (off :: cies) true is
  | off, cies, _, .fde origin r :: is =>
      let n := 16+r.instructions.length
      20 ≤ n ∧ n%4 = 0 ∧ off+n ≤ size ∧ number b (file+off) 4 + 4 = n ∧
      origin ∈ cies ∧ origin ≤ off ∧ number b (file+off+4) 4 = off+4-origin ∧ number b (file+off+16) 1 = 0 ∧
      Stream.address b (file+off+8) (base+off+8) = .ok r.span.start ∧ number b (file+off+12) 4 = r.span.size ∧
      0 < r.span.size ∧ r.span.size < 2^31 ∧ Relr.Store.read (bytes b) (file+off+16) r.instructions.length = r.instructions ∧
      Walks b file base size (off+n) cies false is

variable {b : ByteArray} {file base size : Nat}

/-- Each CIE needs an FDE, so the reader's limit on the number of records is enough. -/
theorem Walks.short : ∀ {is : List Item} {off : Nat} {cies : List Nat} {fresh : Bool},
    Walks b file base size off cies fresh is → is.length + fresh.toNat ≤ 2*fdes is
  | [], _, _, _, h => by simp [h.1]
  | .cie :: is, _, _, _, h => by
    have := Walks.short h.2.2.2.2.2
    simp only [h.1,fdes,List.length_cons,Bool.toNat_true,Bool.toNat_false] at this ⊢
    omega
  | .fde .. :: is, _, _, fresh, h => by
    have := Walks.short h.2.2.2.2.2.2.2.2.2.2.2.2.2
    have := fresh.toNat_le
    simp only [fdes,List.length_cons,Bool.toNat_false] at *
    omega

/-- The state of the reader's loop: its result, the offset, the CIEs so far, whether the last one is unused,
the number of FDEs that are left and those read, the last one first. -/
abbrev State := Option (List Unwind.Row × Table) × Nat × List Nat × Bool × Nat × List Unwind.Row

def ends (size off : Nat) : Nat := if off = size then off else off+4

private theorem loop (t : Table) (f : Nat → State → ResultOf (ForInStep State))
    (done : ∀ x off cies fresh rs, off = t.size ∨ off+4 ≤ t.size ∧ number b (t.offset+off) 4 = 0 →
      f x (none,off,cies,fresh,0,rs) = .ok (.done (some (rs.reverse,{t with size := ends t.size off}),off,cies,fresh,0,rs)))
    (cie : ∀ x off cies left rs, off+24 ≤ t.size → number b (t.offset+off) 4 = 20 → number b (t.offset+off+4) 4 = 0 →
      Cfi.isCie b (t.offset+off) = true →
      f x (none,off,cies,false,left+1,rs) = .ok (.yield (none,off+24,off :: cies,true,left+1,rs)))
    (fde : ∀ x off cies fresh left rs origin (s : Span) n, 20 ≤ n → n%4 = 0 → off+n ≤ t.size →
      number b (t.offset+off) 4 + 4 = n → origin ∈ cies → origin ≤ off → number b (t.offset+off+4) 4 = off+4-origin →
      number b (t.offset+off+16) 1 = 0 → Stream.address b (t.offset+off+8) (base+off+8) = .ok s.start →
      number b (t.offset+off+12) 4 = s.size → 0 < s.size → s.size < 2^31 →
      f x (none,off,cies,fresh,left+1,rs) = .ok (.yield (none,off+n,cies,false,left,⟨s,base+off⟩ :: rs))) :
    ∀ (is : List Item) (xs : List Nat) (off : Nat) (cies : List Nat) (fresh : Bool) (rs : List Unwind.Row),
      Walks b t.offset base t.size off cies fresh is → is.length < xs.length →
      ∃ s, forIn xs (none,off,cies,fresh,fdes is,rs) f =
        .ok (some (rs.reverse ++ rows base off is,{t with size := ends t.size (stop off is)}),s)
  | _, [], _, _, _, _, _, more => by simp at more
  | [], x :: xs, off, cies, fresh, rs, h, _ => by
    refine ⟨(off,cies,fresh,0,rs),?_⟩
    rw [List.forIn_cons,fdes,done x off cies fresh rs h.2]
    simp [rows,stop,Bind.bind,Except.bind,pure,Except.pure]
  | .cie :: is, x :: xs, off, cies, fresh, rs, h, more => by
    obtain ⟨rfl,a,b',c,d,rest⟩ := h
    have some_ := rest.short
    simp only [Bool.toNat_true] at some_
    obtain ⟨left,is_⟩ : ∃ left, fdes is = left+1 := ⟨fdes is-1,by omega⟩
    obtain ⟨s,run⟩ := loop t f done cie fde is xs (off+24) (off :: cies) true rs rest (by simpa using more)
    refine ⟨s,?_⟩
    rw [List.forIn_cons,fdes,is_,cie x off cies left rs a b' c d]
    rw [is_] at run
    exact run
  | .fde origin v :: is, x :: xs, off, cies, fresh, rs, h, more => by
    obtain ⟨a,b',c,d,e,f',g,i,j,k,l,m,_,rest⟩ := h
    obtain ⟨s,run⟩ := loop t f done cie fde is xs (off+(16+v.instructions.length)) cies false (⟨v.span,base+off⟩ :: rs) rest (by simpa using more)
    refine ⟨s,?_⟩
    rw [List.forIn_cons,fdes,fde x off cies fresh (fdes is) rs origin v.span _ a b' c d e f' g i j k l m]
    refine Eq.trans run ?_
    simp [rows,stop,Item.size]

/-- **The walk.** After a first CIE, the reader returns the FDEs of such a stream in order. -/
theorem walked (t : Table) (is : List Item) {shared : Bool} (found : Stream.readonly b base 24 shared = .ok t) (inside : t.offset+t.size ≤ b.size)
    (first : Cfi.isCie b t.offset = true) (walks : Walks b t.offset base t.size 24 [0] true is) :
    Stream.walk b base (fdes is) shared = .ok (rows base 24 is,{t with size := ends t.size (stop 24 is)}) := by
  have short := walks.short
  unfold Stream.walk
  simp only [found,need,inside,first,decide_true,Bool.and_true,ite_true,Bind.bind,Except.bind,
    Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size]
  generalize run : (forIn (List.range' 0 _) _ _ : ResultOf State) = r
  obtain ⟨s,rfl⟩ : ∃ s, r = .ok (some (([] : List Unwind.Row).reverse ++ rows base 24 is,{t with size := ends t.size (stop 24 is)}),s) := by
    rw [← run]
    refine loop t _ ?_ ?_ ?_ is _ 24 [0] true [] walks ?_
    case refine_4 => simp only [List.length_range',Bool.toNat_true] at short ⊢; omega
    all_goals clear run
    case refine_1 =>
      intro x off cies fresh rs h
      by_cases e : off = t.size
      · simp [e,ends,pure,Except.pure]
      · obtain ⟨room,zero⟩ := h.resolve_left e
        simp [e,ends,room,zero,pure,Except.pure]
    case refine_2 =>
      intro x off cies left rs room size zero cie
      simp [size,zero,cie,room,pure,Except.pure]
    case refine_3 =>
      intro x off cies fresh left rs origin s n least four room size mem before back aug pc len pos small
      have some_ : off+4-origin ≠ 0 := by omega
      have there : off+4-(off+4-origin) = origin := by omega
      simp [size,least,four,room,back,some_,there,mem,aug,pc,len,pos,small,pure,Except.pure]
  rfl

/-- Records lie one after another, so an address belongs to one FDE only. -/
theorem Walks.apart : ∀ {is : List Item} {off : Nat} {cies : List Nat} {fresh : Bool},
    Walks b file base size off cies fresh is →
      (rows base off is).Pairwise (fun x y => x.fde < y.fde) ∧ ∀ r ∈ rows base off is, base+off ≤ r.fde
  | [], _, _, _, _ => by simp [rows]
  | .cie :: is, _, _, _, h => by
    obtain ⟨a,c⟩ := Walks.apart h.2.2.2.2.2
    exact ⟨a,fun r hr => by have := c r hr; omega⟩
  | .fde .. :: is, _, _, _, h => by
    have large := h.1
    obtain ⟨a,c⟩ := Walks.apart h.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨List.pairwise_cons.mpr ⟨fun r hr => ?_,a⟩,fun r hr => ?_⟩
    · have := c r hr; simp only; omega
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact Nat.le_refl _
      · have := c r hr; omega

theorem rows_length : ∀ (is : List Item) (off : Nat), (rows base off is).length = fdes is
  | [], _ => rfl
  | .cie :: is, _ => rows_length is _
  | .fde .. :: is, _ => by simp [rows,fdes,rows_length is]

theorem find_row {l : List Unwind.Row} (apart : l.Pairwise fun x y => x.fde < y.fde) {r : Unwind.Row} (mem : r ∈ l) :
    l.find? (·.fde == r.fde) = some r := by
  induction l with
  | nil => simp at mem
  | cons x l ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | mem
    · simp
    · have := first r mem
      rw [List.find?_cons_of_neg (by simp; omega)]
      exact ih rest mem

theorem gathered {α β : Type} (f : α → ResultOf β) : ∀ (xs : List α) (ys : List β), xs.length = ys.length →
    (∀ (i : Nat) x y, xs[i]? = some x → ys[i]? = some y → f x = .ok y) → xs.mapM f = .ok ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, n, h => by
    rw [List.mapM_cons,h 0 x y rfl rfl,gathered f xs ys (by simpa using n) fun i a c p q => h (i+1) a c (by simpa using p) (by simpa using q)]
    rfl

/-- A file whose program headers lead to such a stream and to a search table for it. `file` is where the stream begins and
`size` how much of it is readable. -/
structure Serves (b : ByteArray) (base file size : Nat) (is : List Item) (index : List Unwind.Row) (h : Program) (shared : Bool := false) : Prop where
  bounded : Stripped.bounded b = true
  sound : layoutOk (segments b) b.size = true
  sole : (loads b).filter (·.segment.kind == 0x6474e550) = [h]
  /-- The table is read-only and begins where its own header says. -/
  mapped : ∃ rest, Stream.readonly b h.segment.vaddr (12+index.length*8) shared = .ok ⟨h.segment.vaddr,h.segment.offset,rest⟩
  exact : h.segment.filesz = 12+index.length*8 ∧ h.segment.memsz = 12+index.length*8
  flags : h.flags = 4
  tag : number b h.segment.offset 4 = 0x3b031b01
  count : number b (h.segment.offset+8) 4 = index.length
  points : Stream.address b (h.segment.offset+4) (h.segment.vaddr+4) = .ok base
  records : Stream.readonly b base 24 shared = .ok ⟨base,file,size⟩
  inside : file+size ≤ b.size
  first : Cfi.isCie b file = true
  walks : Walks b file base size 24 [0] true is
  apart : base+ends size (stop 24 is) ≤ h.segment.vaddr ∨ h.segment.vaddr+(12+index.length*8) ≤ base
  same : index.Perm (rows base 24 is)
  keys : ∀ (i : Nat) r, index[i]? = some r →
    Stream.address b (h.segment.offset+12+8*i) h.segment.vaddr = .ok r.span.start ∧
    Stream.address b (h.segment.offset+12+8*i+4) h.segment.vaddr = .ok r.fde

/-- **The reference reads such a file**, and returns the FDEs in the order of the stream and of the search table. -/
theorem reads {is : List Item} {index : List Unwind.Row} {h : Program} {shared : Bool} (s : Serves b base file size is index h shared) (some_ : 0 < index.length) :
    ∃ regions, Stream.read b index.length shared = .ok ⟨⟨rows base 24 is,index⟩,regions⟩ := by
  obtain ⟨rest,mapped⟩ := s.mapped
  have many : index.length = fdes is := by rw [s.same.length_eq,rows_length]
  have walk := walked ⟨base,file,size⟩ is s.records s.inside s.first s.walks
  rw [← many] at walk
  have positive : (index.length == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have apart : (decide (base+ends size (stop 24 is) ≤ h.segment.vaddr) || decide (h.segment.vaddr+(12+index.length*8) ≤ base)) = true := by
    simpa using s.apart
  refine ⟨some ⟨⟨base,file,ends size (stop 24 is)⟩,⟨h.segment.vaddr,h.segment.offset,12+index.length*8⟩⟩,?_⟩
  unfold Stream.read
  simp only [s.bounded,s.sound,s.sole,mapped,s.exact.1,s.exact.2,s.flags,s.tag,s.count,s.points,walk,need,Bind.bind,Except.bind,
    Bool.and_self,ite_true,beq_self_eq_true]
  simp only [positive,apart,beq_iff_eq,Bool.false_and,Bool.false_eq_true,ite_false,ite_true]
  generalize run : (List.mapM _ (List.range index.length) : ResultOf (List Unwind.Row)) = r
  obtain rfl : r = .ok index := by
    rw [← run]
    refine gathered _ _ _ (by simp) fun i x r hx hr => ?_
    obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hx
    rw [List.getElem_range]
    obtain ⟨pc,ptr⟩ := s.keys i r hr
    have mem := s.same.mem_iff.mp (List.mem_of_getElem? hr)
    simp only [pc,ptr,find_row s.walks.apart.1 mem,ite_true]
    rfl
  rfl

/-- Bytes in the file behind a mapped address are what the program sees there. -/
theorem seen {address len file : Nat} (ok : layoutOk (segments b) b.size = true)
    (range : mapRange (segments b) b.size address len = some file) :
    memory b address len = (Relr.Store.read (bytes b) file len).map some := by
  unfold memory Relr.Store.read
  rw [List.map_map]
  apply List.map_congr_left
  intro i inside
  exact (loaded_range ok range (bytes b) i (List.mem_range.mp inside)).2

/-- The records are in one load. -/
theorem in_load {rest : Nat} {shared : Bool} (sound : layoutOk (segments b) b.size = true) (found : Stream.readonly b base 24 shared = .ok ⟨base,file,rest⟩) (k n : Nat) (pos : 0 < n) (fit : k+n ≤ rest) :
    mapRange (segments b) b.size (base+k) n = some (file+k) := by
  unfold Stream.readonly at found
  cases a : (loads b).find? (fun h => hit base h.segment) with
  | none => simp [a] at found
  | some h =>
    cases c : mapRange (segments b) b.size base 24 with
    | none => simp [a,c] at found
    | some off =>
      obtain ⟨s,sel,ok,room,at_⟩ := mapRange_spec.mp c
      have same : s = h.segment := by
        have : (segments b).find? (hit base) = some h.segment := by
          rw [segments,List.find?_map]; simp only [Function.comp_def,a,Option.map_some]
        rw [this] at sel; exact (Option.some.inj sel).symm
      simp only [a,c,need,Bind.bind,Except.bind] at found
      split at found
      · cases found
      · rename_i some_
        simp only [pure,Except.pure,Except.ok.injEq,Table.mk.injEq,true_and] at found
        obtain ⟨rfl,rfl⟩ := found
        subst same
        have has := List.find?_some sel
        simp only [hit,well,decide_eq_true_eq] at has ok
        have here : hit (base+k) h.segment = true := by simp only [hit,decide_eq_true_eq]; omega
        have mem := List.mem_of_find?_eq_some sel
        cases other : (segments b).find? (hit (base+k)) with
        | none => exact absurd here (List.find?_eq_none.mp other _ mem)
        | some t =>
          have hits := List.find?_some other
          have both := List.all_eq_true.mp sound _ mem
          simp only [has.1,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at both
          have own := List.all_eq_true.mp sound _ (List.mem_of_find?_eq_some other)
          simp only [hit,decide_eq_true_eq] at hits
          simp only [hits.1,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,well,decide_eq_true_eq] at own
          have one : h.segment = t := by
            rcases both.2 t (List.mem_of_find?_eq_some other) with x | x | x
            · exact absurd hits.1 x
            · exact x
            · exfalso; have := x.1; have := own.1; omega
          subst one
          refine mapRange_spec.mpr ⟨_,other,by simp only [well,decide_eq_true_eq]; exact ok,by omega,?_⟩
          unfold translate at at_ ⊢; omega

theorem program {shared : Bool} (sound : layoutOk (segments b) b.size = true) (records : Stream.readonly b base 24 shared = .ok ⟨base,file,size⟩)
    (inside : file+size ≤ b.size) (off n : Nat) (sp : Span) (least : 20 ≤ n) (fit : off+n ≤ size) (len : number b (file+off) 4 + 4 = n) :
    Stream.instructions b ⟨sp,base+off⟩ = some (Relr.Store.read (bytes b) (file+off+16) (n-16)) := by
  have a := seen sound (in_load sound records off 4 (by omega) (by omega))
  have c := seen sound (in_load sound records (off+16) (n-16) (by omega) (by omega))
  have there (l : List Nat) : (l.map some).mapM (id : Option Nat → Option Nat) = some l := by
    induction l with
    | nil => rfl
    | cons x l ih => rw [List.map_cons,List.mapM_cons,ih]; rfl
  have len' : Relr.value (Relr.Store.read (bytes b) (file+off) 4) = n-4 := by change number b (file+off) 4 = _; omega
  simp only [Stream.instructions,a,there,Option.bind_eq_bind,Option.bind_some,len']
  rw [show n-4-12 = n-16 by omega,Nat.add_assoc,c,there]
  simp [guard,show 16 ≤ n-4 by omega,show n-4+4 ≤ b.size by omega,Nat.add_assoc]

theorem Walks.programs {shared : Bool} (sound : layoutOk (segments b) b.size = true) (records : Stream.readonly b base 24 shared = .ok ⟨base,file,size⟩)
    (inside : file+size ≤ b.size) : ∀ {is : List Item} {off : Nat} {cies : List Nat} {fresh : Bool},
      Walks b file base size off cies fresh is → ∀ x ∈ lives is, ∃ r ∈ rows base off is, r.span = x.span ∧
        Stream.instructions b r = some x.instructions
  | [], _, _, _, _ => by simp [lives]
  | .cie :: is, _, _, _, h => by
    have := Walks.programs sound records inside h.2.2.2.2.2
    exact this
  | .fde o v :: is, off, _, _, h => by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨_,List.mem_cons_self,rfl,?_⟩
      rw [program sound records inside off _ x.span h.1 h.2.2.1 h.2.2.2.1,Nat.add_sub_cancel_left,h.2.2.2.2.2.2.2.2.2.2.2.2.1]
    · obtain ⟨r,hr,a⟩ := Walks.programs sound records inside h.2.2.2.2.2.2.2.2.2.2.2.2.2 x hx
      exact ⟨r,List.mem_cons_of_mem _ hr,a⟩

theorem spans : ∀ (is : List Item) (off : Nat), (rows base off is).map (·.span) = (lives is).map (·.span)
  | [], _ => rfl
  | .cie :: is, _ => spans is _
  | .fde _ r :: is, _ => by simp [rows,lives,spans is]

/-- **What it reads is correct** for these functions, if the table is sorted and no two of them overlap. -/
theorem correct {is : List Item} {index : List Unwind.Row} {h : Program} {shared : Bool} (s : Serves b base file size is index h shared)
    (sorted : index.Pairwise Before) {wanted : List Live} (same : wanted.Perm (lives is)) :
    Stream.Correct b wanted ⟨rows base 24 is,index⟩ := by
  refine ⟨⟨?_,s.same,sorted⟩,fun x hx => ?_⟩
  · refine (s.same.map _).trans ?_
    rw [spans]
    exact (same.map _).symm
  · obtain ⟨r,hr,span,run⟩ := s.walks.programs s.sound s.records s.inside x (same.mem_iff.mp hx)
    exact ⟨r,hr,span,by simp [run],fun a ha => .inl (by simpa [run] using ha.symm)⟩

#print axioms reads
#print axioms correct
end FrameWalk
