import MachoLinkInPlace
import CoreLinkFill

/-! From a whole section to one piece of it. Bald relocates the sections that it cuts, and the claim asks about each piece, which can be smaller. -/
namespace MachoLink.InPlace
open CoreLink MachoLink.Reloc MachoLink.Meaning

/-- What is at `p` in the piece is at `k+p` in the section. -/
def moved (k : Nat) : Reloc.Output → Reloc.Output
  | .store ps => .store (ps.map fun p => { p with offset := k+p.offset })
  | .pointer p => .pointer { p with offset := k+p.offset }

/-- Bytes `k` to `k+n`. -/
abbrev piece (d : ByteArray) (k n : Nat) : ByteArray := d.extract k (k+n)

theorem piece_get (d : ByteArray) (k n j : Nat) : (piece d k n).data[j]? = if j < n then d.data[k+j]? else none := by
  simp only [ByteArray.data_extract,Array.getElem?_extract]
  by_cases h : j < n
  · rw [ite_eq_left h]
    split
    · rfl
    · exact (Array.getElem?_eq_none (by omega)).symm
  · rw [ite_eq_right h,ite_eq_right (by omega)]

theorem piece_size {d : ByteArray} {k n : Nat} (room : k+n ≤ d.size) : (piece d k n).size = n := by
  rw [ByteArray.size_extract]; omega

theorem piece_eq {a b : ByteArray} (same : ∀ j : Nat, a.data[j]? = b.data[j]?) : a = b :=
  ByteArray.ext (Array.ext_getElem? same)

/-- A field in the piece is the same field of the section. -/
theorem field_piece {d : ByteArray} {k n p m : Nat} (room : k+n ≤ d.size) (fits : p+m ≤ n) : field (piece d k n) p m = field d (k+p) m := by
  have byte (i : Nat) (h : i < m) : Relr.Elf.bytes (piece d k n) (p+i) = Relr.Elf.bytes d (k+p+i) := by
    have get : ∀ (d : ByteArray) j, Relr.Elf.bytes d j = (d.data[j]?.map UInt8.toNat).getD 0 := by
      intro d j
      unfold Relr.Elf.bytes
      split
      · rename_i lt; rw [Array.getElem?_eq_getElem (show j < d.data.size from lt)]; rfl
      · rename_i ge; rw [Array.getElem?_eq_none (Nat.le_of_not_lt ge)]; rfl
    rw [get,get,piece_get,ite_eq_left (by omega),Nat.add_assoc]
  unfold field
  rw [piece_size room,ite_eq_left fits,ite_eq_left (by omega)]
  congr 1
  unfold Relr.Elf.number
  congr 1
  unfold Relr.Store.read
  exact List.map_congr_left fun i mem => byte i (List.mem_range.mp mem)

private theorem put_at {b c x : ByteArray} {p : Nat} (ok : Patch.put b p x = .ok c) (j : Nat) :
    c.data[j]? = if p ≤ j ∧ j < p+x.size then x.data[j-p]? else b.data[j]? := by
  obtain ⟨size,room,here,out⟩ := Patch.put_exact ok
  split
  · rename_i h
    have get := congrArg (fun d : ByteArray => d.data[j-p]?) here
    simp only [ByteArray.data_extract,Array.getElem?_extract] at get
    have sc : c.data.size = b.size := size
    rw [ite_eq_left (by omega),show p+(j-p) = j by omega] at get
    exact get
  · exact out j (by omega)

/-- A patch inside the piece. -/
private theorem put_inside {b c x : ByteArray} {k n p : Nat} (room : k+n ≤ b.size) (fits : p+x.size ≤ n) (ok : Patch.put b (k+p) x = .ok c) :
    Patch.put (piece b k n) p x = .ok (piece c k n) := by
  have size := (Patch.put_exact ok).1
  have made : ∃ e, Patch.put (piece b k n) p x = .ok e := ⟨_,by unfold Patch.put; rw [ite_eq_left (by rw [piece_size room]; exact fits)]⟩
  obtain ⟨e,made⟩ := made
  rw [made]
  congr 1
  refine piece_eq fun j => ?_
  rw [put_at made,piece_get,piece_get,put_at ok]
  by_cases h : j < n
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases i : p ≤ j ∧ j < p+x.size
    · rw [ite_eq_left i,ite_eq_left (by omega),show k+j-(k+p) = j-p by omega]
    · rw [ite_eq_right i,ite_eq_right (by omega)]
  · rw [ite_eq_right h,ite_eq_right h,ite_eq_right (by omega)]

/-- One outside of it. -/
private theorem put_outside {b c x : ByteArray} {k n p : Nat} (apart : ∀ j, p ≤ j → j < p+x.size → ¬(k ≤ j ∧ j < k+n)) (ok : Patch.put b p x = .ok c) : piece c k n = piece b k n := by
  have size := (Patch.put_exact ok).1
  refine piece_eq fun j => ?_
  rw [piece_get,piece_get,put_at ok]
  by_cases h : j < n
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right fun i => apart (k+j) i.1 i.2 ⟨by omega,by omega⟩]
  · rw [ite_eq_right h,ite_eq_right h]

private abbrev puts (ps : List Patch) (d : ByteArray) : Result ByteArray := ps.foldlM (fun b p => Patch.put b p.offset (le p.width p.value)) d

private theorem puts_size {ps : List Patch} : ∀ {b c : ByteArray}, puts ps b = .ok c → c.size = b.size := by
  induction ps with
  | nil => intro b c ok; cases ok; rfl
  | cons p ps ih =>
    intro b c ok
    rw [puts,List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    exact (ih more).trans (Patch.put_exact one).1

private theorem puts_inside {k n : Nat} {ps : List Patch} : ∀ {b c : ByteArray}, k+n ≤ b.size → (∀ p ∈ ps, p.offset+p.width ≤ n) →
    puts (ps.map fun p => { p with offset := k+p.offset }) b = .ok c → puts ps (piece b k n) = .ok (piece c k n) := by
  induction ps with
  | nil => intro b c _ _ ok; cases ok; rfl
  | cons p ps ih =>
    intro b c room fits ok
    rw [List.map_cons,puts,List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    rw [puts,List.foldlM_cons,put_inside room (by rw [le_size]; exact fits p (.head _)) one]
    exact ih ((Patch.put_exact one).1 ▸ room) (fun q mem => fits q (.tail _ mem)) more

private theorem puts_outside {k n : Nat} {ps : List Patch} : ∀ {b c : ByteArray}, (∀ p ∈ ps, ∀ j, p.offset ≤ j → j < p.offset+p.width → ¬(k ≤ j ∧ j < k+n)) →
    puts ps b = .ok c → piece c k n = piece b k n := by
  induction ps with
  | nil => intro b c _ ok; cases ok; rfl
  | cons p ps ih =>
    intro b c apart ok
    rw [puts,List.foldlM_cons] at ok
    obtain ⟨m,one,more⟩ := bind_ok.mp ok
    exact (ih (fun q mem => apart q (.tail _ mem)) more).trans (put_outside (by rw [le_size]; exact apart p (.head _)) one)

/-- The fields of a section, `ws`, and those of them that are in the piece, `vs`. -/
inductive Shares (data : ByteArray) (k n : Nat) : List Want → List Want → Prop
  | nil : Shares data k n [] []
  | skip {w ws vs} (out : ∀ j, w.touches j → ¬(k ≤ j ∧ j < k+n)) (more : Shares data k n ws vs) : Shares data k n (w :: ws) vs
  | keep {w v ws vs} (fits : ∀ o, v.out (piece data k n) = .ok o → match o with
        | .store ps => ∀ p ∈ ps, p.offset+p.width ≤ n
        | .pointer p => p.offset+8 ≤ n)
      (same : ∀ o, w.out data = .ok o → ∃ o', v.out (piece data k n) = .ok o' ∧ o = moved k o') (more : Shares data k n ws vs) : Shares data k n (w :: ws) (v :: vs)

private theorem patches_cons (o : Reloc.Output) (outs : List Reloc.Output) : patches (o :: outs) = patches [o]++patches outs := by
  simp [patches,List.flatMap_cons]

private theorem filled_cons (o : Reloc.Output) (outs : List Reloc.Output) : filled (o :: outs) = filled [o]++filled outs := by
  cases o <;> simp [filled]

private theorem shares_outs {data : ByteArray} {k n : Nat} {ws vs : List Want} (h : Shares data k n ws vs) : ∀ {outs : List Reloc.Output}, ws.mapM (·.out data) = .ok outs →
    ∃ mine, vs.mapM (·.out (piece data k n)) = .ok mine ∧
      (∀ b d : ByteArray, k+n ≤ b.size → puts (patches outs) b = .ok d → puts (patches mine) (piece b k n) = .ok (piece d k n)) ∧
      (∀ j, j < n → (∀ o ∈ filled mine, j < o ∨ o+8 ≤ j) → ∀ o ∈ filled outs, k+j < o ∨ o+8 ≤ k+j) ∧
      ∀ p, .pointer p ∈ mine → p.offset+8 ≤ n ∧ .pointer { p with offset := k+p.offset } ∈ outs := by
  induction h with
  | nil => intro outs ok; cases ok; exact ⟨[],rfl,fun b d _ ok => by cases ok; rfl,by intro _ _ _ _ h; simp [filled] at h,by simp⟩
  | @skip w ws vs apart more ih =>
    intro outs ok
    rw [List.mapM_cons] at ok
    obtain ⟨o,one,ok⟩ := bind_ok.mp ok
    obtain ⟨rest,tail,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨mine,made,puts_,free,pointers⟩ := ih tail
    have within := w.within data o one
    refine ⟨mine,made,fun b d room ok => ?_,fun j lt h q mem => ?_,fun p mem => ⟨(pointers p mem).1,.tail _ (pointers p mem).2⟩⟩
    · rw [patches_cons,puts,List.foldlM_append] at ok
      obtain ⟨m,first,ok⟩ := bind_ok.mp ok
      rw [← puts_outside (fun p mem j lo hi => ?_) first]
      · exact puts_ m d (puts_size first ▸ room) ok
      · cases o with
        | store ps => exact apart j (within.patches ps rfl p (by simpa [patches] using mem) j lo hi)
        | pointer _ => simp [patches] at mem
    · rw [filled_cons] at mem
      rcases List.mem_append.mp mem with mem | mem
      · cases o with
        | store _ => simp [filled] at mem
        | pointer p =>
          have : q = p.offset := by simpa [filled] using mem
          subst this
          have := fun lo hi => apart (k+j) (within.pointer p rfl (k+j) lo hi)
          omega
      · exact free j lt h q mem
  | @keep w v ws vs fits same more ih =>
    intro outs ok
    rw [List.mapM_cons] at ok
    obtain ⟨o,one,ok⟩ := bind_ok.mp ok
    obtain ⟨rest,tail,ok⟩ := bind_ok.mp ok
    cases ok
    obtain ⟨mine,made,puts_,free,pointers⟩ := ih tail
    obtain ⟨o',own,rfl⟩ := same o one
    have fits := fits o' own
    refine ⟨o' :: mine,by rw [List.mapM_cons,own]; show (_ >>= _) = _; rw [made]; rfl,fun b d room ok => ?_,fun j lt h q mem => ?_,fun p mem => ?_⟩
    · rw [patches_cons,puts,List.foldlM_append] at ok
      obtain ⟨m,first,ok⟩ := bind_ok.mp ok
      have first' : puts (patches [o']) (piece b k n) = .ok (piece m k n) := by
        cases o' with
        | store ps =>
          refine puts_inside room (by simpa [patches] using fits) ?_
          simpa [patches,moved] using first
        | pointer p => simp only [patches,moved,List.flatMap_cons,List.flatMap_nil,List.append_nil] at first ⊢; cases first; rfl
      rw [patches_cons,puts,List.foldlM_append]
      show (puts _ _ >>= _) = _
      rw [first']
      exact puts_ m d (puts_size first ▸ room) ok
    · rw [filled_cons] at mem h
      rcases List.mem_append.mp mem with mem | mem
      · cases o' with
        | store _ => simp [filled,moved] at mem
        | pointer p =>
          have : q = k+p.offset := by simpa [filled,moved] using mem
          subst this
          have := h p.offset (List.mem_append_left _ (by simp [filled]))
          omega
      · exact free j lt (fun o m => h o (List.mem_append_right _ m)) q mem
    · cases mem with
      | head => exact ⟨fits,.head _⟩
      | tail _ mem => exact ⟨(pointers p mem).1,.tail _ (pointers p mem).2⟩

/-- **A piece of a section whose fields are filled in** has its own fields filled in. -/
theorem Done.piece {data now : ByteArray} {k n : Nat} {ws vs : List Want} (done : Done data ws now) (room : k+n ≤ data.size) (shares : Shares data k n ws vs) :
    ∃ outs, vs.mapM (·.out (InPlace.piece data k n)) = .ok outs ∧ After (InPlace.piece data k n) outs (InPlace.piece now k n) := by
  obtain ⟨⟨outs,made,⟨⟨d,whole,size,rest⟩,holds⟩,-⟩,same,-⟩ := done
  obtain ⟨mine,own,puts_,free,pointers⟩ := shares_outs shares made
  refine ⟨mine,own,⟨⟨InPlace.piece d k n,puts_ data d room whole,?_,fun j h => ?_⟩,fun p mem => ?_⟩⟩
  · rw [piece_size (same ▸ room),piece_size (size ▸ same ▸ room)]
  · rw [piece_get,piece_get]
    split
    · rename_i lt; exact rest (k+j) (free j lt h)
    · rfl
  · obtain ⟨fits,at_⟩ := pointers p mem
    rw [piece_size (same ▸ room),field_piece (same ▸ room) fits]
    exact ⟨fits,(holds _ at_).2⟩

/-! ## A fixup in the piece -/

/-- The same fixup, counted from the start of the section. -/
def behind (k : Nat) (f : Fixup) : Fixup := { f with offset := k+f.offset }

variable {turn : Rule → Aim → Aim} {c : Context} {s : Site} {f : Fixup}

/-- **It asks for the same**, if the piece has all that it looks at. -/
theorem through_piece (mild : Mild turn) {data : ByteArray} {k n : Nat} (room : k+n ≤ data.size) (fits : f.offset+f.kind.width ≤ n)
    (code : c.arch = .x64 → f.kind.code = 3 ∨ f.kind.code = 9 → 3 ≤ f.offset) {o : Reloc.Output} (ok : through turn c s (behind k f) data = .ok o) :
    ∃ o', through turn c s f (piece data k n) = .ok o' ∧ o = moved k o' := by
  obtain ⟨_,legal_,ok⟩ := bind_ok.mp ok
  obtain ⟨stored,held,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨r,a⟩,aims,ok⟩ := bind_ok.mp ok
  obtain ⟨_,width,ok⟩ := bind_ok.mp ok
  have held' : field (piece data k n) f.offset f.kind.width = .ok stored := (field_piece room fits).trans held
  have aims' : aim c s f stored = .ok (r,a) := aims
  have width' : require (r.form.width == f.kind.width) "relocation has the wrong width" = .ok () := width
  have legal' : require (legal c.arch f) s!"malformed relocation of type {f.kind.code}" = .ok () := legal_
  have same : ∃ o', emit c s f (piece data k n) stored r.form (turn r a) = .ok o' ∧ o = moved k o' := by
    have fixed {v : Int} (ok : store c s (behind k f) data r.form stored v false = .ok o) : ∃ o', store c s f (piece data k n) r.form stored v false = .ok o' ∧ o = moved k o' := by
      obtain ⟨word,low,ok⟩ := bind_ok.mp ok
      cases ok
      exact ⟨.store [⟨f.offset,r.form.width,word⟩],by unfold store; rw [low]; rfl,rfl⟩
    have either {v : Int} {direct : Bool} (from_ : direct = true → c.arch = .x64 → f.kind.code = 3 ∨ f.kind.code = 9)
        (ok : store c s (behind k f) data r.form stored v direct = .ok o) : ∃ o', store c s f (piece data k n) r.form stored v direct = .ok o' ∧ o = moved k o' := by
      by_cases x : direct = true ∧ c.arch = .x64
      · obtain ⟨rfl,x64⟩ := x
        have three := code x64 (from_ rfl x64)
        unfold store at ok ⊢
        obtain ⟨word,low,ok⟩ := bind_ok.mp ok
        rw [low]
        simp only [x64,beq_self_eq_true,Bool.and_self,ite_true] at ok
        obtain ⟨opcode,load,ok⟩ := bind_ok.mp ok
        cases ok
        have lea : loadToLea (piece data k n) f.offset = .ok ⟨f.offset-2,1,0x8d⟩ ∧ opcode = ⟨k+f.offset-2,1,0x8d⟩ := by
          unfold loadToLea at load ⊢
          obtain ⟨_,_,load⟩ := bind_ok.mp load
          obtain ⟨before,read,load⟩ := bind_ok.mp load
          obtain ⟨_,test,load⟩ := bind_ok.mp load
          cases load
          have read' : field (piece data k n) (f.offset-3) 3 = .ok before := by
            rw [field_piece room (by omega),show k+(f.offset-3) = k+f.offset-3 by omega]; exact read
          refine ⟨?_,rfl⟩
          exact bind_ok.mpr ⟨(),by simp [require,three],bind_ok.mpr ⟨before,read',bind_ok.mpr ⟨(),test,rfl⟩⟩⟩
        obtain ⟨lea,rfl⟩ := lea
        refine ⟨.store [⟨f.offset-2,1,0x8d⟩,⟨f.offset,r.form.width,word⟩],?_,?_⟩
        · simp only [x64,beq_self_eq_true,Bool.and_self,ite_true]
          show (loadToLea _ _ >>= _) = _
          rw [lea]; rfl
        · simp only [moved,List.map_cons,List.map_nil,behind]
          rw [show k+f.offset-2 = k+(f.offset-2) by omega]
      · unfold store at ok ⊢
        obtain ⟨word,low,ok⟩ := bind_ok.mp ok
        have test : (direct && c.arch == .x64) = false := by
          cases direct <;> simp_all
        rw [low]
        rw [test] at ok ⊢
        cases ok
        exact ⟨.store [⟨f.offset,r.form.width,word⟩],rfl,rfl⟩
    unfold emit at ok ⊢
    dsimp only at ok ⊢
    cases turned : turn r a with
    | bound i addend =>
      rw [turned] at ok
      obtain ⟨_,eight,ok⟩ := bind_ok.mp ok
      cases ok
      exact ⟨_,bind_ok.mpr ⟨(),eight,rfl⟩,rfl⟩
    | constant v =>
      rw [turned] at ok
      obtain ⟨_,plain,ok⟩ := bind_ok.mp ok
      obtain ⟨_,small,ok⟩ := bind_ok.mp ok
      obtain ⟨o',done,is⟩ := fixed ok
      exact ⟨o',bind_ok.mpr ⟨(),plain,bind_ok.mpr ⟨(),small,done⟩⟩,is⟩
    | address v direct =>
      rw [turned] at ok
      have from_ : direct = true → c.arch = .x64 → f.kind.code = 3 ∨ f.kind.code = 9 := by
        rintro rfl x64
        obtain ⟨t,rfl⟩ := mild _ _ _ turned
        obtain ⟨found,load⟩ := aim_direct aims'
        rw [x64] at found
        exact load_code found load
      have either := @either v direct from_
      cases form : r.form with
      | number w =>
        rw [form] at ok fixed
        dsimp only at ok ⊢
        cases inside : s.within v with
        | some v' =>
          rw [inside] at ok
          obtain ⟨_,plain,ok⟩ := bind_ok.mp ok
          obtain ⟨o',done,is⟩ := fixed ok
          exact ⟨o',bind_ok.mpr ⟨(),plain,done⟩,is⟩
        | none =>
          rw [inside] at ok
          dsimp only at ok ⊢
          split at ok
          · rename_i moves
            obtain ⟨_,eight,ok⟩ := bind_ok.mp ok
            cases ok
            exact ⟨_,by rw [ite_eq_left (show (c.slides || c.arch == .arm64e && f.kind.code == 11) = true from moves)]; exact bind_ok.mpr ⟨(),eight,rfl⟩,rfl⟩
          · rename_i still
            obtain ⟨o',done,is⟩ := fixed ok
            exact ⟨o',by rw [ite_eq_right (show ¬(c.slides || c.arch == .arm64e && f.kind.code == 11) = true from still)]; exact done,is⟩
      | _ => rw [form] at ok either; exact either ok
  obtain ⟨o',emitted,is⟩ := same
  refine ⟨o',?_,is⟩
  unfold through
  rw [legal',held']
  show (aim c s f stored >>= _) = _
  rw [aims']
  show (require _ _ >>= _) = _
  rw [width']
  exact emitted

/-- Its patches are in the piece. -/
theorem through_fits {data : ByteArray} {n : Nat} (fits : f.offset+f.kind.width ≤ n) (mild : Mild turn) (wide : 0 < f.kind.width) {o : Reloc.Output}
    (ok : through turn c s f data = .ok o) : match o with
      | .store ps => ∀ p ∈ ps, p.offset+p.width ≤ n
      | .pointer p => p.offset+8 ≤ n := by
  have within := through_within mild ok
  obtain ⟨_,_,ok⟩ := bind_ok.mp ok
  obtain ⟨stored,held,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨r,a⟩,aims,ok⟩ := bind_ok.mp ok
  obtain ⟨_,width,ok⟩ := bind_ok.mp ok
  have width : r.form.width = f.kind.width := by simpa using require_ok.mp width
  cases o with
  | store ps =>
    intro p mem
    rcases emit_patches ok p mem with ⟨at_,w⟩ | ⟨_,_,_,rfl⟩
    · omega
    · simp only; omega
  | pointer p =>
    have first := (within.pointer p rfl (p.offset+7) (by omega) (by omega)).2
    omega

/-- **How a section's field belongs to one of the piece**: what it gets is what the piece's is asked for. -/
theorem Shares.field {data : ByteArray} {k n : Nat} {w : Want} {ws vs : List Want} (more : Shares data k n ws vs) (room : k+n ≤ data.size) {c' : Context}
    (fits : f.offset+f.kind.width ≤ n) (wide : 0 < f.kind.width) (code : c'.arch = .x64 → f.kind.code = 3 ∨ f.kind.code = 9 → 3 ≤ f.offset)
    (same : ∀ o, w.out data = .ok o → apply c' s (behind k f) data = .ok o) :
    Shares data k n (w :: ws) (want (fun _ a => a) (fun _ _ t h => ⟨t,h⟩) c' s f :: vs) :=
  .keep (fun o ok => by have := through_fits fits (fun _ _ t h => ⟨t,h⟩) wide ok; cases o <;> exact this) (fun o ok => through_piece (fun _ _ t h => ⟨t,h⟩) room fits code (same o ok)) more

/-! ## What the claim says about the bytes -/

theorem After.size {data now : ByteArray} {outs : List Reloc.Output} (h : After data outs now) : now.size = data.size := by
  obtain ⟨d,made,size,_⟩ := h.rest
  exact size.trans (puts_size made)

/-- `b` is what became of a piece whose fields were filled in, except in `free` spans. The claim says that of `Link.Holds`. -/
theorem After.wiped {data now b : ByteArray} {outs : List Reloc.Output} {free : List (Nat × Nat)} (h : After data outs now) (size : b.size = now.size)
    (same : ∀ j, (∀ s ∈ free, j < s.1 ∨ s.1+s.2 ≤ j) → b.data[j]? = now.data[j]?) (all : ∀ o ∈ filled outs, (o,8) ∈ free) :
    ∃ d, patched data outs = .ok d ∧ d.size = data.size ∧ (Patch.wipe b free).data = (Patch.wipe d free).data := by
  obtain ⟨d,made,sizes,rest⟩ := h.rest
  refine ⟨d,made,puts_size made,Patch.wipe_same (size.trans sizes) fun j out => ?_⟩
  rw [same j out,rest j fun o mem => out _ (all o mem)]

/-- What the claim wants of the fields of piece `i` at `a`. Addresses in thread-local descriptors become offsets later, so these are not meant here. -/
def wants (l : Link) (x : Seen) (im : Image) (i a : Nat) (file : Nat) : List Want :=
  let p := l.pieces.all[i]!
  p.fixups.toList.zipIdx.map fun (q,m) => want (fun _ a => a) (fun _ _ t h => ⟨t,h⟩) (l.context x im file (im.choice i m) (p.behind l.files[file]! q))
    { address := a+q.offset, source := p.address+q.offset, template := none } q

private theorem mapM_labels {α : Type} {f : α → Result Reloc.Output} {g : α → Want} {d : ByteArray} (names : α → String) (same : ∀ y, (g y).out d = f y) :
    ∀ {l : List α} {outs : List Reloc.Output}, (l.map g).mapM (·.out d) = .ok outs → (l.mapM fun y => label (names y) (f y)) = .ok outs
  | [], outs, h => h
  | y :: l, outs, h => by
    rw [List.map_cons,List.mapM_cons] at h
    obtain ⟨o,one,h⟩ := bind_ok.mp h
    obtain ⟨rest,tail,h⟩ := bind_ok.mp h
    cases h
    rw [List.mapM_cons]
    refine bind_ok.mpr ⟨o,?_,bind_ok.mpr ⟨rest,mapM_labels names same tail,rfl⟩⟩
    rw [same] at one
    rw [one]; rfl

/-- **Fields and bytes of a piece** in the claim's own words, from a section that a linker has relocated in place. `b` is what the file has. -/
theorem piece_filled {l : Link} {x : Seen} {im : Image} {i a file : Nat} (file_ : l.pieces.all[i]!.file = some file) (plain : l.pieces.all[i]!.flags%256 ≠ 0x13)
    {data now b : ByteArray} {k n : Nat} {ws : List Want} (done : Done data ws now) (room : k+n ≤ data.size) (data_ : l.pieces.all[i]!.data = piece data k n)
    (shares : Shares data k n ws (wants l x im i a file)) {free : List (Nat × Nat)} (size : b.size = n)
    (same : ∀ j, (∀ s ∈ free, j < s.1 ∨ s.1+s.2 ≤ j) → b.data[j]? = (piece now k n).data[j]?) :
    ∃ outs, l.outputs x im i a = .ok outs ∧ ((∀ o ∈ filled outs, (o,8) ∈ free) →
      ∃ d, patched l.pieces.all[i]!.data outs = .ok d ∧ d.size = n ∧ (Patch.wipe b free).data = (Patch.wipe d free).data) := by
  obtain ⟨outs,made,after⟩ := done.piece room shares
  have sizes : (piece now k n).size = n := piece_size (done.size ▸ room)
  refine ⟨outs,?_,fun all => ?_⟩
  · unfold Link.outputs
    simp only [file_]
    refine mapM_labels (g := _) _ (fun y => ?_) made
    unfold Link.field
    rw [ite_eq_right (by simpa using plain),← data_]
    rfl
  · obtain ⟨d,patched_,dsize,wiped⟩ := after.wiped (size.trans sizes.symm) same all
    exact ⟨d,data_ ▸ patched_,dsize.trans (piece_size room),wiped⟩

/-! ## Calls through thunks -/

/-- **A call that goes through a thunk** is one of a symbol that has the thunk as its stub. -/
theorem through_stub {c c' : Context} {s : Site} {f : Fixup} {data : ByteArray} {i : Nat} {d : Reloc.Resolved} {r : Rule} {via : Int → Int} {turn : Rule → Aim → Aim}
    (arch : c'.arch = c.arch) (slides : c'.slides = c.slides) (target : f.target = .symbol i) (single : f.kind.minus = none) (found : rule c.arch f.kind = some r)
    (call : r.reach = .call) (known : c.symbol i = some d) (turns : ∀ t direct, turn r (.address t direct) = .address (via t) direct)
    (start : ∀ stored, field data f.offset f.kind.width = .ok stored → implicit c.arch f.kind.code r.form stored+f.addend = 0)
    (goes : ∀ t, c.place f.target 0 = .ok t ∨ d.stub = some t → c'.symbol i = some { d with stub := some (via t) }) {o : Reloc.Output}
    (ok : through turn c s f data = .ok o) : apply c' s f data = .ok o := by
  obtain ⟨_,legal_,ok⟩ := bind_ok.mp ok
  obtain ⟨stored,held,ok⟩ := bind_ok.mp ok
  obtain ⟨⟨r',a⟩,aims,ok⟩ := bind_ok.mp ok
  obtain ⟨_,width,ok⟩ := bind_ok.mp ok
  have zero := start stored held
  have both : r' = r ∧ ∃ t, a = .address t false ∧ (c.place f.target 0 = .ok t ∨ d.stub = some t) ∧
      require (d.descriptor == (r.reach == .thread) || d.home == .outside) "thread-local relocations and variables must go together" = .ok () := by
    unfold aim at aims
    rw [found] at aims
    dsimp only at aims
    rw [single] at aims
    dsimp only at aims
    rw [target] at aims
    dsimp only at aims
    rw [known] at aims
    dsimp only at aims
    obtain ⟨_,fits,aims⟩ := bind_ok.mp aims
    rw [call] at aims
    dsimp only at aims
    cases stub : d.stub with
    | some t =>
      rw [stub,zero] at aims
      simp only [ite_true] at aims
      cases aims
      exact ⟨rfl,t,rfl,.inr rfl,fits⟩
    | none =>
      rw [stub,zero] at aims
      dsimp only at aims
      obtain ⟨t,placed,aims⟩ := bind_ok.mp aims
      cases aims
      exact ⟨rfl,t,rfl,.inl (by rw [target]; exact placed),fits⟩
  obtain ⟨rfl,t,rfl,where_,fits⟩ := both
  have known' := goes t where_
  have aims' : aim c' s f stored = .ok (r',.address (via t) false) := by
    unfold aim
    rw [arch,found]
    dsimp only
    rw [single]
    dsimp only
    rw [target]
    dsimp only
    rw [known']
    dsimp only
    rw [fits]
    show (match r'.reach with | .slot => _ | .thread => _ | .call => _ | .address => _) = _
    rw [call]
    dsimp only
    rw [ite_eq_left zero]; rfl
  unfold apply
  rw [arch,legal_]
  show (field _ _ _ >>= _) = _
  rw [held]
  show (aim _ _ _ _ >>= _) = _
  rw [aims']
  show (require _ _ >>= _) = _
  rw [width]
  rw [turns] at ok
  change emit c' s f data stored r'.form (.address (via t) false) = .ok o
  rw [← ok]
  unfold emit store
  rw [arch,slides]

#print axioms After.wiped
#print axioms through_stub
#print axioms Done.piece
#print axioms piece_filled
#print axioms Shares.field
#print axioms through_piece

end MachoLink.InPlace
