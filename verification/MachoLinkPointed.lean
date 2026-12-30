import MachoLinkBald

/-! Which rows for dyld make the stage `Pointers` true, in terms of Bald's records. See clanker-docs/macho-link-claim.md. -/
namespace MachoLink.Bald
open CoreLink MachoLink.Meaning

/-- What the output of a field says if it is a pointer. -/
inductive Asks (l : Link) (x : Seen) (im : Image) (file : Nat) (stored : Nat) (q : Fixup) : Reloc.Pointee → Prop
  /-- An address of this image that dyld only moves with it. -/
  | section_ {k v} : q.target = .section_ k → Asks l x im file stored q (.here v)
  | symbol {i a} : q.target = .symbol i → l.address im x.view.base (l.job.resolved.referent file i) = some a → Asks l x im file stored q (.here v)
  /-- A name. -/
  | name {i} : q.target = .symbol i → (∃ p, l.job.resolved.home (l.job.resolved.referent file i) = .outside p) ∨
        (∃ a, l.address im x.view.base (l.job.resolved.referent file i) = some a) →
      Asks l x im file stored q (.bound i (Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend))

theorem home_is {l : Link} {im : Image} {base : Nat} {c : Choice} {r : Referent} {via} {d : Reloc.Resolved} (h : l.resolve im base c r via = some d) :
    (d.home = .outside ↔ ∃ p, l.job.resolved.home r = .outside p) ∧
      ∀ a, d.home = .image a → l.address im base r = some a.toNat := by
  unfold Link.address
  unfold Link.resolve at h ⊢
  split at h
  · cases h
  · rename_i p e; cases h; simp [e]
  · rename_i v e; cases h; simp [e]
  · rename_i e; cases h; simp [e]
  · rename_i hm _ _ _ _
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at h
    obtain ⟨z,hz,a,ha,h⟩ := h
    cases h
    cases e : l.job.resolved.home r <;> simp_all

private theorem not_stored {c s f data form stored v direct} {y : Reloc.Pointer} : Reloc.store c s f data form stored v direct ≠ .ok (.pointer y) := by
  intro h
  unfold Reloc.store at h
  obtain ⟨_,_,h⟩ := bind_ok.mp h
  split at h
  · obtain ⟨_,_,h⟩ := bind_ok.mp h; cases h
  · cases h

/-- **A pointer comes from a plain relocation of eight bytes**, and is for an address of this image unless dyld has to look for the name. -/
theorem pointer_is {l : Link} {x : Seen} {im : Image} {p : Piece} {file a : Nat} {q : Fixup} {c : Choice} {y : Reloc.Pointer} (plain : l.job.arch ≠ .arm64e)
    (run : l.field x im p file a q c = .ok (.pointer y)) : y.offset = q.offset ∧ q.kind.code = 0 ∧ q.kind.width = 8 ∧ q.kind.minus = none ∧
      ∃ stored, field p.data q.offset 8 = .ok stored ∧ Asks l x im file stored q y.to := by
  unfold Link.field Reloc.apply at run
  obtain ⟨_,_,run⟩ := bind_ok.mp run
  obtain ⟨stored,get,run⟩ := bind_ok.mp run
  obtain ⟨⟨r,aim⟩,aimed,run⟩ := bind_ok.mp run
  obtain ⟨_,wide,run⟩ := bind_ok.mp run
  have wide := require_ok.mp wide
  simp only [beq_iff_eq] at wide
  -- Only numbers of eight bytes become pointers.
  have form : r.form = .number 8 ∧ y.offset = q.offset ∧ ((∃ i n, aim = .bound i n ∧ y.to = .bound i n) ∨ ∃ v b w, aim = .address v b ∧ y.to = .here w) := by
    unfold Reloc.emit at run
    cases aim with
    | bound i n =>
      obtain ⟨_,test,run⟩ := bind_ok.mp run
      have test := require_ok.mp test
      cases run
      exact ⟨by simpa using test,rfl,.inl ⟨i,n,rfl,rfl⟩⟩
    | constant v =>
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      obtain ⟨_,_,run⟩ := bind_ok.mp run
      exact absurd run not_stored
    | address v b =>
      dsimp only at run
      split at run
      · rename_i w e
        split at run
        · obtain ⟨_,_,run⟩ := bind_ok.mp run
          exact absurd run not_stored
        · split at run
          · obtain ⟨_,test,run⟩ := bind_ok.mp run
            have test := require_ok.mp test
            cases run
            simp only [beq_iff_eq] at test
            exact ⟨by rw [e,test],rfl,.inr ⟨v,b,_,rfl,rfl⟩⟩
          · exact absurd run not_stored
      · exact absurd run not_stored
  obtain ⟨form,offset,to⟩ := form
  have width : q.kind.width = 8 := by rw [← wide,form]; rfl
  rw [width] at get
  have arch (b : Nat) : (l.context x im file c b).arch = l.job.arch := rfl
  unfold Reloc.aim at aimed
  split at aimed
  · rename_i r' known
    have code (same : r' = r) : q.kind.code = 0 ∧ r.reach = .address := by
      subst same
      rw [arch] at known
      unfold Reloc.rule at known
      split at known <;> cases known <;> simp_all
    dsimp only at aimed
    split at aimed
    · obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
      obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
      cases aimed
      rcases to with ⟨_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> cases e
    · rename_i minus
      split at aimed
      · rename_i k target
        have same : r' = r ∧ ∃ v, aim = .address v false := by
          split at aimed
          all_goals
            obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
            obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
            obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
            cases aimed
            exact ⟨rfl,_,rfl⟩
        obtain ⟨rfl,v,rfl⟩ := same
        rcases to with ⟨_,_,e,_⟩ | ⟨_,_,w,_,to⟩
        · cases e
        · rw [to]
          exact ⟨offset,(code rfl).1,width,minus,stored,get,.section_ target⟩
      · rename_i i target
        split at aimed
        · rename_i d found
          obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed
          obtain ⟨outside,here_⟩ := home_is found
          have done (n : Int) (e : (pure (r',Reloc.Aim.bound i n) : Result (Reloc.Rule × Reloc.Aim)) = .ok (r,aim))
              (n_is : r' = r → n = Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend)
              (why : (∃ p, l.job.resolved.home (l.job.resolved.referent file i) = .outside p) ∨
                ∃ a, l.address im x.view.base (l.job.resolved.referent file i) = some a) :
              q.kind.code = 0 ∧ Asks l x im file stored q y.to := by
            cases e
            rcases to with ⟨_,_,e,to⟩ | ⟨_,_,_,e,_⟩ <;> cases e
            rw [to,n_is rfl]
            exact ⟨(code rfl).1,.name target why⟩
          suffices q.kind.code = 0 ∧ Asks l x im file stored q y.to from ⟨offset,this.1,width,minus,stored,get,this.2⟩
          have sum (same : r' = r) : Reloc.implicit (l.context x im file c (p.behind l.files[file]! q)).arch q.kind.code r'.form stored + q.addend =
              Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend := by rw [arch,(code same).1,same,form]
          -- Cells and calls are for instructions.
          have same : r' = r := by
            repeat' split at aimed
            all_goals first
              | (cases aimed; rfl)
              | (obtain ⟨_,_,aimed⟩ := bind_ok.mp aimed; cases aimed; rfl)
          subst same
          simp only [(code rfl).2] at aimed
          split at aimed
          · rename_i home
            exact done _ aimed sum (.inl (outside.mp home))
          · cases aimed
            rcases to with ⟨_,_,e,_⟩ | ⟨_,_,_,e,_⟩ <;> cases e
          · rename_i home
            have at_ := here_ _ home
            split at aimed
            · exact done _ aimed sum (.inr ⟨_,at_⟩)
            · cases aimed
              rcases to with ⟨_,_,e,_⟩ | ⟨_,_,w,_,to⟩
              · cases e
              · rw [to]
                exact ⟨(code rfl).1,.symbol target at_⟩
          · rename_i other₁ other₂ other₃
            cases home : d.home with
            | image a => exact absurd home (other₃ 8 a form)
            | constant v => exact absurd home (other₂ 8 v form)
            | outside => exact absurd home (other₁ 8 form)
        · cases aimed
  · cases aimed

/-! ## What Bald asks for -/

/-- What dyld is to do with one pointer. -/
inductive Order where
  /-- Move the address that is stored there with the image. -/
  | slide
  /-- Store the address of a name of another image. -/
  | bind (name : String) (addend : Int)
  /-- The same for a definition of this image that another image's may replace. -/
  | share (name : String) (addend : Int)
  deriving DecidableEq, Repr, Inhabited

/-- What such a request comes to. `stored` is what the image holds there. Chained fixups name one place to look, and older systems
get a second request for a name that images share. -/
def Order.words (l : Link) (chained : Bool) (stored : Int) : Order → Words
  | .slide => [(0,Link.here stored)]
  | .bind name addend => match l.job.resolved.home (.global name) with
    | .outside p =>
      let weak := fun optional => Word.name .weak name addend optional
      let plain := Word.name (l.supplier p) name addend (l.optional name)
      if p.weak then if chained then [(0,weak (l.optional name))] else [(0,plain),(1,weak false)] else [(0,plain)]
    | _ => []
  | .share name addend =>
    let weak := Word.name .weak name addend false
    if chained then [(0,weak)] else [(0,Link.here stored),(1,weak)]

/-- What Bald asks for a pointer to a symbol, which is called `via` there if that is an alias. The exported weak definitions are the ones
that other images may replace. -/
def orderOf (l : Link) (r : Referent) (addend : Int) (via : Option String := none) : Order :=
  match r with
  | .own .. => .slide
  | .global name => match l.job.resolved.home (.global name) with
    | .outside _ => .bind name addend
    | _ => if l.shared r via then .share (via.getD name) addend else .slide

/-- The same for the field `q` of a file, which holds `stored` in that file. -/
def order (l : Link) (file : Nat) (stored : Nat) (q : Fixup) : Order :=
  match q.target with
  | .section_ _ => .slide
  | .symbol i => orderOf l (l.job.resolved.referent file i) (Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend) (l.via file i)

/-- **That stores the address of the symbol**, as the claim asks for it. -/
theorem orderOf_asks {l : Link} {im : Image} {base : Nat} {r : Referent} {via} {addend : Int} {chained : Bool} {now : Int}
    (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p)
    (known : (∃ p, l.job.resolved.home r = .outside p) ∨ ∃ a : Nat, l.address im base r = some a ∧ now = a+addend) :
    (orderOf l r addend via).words l chained now ∈ l.asks im base r addend via := by
  rcases known with ⟨p,home⟩ | ⟨a,at_,here_⟩
  · cases r with
    | own f k => exact absurd home (outside _ _ _)
    | global name =>
      simp only [orderOf,home,Order.words,Link.asks]
      cases p.weak <;> cases chained <;> simp
  · have inner : ∀ p, l.job.resolved.home r ≠ .outside p := fun p home => by
      simp [Link.address,Link.resolve,home] at at_
    cases r with
    | own f k => simp [orderOf,Order.words,Link.asks,at_,here_]
    | global name =>
      unfold orderOf
      dsimp only
      split
      · exact absurd ‹_› (inner _)
      simp only [Link.asks]
      split
      · rename_i e _ home; cases e; exact absurd home (inner _)
      · rw [at_]
        cases share : l.shared (.global name) via <;> cases chained <;> simp [Order.words,here_]

/-- A pointer that dyld only moves with the image is for a definition that no other replaces. `via` decides that if the symbol is an alias. -/
def Settled (l : Link) (file : Nat) (q : Fixup) (y : Reloc.Pointer) : Prop :=
  ∀ k v, q.target = .symbol k → y.to = .here v → l.shared (l.job.resolved.referent file k) (l.via file k) = false

/-- **That is what the claim wants for the field.** `now` is what the image holds, with the formula of the field carried out. -/
theorem order_right {l : Link} {x : Seen} {im : Image} {file stored : Nat} {q : Fixup} {y : Reloc.Pointer} {chained : Bool} {now : Int}
    (asks : Asks l x im file stored q y.to) (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p)
    (holds : ∀ v, y.to = .here v → now = v)
    (own : ∀ i n a, q.target = .symbol i → y.to = .bound i n → l.address im x.view.base (l.job.resolved.referent file i) = some a →
      now = a+(Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend)) (settled : Settled l file q y) :
    ∃ ws, l.wanted im x.view.base file (.pointer y) = some ws ∧ (order l file stored q).words l chained now ∈ ws := by
  cases to : y.to with
  | here v =>
    refine ⟨[[(0,Link.here v)]],by simp only [Link.wanted,to],?_⟩
    have := holds v to
    subst this
    rw [to] at asks
    suffices order l file stored q = .slide by simp [this,Order.words]
    cases asks with
    | section_ target => simp [order,target]
    | @symbol _ i a target at_ =>
      have no := settled i _ target to
      simp only [order,target]
      cases r : l.job.resolved.referent file i with
      | own => rfl
      | global name =>
        rw [r] at at_ no
        unfold orderOf
        dsimp only
        split
        · rename_i home
          simp [Link.address,Link.resolve,home] at at_
        · rw [ite_eq_right (by simp [no])]
  | bound i addend =>
    rw [to] at asks
    refine ⟨_,by simp only [Link.wanted,to]; rfl,?_⟩
    cases asks with
    | name target why =>
      simp only [order,target]
      have := orderOf_asks (via := l.via file i) (chained := chained) outside (why.imp_right fun ⟨a,at_⟩ => ⟨a,at_,own i _ a target to at_⟩)
      cases via : l.via file i with
      | none => rw [via] at this; exact List.mem_append_left _ this
      | some n => rw [via] at this; exact List.mem_append_right _ this

/-- What a cell for a symbol needs: a request to dyld, or the number of an absolute symbol. -/
structure Celled (l : Link) (x : Seen) (im : Image) (now : Nat → Int) (rows : List (Nat × Order)) (r : Referent) (via : Option String) (z : Nat) : Prop where
  cell : x.cells z = true
  known : (∃ v, l.job.resolved.home r = .absolute v ∧ x.words z = [] ∧ x.number z 8 = some (v%2^64)) ∨
    (∀ v, l.job.resolved.home r ≠ .absolute v) ∧ (z,orderOf l r 0 via) ∈ rows ∧
      ((∃ p, l.job.resolved.home r = .outside p) ∨ ∃ a : Nat, l.address im x.view.base r = some a ∧ now z = a)

/-- A field of a piece that dyld fills in, at `z`. -/
structure Field (l : Link) (x : Seen) (im : Image) (i : Nat) (z : Nat) (file : Nat) (q : Fixup) (y : Reloc.Pointer) (stored : Nat) : Prop where
  kept : ∃ a, im.at i = some a ∧ z = a+q.offset ∧ ∃ k c, (q,k) ∈ l.pieces.all[i]!.fixups.toList.zipIdx ∧ c = im.choice i k ∧
    l.field x im l.pieces.all[i]! file a q c = .ok (.pointer y)
  file : l.pieces.all[i]!.file = some file
  stored : field l.pieces.all[i]!.data q.offset 8 = .ok stored

/-- A pointer that the inputs ask for: a field of a piece, or an entry of a table of functions that dyld calls. Those tables aren't pieces of
the image. `places` says where the layout put their entries. -/
inductive Site (l : Link) (x : Seen) (im : Image) (places : Nat → Piece × Nat × Fixup → Prop) (z file : Nat) (q : Fixup) (y : Reloc.Pointer) (stored : Nat) : Prop where
  | field {i} (is : Field l x im i z file q y stored)
  | entry {p} (at_ : places z (p,file,q)) (runs : (p,file,q) ∈ l.runs 9 ++ l.runs 0xa) {renamed} (run : l.field x im p file 0 q { renamed } = .ok (.pointer y))
      (settled : Settled l file q y)
      (stored : CoreLink.field p.data q.offset 8 = .ok stored)

theorem Site.run {l : Link} {x : Seen} {im : Image} {places z file q y stored} (h : Site l x im places z file q y stored) :
    ∃ p a c, l.field x im p file a q c = .ok (.pointer y) ∧ CoreLink.field p.data q.offset 8 = .ok stored := by
  cases h with
  | field is =>
    obtain ⟨a,_,_,_,c,_,_,run⟩ := is.kept
    exact ⟨_,a,c,run,is.stored⟩
  | entry _ _ run _ stored => exact ⟨_,0,_,run,stored⟩

/-- **The rows that Bald plans**, each with its address. `now` is what the image holds. -/
structure Planned (l : Link) (x : Seen) (im : Image) (chained : Bool) (now : Nat → Int) (rows : List (Nat × Order)) : Prop where
  /-- Each field that is a pointer has its row, and the image holds what the field's formula says. -/
  fields : ∀ i z file q y stored, Field l x im i z file q y stored → (z,order l file stored q) ∈ rows ∧ (∀ v, y.to = .here v → now z = v) ∧
    ∀ s n a, q.target = .symbol s → y.to = .bound s n → l.address im x.view.base (l.job.resolved.referent file s) = some a →
      now z = a+(Reloc.implicit l.job.arch 0 (.number 8) stored+q.addend)
  settled : ∀ i z file q y stored, Field l x im i z file q y stored → Settled l file q y
  /-- A row that touches a piece is for a field of that piece. -/
  only : ∀ z o, (z,o) ∈ rows → ∀ i a, im.at i = some a → a < z+8 → z < a+l.pieces.all[i]!.size → ∃ file q y stored, Field l x im i z file q y stored
  /-- dyld reads these rows, and no others. -/
  words : ∀ z o, (z,o) ∈ rows → x.words z = o.words l chained (now z)
  listed : ∀ q ∈ x.view.pointers.toList, ∃ o, (q.address,o) ∈ rows

private theorem mapM_at {α β : Type} {f : α → Result β} : ∀ {l : List α} {m : List β}, l.mapM f = .ok m → m.length = l.length ∧
    ∀ (n : Nat) (a : α), l[n]? = some a → ∃ b, m[n]? = some b ∧ f a = .ok b
  | [], m, h => by cases h; simp
  | a :: l, m, h => by
    rw [List.mapM_cons] at h
    obtain ⟨b,one,h⟩ := bind_ok.mp h
    obtain ⟨m',rest,h⟩ := bind_ok.mp h
    cases h
    obtain ⟨len,each⟩ := mapM_at rest
    refine ⟨by simp [len],fun n x at_ => ?_⟩
    cases n with
    | zero => cases at_; exact ⟨b,rfl,one⟩
    | succ n => exact each n x at_

private theorem labelled {α : Type} {s : String} {r : Result α} {y : α} (h : label s r = .ok y) : r = .ok y := by
  cases r with
  | ok _ => exact h
  | error _ => cases h

/-- The output of each fixup of a piece. -/
theorem outputs_at {l : Link} {x : Seen} {im : Image} {i a k file : Nat} {q : Fixup} {outs : List Reloc.Output} (is : l.pieces.all[i]!.file = some file)
    (out : l.outputs x im i a = .ok outs) (there : l.pieces.all[i]!.fixups.toList[k]? = some q) :
    ∃ o, (q,o) ∈ l.pieces.all[i]!.fixups.toList.zip outs ∧ l.field x im l.pieces.all[i]! file a q (im.choice i k) = .ok o := by
  unfold Link.outputs at out
  simp only [is] at out
  obtain ⟨o,here_,run⟩ := (mapM_at out).2 k (q,k) (by simp [there])
  exact ⟨o,List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨there,here_⟩),labelled run⟩

/-- **dyld fills in the pointers of each piece**, and nothing else there. -/
theorem filled_right {l : Link} {x : Seen} {im : Image} {chained : Bool} {now : Nat → Int} {rows : List (Nat × Order)} (h : Planned l x im chained now rows)
    (plain : l.job.arch ≠ .arm64e) (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p) {i a : Nat} {outs : List Reloc.Output}
    (at_ : im.at i = some a) (out : l.outputs x im i a = .ok outs) : l.Filled x im l.pieces.all[i]! a outs := by
  unfold Link.outputs at out
  cases f : l.pieces.all[i]!.file with
  | none =>
    simp only [f] at out
    split at out
    · rename_i none_
      cases out
      refine ⟨by simp,fun r mem lo hi => ?_⟩
      obtain ⟨o,row⟩ := h.listed r mem
      obtain ⟨_,_,_,_,field⟩ := h.only _ _ row _ _ at_ lo hi
      exact absurd field.file (by rw [f]; simp)
    · cases out
  | some file =>
    simp only [f] at out
    obtain ⟨len,each⟩ := mapM_at out
    simp only [List.length_zipIdx] at len
    -- The output of each fixup.
    have output (k : Nat) (q : Fixup) (there : l.pieces.all[i]!.fixups.toList[k]? = some q) :
        ∃ o, outs[k]? = some o ∧ l.field x im l.pieces.all[i]! file a q (im.choice i k) = .ok o := by
      obtain ⟨o,here_,run⟩ := each k (q,k) (by simp [there])
      exact ⟨o,here_,labelled run⟩
    constructor
    · intro y mem file' is ws wants
      obtain ⟨n,at_n⟩ := List.mem_iff_getElem?.mp mem
      obtain ⟨hq,ho⟩ := List.getElem?_zip_eq_some.mp at_n
      obtain rfl : file = file' := by rw [f] at is; simpa using is
      obtain ⟨o,ho',run⟩ := output n y.1 hq
      obtain rfl := Option.some.inj (ho'.symm.trans ho)
      cases e : y.2 with
      | store ps => simp [e,Link.wanted] at wants
      | pointer p =>
        rw [e] at run wants
        obtain ⟨_,_,_,_,stored,get,asks⟩ := pointer_is plain run
        have field : Field l x im i (a+y.1.offset) file y.1 p stored :=
          ⟨⟨a,at_,rfl,n,_,List.mem_iff_getElem?.mpr ⟨n,by simp [hq]⟩,rfl,run⟩,f,get⟩
        obtain ⟨row,holds,own⟩ := h.fields _ _ _ _ _ _ field
        obtain ⟨ws',wants',right⟩ := order_right (chained := chained) asks outside holds own (h.settled _ _ _ _ _ _ field)
        rw [wants] at wants'
        cases wants'
        rw [h.words _ _ row]; exact right
    · intro r mem lo hi
      obtain ⟨o,row⟩ := h.listed r mem
      obtain ⟨file',q,y,stored,field⟩ := h.only _ _ row _ _ at_ lo hi
      obtain ⟨a',here_,z,k,c,there,rfl,run⟩ := field.kept
      obtain rfl : a = a' := by rw [at_] at here_; simpa using here_
      obtain rfl : file = file' := by have := field.file; rw [f] at this; simpa using this
      have there : l.pieces.all[i]!.fixups.toList[k]? = some q := by
        obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp there
        simp only [List.getElem?_zipIdx,Nat.zero_add,Option.map_eq_some_iff,Prod.mk.injEq] at hn
        obtain ⟨_,hn,rfl,rfl⟩ := hn
        exact hn
      obtain ⟨o,ho,run'⟩ := output k q there
      obtain rfl := Except.ok.inj (run.symm.trans run')
      refine ⟨q.offset,?_,z⟩
      have := (pointer_is plain run).1
      exact List.mem_filterMap.mpr ⟨_,List.mem_of_getElem? ho,by simp [this]⟩

/-- **A cell holds what its symbol means.** -/
theorem cell_right {l : Link} {x : Seen} {im : Image} {chained : Bool} {now : Nat → Int} {rows : List (Nat × Order)} (h : Planned l x im chained now rows)
    (outside : ∀ f i p, l.job.resolved.home (.own f i) ≠ .outside p) {r : Referent} {via} {z : Nat} (c : Celled l x im now rows r via z) : l.Cell x im r z via := by
  refine ⟨c.cell,?_⟩
  rcases c.known with ⟨v,home,words,number⟩ | ⟨other,row,known⟩
  · rw [home]; exact ⟨words,number⟩
  · split
    · exact absurd ‹_› (other _)
    · rw [h.words _ _ row]
      exact orderOf_asks outside (known.imp_right fun ⟨a,at_,is⟩ => ⟨a,at_,by rw [is]; simp⟩)

end MachoLink.Bald
