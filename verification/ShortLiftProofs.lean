import ShortFillProofs

/-! A program that can move is the same at each place, apart from the words that the loader changes. The other proofs describe it at the addresses
of its file, where only these words know how far it moved. Here everything is moved as a whole. -/
namespace Short

variable {x : Inputs} {g : Image} {l : Layout} {m : Memory} {β : Nat}

/-! ## Moving -/

def Cell.lift (β : Nat) : Cell → Cell
  | .byte v => .byte v
  | .chosen f i => .chosen (β+f) i

def Word.lift (β : Nat) : Word → Word
  | .number v => .number v
  | .chosen f => .chosen (β+f)

/-- The same memory `β` bytes further. A resolver moves with the program. -/
def Memory.lift (m : Memory) (β : Nat) : Memory := fun a => if β ≤ a then (m (a-β)).map (·.lift β) else none

def Image.lift (g : Image) (β : Nat) : Image := { g with
  memory := g.memory.lift β
  access := fun a => if β ≤ a then g.access (a-β) else 0
  headers := g.headers.map fun h => {h with address := β+h.address}
  entry := β+g.entry }

theorem lift_at (a : Nat) : m.lift β (β+a) = (m a).map (·.lift β) := by
  unfold Memory.lift
  rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem lift_offset (a i : Nat) : m.lift β (β+a+i) = (m (a+i)).map (·.lift β) := by rw [Nat.add_assoc,lift_at]

theorem lift_byte {a v : Nat} (at_ : m a = some (.byte v)) : m.lift β (β+a) = some (.byte v) := by rw [lift_at,at_]; rfl

theorem lift_access (a : Nat) : (g.lift β).access (β+a) = g.access a := by
  show (if β ≤ β+a then _ else 0) = _
  rw [ite_eq_left (Nat.le_add_right ..),Nat.add_sub_cancel_left]

theorem lift_number (a n : Nat) : (m.lift β).number (β+a) n = m.number a n := by
  unfold Memory.number
  generalize List.range n = is
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons,List.foldr_cons,ih,lift_offset]
    cases m (a+i) with
    | none => rfl
    | some c => cases c <;> rfl

theorem lift_word (a : Nat) : (m.lift β).word (β+a) = (m.word a).map (·.lift β) := by
  unfold Memory.word
  rw [lift_at]
  have plain : ((m.lift β).number (β+a) 8).map Word.number = ((m.number a 8).map Word.number).map (·.lift β) := by
    rw [lift_number]
    cases m.number a 8 <;> rfl
  cases here : m a with
  | none => exact plain
  | some c =>
    cases c with
    | byte v => exact plain
    | chosen f i =>
      cases i with
      | succ i => exact plain
      | zero =>
        have same : ((List.range 8).all fun i => m.lift β (β+a+i) == some (.chosen (β+f) i)) = (List.range 8).all fun i => m (a+i) == some (.chosen f i) := by
          congr 1
          funext i
          rw [lift_offset]
          cases m (a+i) with
          | none => rfl
          | some c =>
            cases c with
            | byte v => rfl
            | chosen f' i' =>
              rw [Bool.eq_iff_iff]
              simp only [Option.map_some,Cell.lift,beq_iff_eq,Option.some.injEq,Cell.chosen.injEq,Nat.add_right_inj]
        simp only [Option.map_some,Cell.lift,same]
        split <;> rfl

theorem lift_names (p n : Nat) (addend : Int) : (m.lift β).names (β+p) n addend = (m.names p n addend).map fun q => (β+q) % 2^64 := by
  unfold Memory.names
  rw [lift_number]
  cases m.number p n with
  | none => rfl
  | some d =>
    simp only [Option.map_some,Option.some.injEq]
    generalize (if d < 256^n/2 then (d : Int) else d-256^n) = e
    rw [Int.natCast_add,Int.add_left_comm,Int.add_sub_assoc]
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_emod,Int.natCast_add,
      Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_pow,show ((2 : Nat) : Int) = 2 from rfl,Int.add_emod_emod]

theorem lift_holds {a n : Nat} {r : Range} {v : Int} (h : m.holds a n r v) : (m.lift β).holds (β+a) n r v := ⟨(lift_number ..).trans h.1,h.2⟩

/-! ## The layout -/

theorem lift_data : (l.shift β).data x = (l.data x).map fun d => (β+d.1,d.2) := by
  unfold Layout.data
  rw [List.map_append,List.map_map,List.map_filterMap]
  refine congrArg (fun xs => xs ++ _) ?_
  refine congrArg (fun f => l.kept.filterMap f) ?_
  funext q
  dsimp only
  split <;> rfl

theorem lift_quiet {a : Nat} (q : l.Quiet x a) : (l.shift β).Quiet x (β+a) := by
  intro d mem writes
  rw [lift_data] at mem
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mem
  have := q e me writes
  dsimp only
  rw [Nat.add_assoc,Nat.add_assoc]
  exact this.imp (Nat.add_le_add_left · β) (Nat.add_le_add_left · β)

-- A low address still fits in a word after relocation.
private theorem lift_no_wrap {a : Nat} (small : β ≤ 2^46) (low : a < 2^63) : (β+a) % 2^64 = β+a :=
  Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_of_le_of_lt small low) (by decide : 2^46+2^63 < 2^64))

private theorem lift_mod {a : Nat} (small : β ≤ 2^46) (low : a % 2^64 < 2^63) :
    (β+a) % 2^64 = β+a % 2^64 := by
  rw [← Nat.add_mod_mod, lift_no_wrap small low]

/-- Code that jumps through a word jumps through it at the new place, too. No address wraps around. -/
theorem lift_jumps {a f : Nat} (small : β ≤ 2^46) (low : ∀ a, m a ≠ none → a < 2^47) (j : l.Jumps x m a (.chosen f)) :
    (l.shift β).Jumps x (m.lift β) (β+a) (.chosen (β+f)) := by
  obtain ⟨front,mem,bytes,op,d,dist,to,quiet⟩ := j
  refine ⟨front,mem,fun i lt => by rw [lift_offset,bytes i lt]; rfl,?_,d,?_,?_⟩
  · rw [Nat.add_assoc,lift_number]; exact op
  · rw [Nat.add_assoc β,Nat.add_assoc β,Option.mem_def,lift_number]; exact dist
  · dsimp only at to quiet ⊢
    have there : (a+front.length+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64 < 2^47 := by
      refine low _ fun none_ => ?_
      unfold Memory.word at to
      rw [none_] at to
      cases n : m.number ((a+front.length+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64) 8 <;> rw [n] at to <;> cases to
    have same : (β+a+front.length+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64 = β+(a+front.length+6+d+if d < 2^31 then 0 else 2^64-2^32) % 2^64 := by
      rw [Nat.add_assoc β,Nat.add_assoc β,Nat.add_assoc β,Nat.add_assoc β]
      exact lift_mod small (Nat.lt_trans there (by decide))
    rw [same,lift_word,to]
    exact ⟨rfl,lift_quiet quiet⟩

/-! ## Numbers with an alignment -/

theorem up_lift {n a : Nat} (d : n ∣ β) (pos : 0 < n) : up n (β+a) = β+up n a := by
  obtain ⟨k,rfl⟩ := d
  unfold up
  rw [Nat.add_assoc,Nat.add_sub_assoc (Nat.le_trans pos (Nat.le_add_left n a)),Nat.mul_add_div pos,Nat.add_mul,Nat.mul_comm n k]

theorem mod_lift {n a : Nat} (d : n ∣ β) : (β+a) % n = a % n := by
  obtain ⟨k,rfl⟩ := d
  exact Nat.mul_add_mod ..

theorem floor_lift {n a : Nat} (d : n ∣ β) (pos : 0 < n) : (β+a)/n*n = β+a/n*n := by
  obtain ⟨k,rfl⟩ := d
  rw [Nat.mul_add_div pos,Nat.add_mul,Nat.mul_comm n k]

theorem template_lift : template (g.lift β).headers = (template g.headers).map fun h => {h with address := β+h.address} := by
  unfold template
  have same : (g.lift β).headers.filter (·.kind == 7) = (g.headers.filter (·.kind == 7)).map fun h => {h with address := β+h.address} := by
    show (g.headers.map _).filter _ = _
    rw [List.filter_map]
    rfl
  rw [same]
  generalize g.headers.filter (·.kind == 7) = hs
  match hs with
  | [] | [_] | _::_::_ => rfl

/-- The template of the thread-local variables fits everywhere. -/
def Aligns (g : Image) (β : Nat) : Prop := ∀ h ∈ template g.headers, max 1 h.align ∣ β

theorem pointer_lift (fits : Aligns g β) (some_ : (template g.headers).isSome = true) : threadPointer (g.lift β).headers = β+threadPointer g.headers := by
  unfold threadPointer
  rw [template_lift]
  obtain ⟨h,at_⟩ := Option.isSome_iff_exists.mp some_
  rw [at_]
  show up (max 1 h.align) (β+h.address+h.size) = β+up (max 1 h.align) (h.address+h.size)
  rw [Nat.add_assoc,up_lift (fits h at_) (Nat.le_max_left ..)]

theorem size_lift (fits : Aligns g β) : threadSize (g.lift β).headers = threadSize g.headers := by
  cases at_ : template g.headers with
  | none => unfold threadSize threadPointer; rw [template_lift,at_]; rfl
  | some h =>
    unfold threadSize
    rw [pointer_lift fits (by rw [at_]; rfl),template_lift,at_]
    show β+threadPointer g.headers-(β+h.address) = threadPointer g.headers-h.address
    exact Nat.add_sub_add_left ..

/-! ## Unwind records -/

/-- What `Memory.code` finds for a record, if its shared record lies before it and the code is in the lower half. -/
theorem lift_code {p : Nat} (small : β ≤ 2^46) (back : ∀ n ∈ m.number (p+4) 4, n ≤ p+4) (low : ∀ c ∈ m.code p, c.1 < 2^63) :
    (m.lift β).code (β+p) = (m.code p).map fun c => (β+c.1,c.2) := by
  unfold Memory.code at low ⊢
  rw [Nat.add_assoc,lift_number]
  cases one : m.number (p+4) 4 with
  | none => rfl
  | some n =>
    have := back n one
    rw [one] at low
    simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,Nat.add_sub_assoc this,Nat.add_assoc,lift_number,lift_names] at low ⊢
    generalize (List.range 8).find? _ = letters at low ⊢
    cases letters with
    | none => rfl
    | some k =>
      simp only [Option.bind_some] at low ⊢
      cases size : m.number (p+4-n+(13+k)) 1 with
      | none => rfl
      | some z =>
        simp only [size,Option.bind_some] at low ⊢
        cases form : m.number (p+4-n+(13+(k+z))) 1 with
        | none => rfl
        | some f =>
          simp only [form,Option.bind_some] at low ⊢
          have go : ∀ w, (∀ c ∈ (m.names (p+8) w 0).bind fun a => (m.number (p+(8+w)) w).bind fun s => some (a,s), c.1 < 2^63) →
              (((m.names (p+8) w 0).map fun q => (β+q) % 2^64).bind fun a => (m.number (p+(8+w)) w).bind fun s => some (a,s)) =
                ((m.names (p+8) w 0).bind fun a => (m.number (p+(8+w)) w).bind fun s => some (a,s)).map fun c => (β+c.1,c.2) := by
            intro w low
            cases first : m.names (p+8) w 0 with
            | none => rfl
            | some a =>
              cases second : m.number (p+(8+w)) w with
              | none => rfl
              | some s =>
                have := low (a,s) (by simp [first,second])
                simp only [Option.map_some,Option.bind_some,Option.some.injEq,Prod.mk.injEq,and_true]
                exact lift_no_wrap small this
          by_cases four : f = 0x1b
          · simp only [four,ite_true] at low ⊢
            exact go 4 low
          · by_cases eight : f = 0x1c
            · simp only [eight,ite_true,show ¬(0x1c = 0x1b) by decide,ite_false] at low ⊢
              exact go 8 low
            · simp only [four,eight,ite_false,Option.bind_none]
              rfl

/-- The records follow each other at the new place. -/
theorem lift_stream : ∀ {ps : List Nat} {a : Nat}, Stream m a ps → Stream (m.lift β) (β+a) (ps.map (β+·))
  | [], a, s => (lift_number ..).trans s
  | p :: ps, a, ⟨e,n,at_,some_,rest⟩ => ⟨by rw [e],n,(lift_number ..).trans at_,some_,by
      have := lift_stream rest
      rwa [← Nat.add_assoc β,← Nat.add_assoc β] at this⟩

/-- What the lift of records needs: each lies behind its shared record, and its code is in the lower half. -/
def Within (m : Memory) (r : Nat) : Prop := (∀ n ∈ m.number (r+4) 4, n ≤ r+4) ∧ ∀ c ∈ m.code r, c.1 < 2^63

theorem lift_unwinds {sorted : Bool} {first : Nat} {records : List Nat} (small : β ≤ 2^46) (within : ∀ r ∈ records, m.number (r+4) 4 = some 0 ∨ Within m r)
    (u : Unwinds x {g with memory := m} l sorted first records) : Unwinds x {g with memory := m.lift β} (l.shift β) sorted first (records.map (β+·)) := by
  intro q h1 h2 h3 h4 f mf code size covers some_ p
  obtain ⟨shared,r,mr,at_,to,i,kind,n,refers,kept,form,rfl,rfl⟩ := covers
  obtain ⟨a,b,c,d⟩ := u q h1 h2 h3 h4 f mf _ _ ⟨shared,r,mr,at_,to,i,kind,n,refers,kept,form,rfl,rfl⟩ some_
  refine ⟨a,b,List.mem_map_of_mem c,fun r' mr' => ?_⟩
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mr'
  rcases d r mr with rfl | zero | ⟨e,me,far⟩
  · exact .inl rfl
  · exact .inr (.inl (by rw [Nat.add_assoc]; exact (lift_number ..).trans zero))
  · rcases within r mr with zero | w
    · exact .inr (.inl (by rw [Nat.add_assoc]; exact (lift_number ..).trans zero))
    · refine .inr (.inr ⟨(β+e.1,e.2),?_,?_⟩)
      · show (m.lift β).code (β+r) = _
        rw [lift_code small w.1 w.2,show m.code r = some e from me]
        rfl
      · show β+l.place to.1 to.2 _+_ ≤ β+e.1 ∨ if sorted then β+e.1 < β+l.place to.1 to.2 _ else β+e.1+e.2 ≤ β+l.place to.1 to.2 _ ∨ e.2 = 0
        rcases far with far | far
        · exact .inl (by rw [Nat.add_assoc]; exact Nat.add_le_add_left far β)
        · right
          cases sorted
          · simp only [Bool.false_eq_true,ite_false] at far ⊢
            rw [Nat.add_assoc]
            exact far.imp_left (Nat.add_le_add_left · β)
          · simp only [ite_true] at far ⊢
            exact Nat.add_lt_add_left far β

theorem lift_indexed {a : Nat} {records : List Nat} (small : β ≤ 2^46) (within : ∀ r ∈ records, Within m r) (low : ∀ r ∈ records, r < 2^63)
    (i : Indexed m a records) : Indexed (m.lift β) (β+a) (records.map (β+·)) := by
  obtain ⟨magic,count,sorted,rows⟩ := i
  have code : ∀ r ∈ records, (m.lift β).code (β+r) = (m.code r).map fun c => (β+c.1,c.2) := fun r mr => lift_code small (within r mr).1 (within r mr).2
  refine ⟨(lift_number ..).trans magic,?_,?_,?_⟩
  · rw [Nat.add_assoc,lift_number,count,List.length_map]
  · rw [List.map_map,List.pairwise_map]
    rw [List.pairwise_map] at sorted
    refine sorted.imp_of_mem fun {p q} mp mq ⟨c,mc,d,md,lt⟩ => ?_
    refine ⟨(β+c.1,c.2),?_,(β+d.1,d.2),?_,Nat.add_lt_add_left lt β⟩
    · show (m.lift β).code (β+p) = _
      rw [code p mp,show m.code p = some c from mc]; rfl
    · show (m.lift β).code (β+q) = _
      rw [code q mq,show m.code q = some d from md]; rfl
  · intro r' mr'
    rw [List.zipIdx_map] at mr'
    obtain ⟨⟨r,i⟩,mr,rfl⟩ := List.mem_map.mp mr'
    obtain ⟨d,md,e,me,c,mc,one,two⟩ := rows (r,i) mr
    have mem : r ∈ records := by
      have := List.mem_zipIdx_iff_getElem?.mp mr
      exact List.mem_of_getElem? this
    refine ⟨d,?_,e,?_,(β+c.1,c.2),?_,?_,?_⟩
    · show (m.lift β).number (β+a+12+8*i) 4 = _
      rw [Nat.add_assoc β,Nat.add_assoc β,lift_number]; exact md
    · show (m.lift β).number (β+a+16+8*i) 4 = _
      rw [Nat.add_assoc β,Nat.add_assoc β,lift_number]; exact me
    · show (m.lift β).code (β+r) = _
      rw [code r mem,show m.code r = some c from mc]; rfl
    · dsimp only at one ⊢
      rw [Nat.add_assoc β,Nat.add_assoc β,one]
      exact (lift_mod small (one ▸ (within r mem).2 c mc)).symm
    · dsimp only [Prod.map,id] at two ⊢
      rw [Nat.add_assoc β,Nat.add_assoc β,two]
      exact (lift_mod small (two ▸ low r mem)).symm

/-! ## Rows of sections -/

theorem lift_packed {runs : Bool} : ∀ {qs : List (Nat × Nat)} {a stop : Nat}, (runs = false → ∀ q ∈ qs, max 1 (x.at_ q).align ∣ β) →
    Packed x g l runs a qs stop → Packed x (g.lift β) (l.shift β) runs (β+a) qs (β+stop)
  | [], a, stop, _, p => congrArg (β+·) p
  | q :: qs, a, stop, round, ⟨here,rest⟩ => by
    refine ⟨?_,?_⟩
    · cases runs with
      | true =>
        simp only [ite_true] at here ⊢
        obtain ⟨le,code,idle_,len,bytes⟩ := here
        refine ⟨Nat.add_le_add_left le β,code,idle_,?_,fun i lt => ?_⟩
        · show code.length = β+l.start q-(β+a)
          rw [Nat.add_sub_add_left,len]
        · show g.memory.lift β (β+a+i) = _
          rw [lift_offset,bytes i lt]; rfl
      | false =>
        simp only [Bool.false_eq_true,ite_false] at here ⊢
        show β+l.start q = _
        rw [up_lift (round rfl q (List.mem_cons_self ..)) (Nat.le_max_left ..),here]
    · have := lift_packed (fun e p mp => round e p (List.mem_cons_of_mem _ mp)) rest
      rwa [show β+(l.start q+(x.at_ q).size) = (l.shift β).start q+(x.at_ q).size from (Nat.add_assoc ..).symm] at this

theorem lift_row {name : List Nat} {runs : Bool} {stop : Nat} (round : ∀ q ∈ l.kept, max 1 (x.at_ q).align ∣ β) (r : Row x g l name runs stop) :
    Row x (g.lift β) (l.shift β) name runs (β+stop) :=
  let ⟨a,b,c,d,e⟩ := r
  ⟨a,b,c,d,lift_packed (fun _ q mq => round q (c q mq).2) e⟩

/-! ## Names of the linker -/

/-- What has to hold about the names whose value depends on more than one place. -/
structure Movable (l : Layout) (β : Nat) : Prop where
  small : β ≤ 2^46
  /-- Nothing is left for the startup code. -/
  silent : β = 0 ∨ l.choices = []

theorem lift_choices {b : ByteArray} {p q : Nat} {cs : List Choice} (silent : β = 0 ∨ cs = []) (c : Choices b p q cs) : Choices b (β+p) (β+q) cs := by
  rcases silent with rfl | rfl
  · rwa [Nat.zero_add,Nat.zero_add]
  · exact ⟨by have := c.1; simp only [List.length_nil] at this ⊢; omega,fun x mem => by cases mem⟩

theorem lift_serves {n : List Nat} {p : Purpose} (move : Movable l β) (round : ∀ q ∈ l.kept, max 1 (x.at_ q).align ∣ β)
    (own : p = .dynamic → n = ascii "_DYNAMIC" ∧ (β = 0 ∨ (l.names n).isSome = (g.headers.find? (·.kind == 2)).isSome)) (s : Serves x g l (l.names n) p) : Serves x (g.lift β) (l.shift β) ((l.shift β).names n) p := by
  show Serves x _ _ ((l.names n).map (β+·)) p
  cases p with
  | header =>
    obtain ⟨a,at_,all⟩ := s
    refine ⟨β+a,by rw [show l.names n = some a from at_]; rfl,fun i which => ?_⟩
    show g.memory.lift β (β+a+i) = _
    rw [lift_offset,all i which]; rfl
  | codeEnd =>
    obtain ⟨a,at_,all⟩ := s
    refine ⟨β+a,by rw [show l.names n = some a from at_]; rfl,fun q mq code some_ => ?_⟩
    have := all q mq code some_
    show β+l.start q+_ ≤ _
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left this β
  | dataEnd =>
    obtain ⟨a,at_,all,com⟩ := s
    refine ⟨β+a,by rw [show l.names n = some a from at_]; rfl,fun q mq => ?_,fun m mm some_ => ?_⟩
    · intro s' h1 h2 h3
      have := all q mq h1 h2 h3
      show if s'.zeros then s'.cleared = true → β+a ≤ β+l.start q else s'.large = false → β+l.start q+s'.size ≤ β+a
      split at this <;> rename_i z <;> simp only [s',z,Nat.add_assoc] <;> exact fun h => Nat.add_le_add_left (this h) β
    · exact Nat.add_le_add_left (com m mm some_) β
  | end_ =>
    obtain ⟨a,at_,all⟩ := s
    refine ⟨β+a,by rw [show l.names n = some a from at_]; rfl,fun d md => ?_⟩
    rw [lift_data] at md
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp md
    have := all e me
    dsimp only
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left this β
  | table => trivial
  | threads => simpa [Serves] using s
  | dynamic =>
    obtain ⟨rfl,own⟩ := own rfl
    unfold Serves at s ⊢
    have find : (g.lift β).headers.find? (·.kind == 2) = (g.headers.find? (·.kind == 2)).map fun h => {h with address := β+h.address} := by
      show (g.headers.map _).find? _ = _
      rw [List.find?_map]
      rfl
    rw [find]
    rcases own with rfl | same
    · simpa [Function.comp_def] using s
    · cases a : l.names (ascii "_DYNAMIC") <;> cases b : g.headers.find? (·.kind == 2) <;> rw [a,b] at same s <;> first | rfl | cases same | skip
      simp only [Option.getD_some,Option.map_some] at s ⊢
      rw [s]
  | choices last =>
    unfold Serves at s ⊢
    show match (l.names (ascii "__rela_iplt_start")).map (β+·),(l.names (ascii "__rela_iplt_end")).map (β+·) with
      | some p,some q => Choices g.file p q l.choices ∧ _
      | none,none => l.choices = [] ∧ _
      | _,_ => False
    cases a : l.names (ascii "__rela_iplt_start") <;> cases b : l.names (ascii "__rela_iplt_end") <;> rw [a,b] at s
    · exact ⟨s.1,by rw [s.2]; rfl⟩
    · exact s
    · exact s
    · refine ⟨lift_choices move.silent s.1,?_⟩
      rw [s.2]
      cases last <;> rfl
  | row name last =>
    obtain ⟨stop,row,at_⟩ := s
    refine ⟨β+stop,lift_row round row,?_⟩
    rw [at_]
    cases last <;> rfl

theorem dynamic_name {n : Name} (is : purpose x n = some .dynamic) : n = ascii "_DYNAMIC" := by
  have only : ∀ p ∈ purposes, p.2 = .dynamic → p.1 = "_DYNAMIC" := by decide
  unfold purpose at is
  split at is
  · rename_i p found
    have := only p (List.mem_of_find?_eq_some found) (Option.some.inj is)
    rw [← this]
    exact (beq_iff_eq.mp (List.find?_some (p := fun p : String × Purpose => ascii p.1 == n) found)).symm
  · dsimp only at is
    obtain ⟨r,_,is⟩ := Option.bind_eq_some_iff.mp is
    split at is <;> cases is

theorem lift_has {t : Target} (move : Movable l β) (round : ∀ q ∈ l.kept, max 1 (x.at_ q).align ∣ β) (plain : ∀ n o p, t ≠ .same n o p)
    (dynamic : ∀ weak, t = .open_ (ascii "_DYNAMIC") weak → β = 0 ∨ (l.names (ascii "_DYNAMIC")).isSome = (g.headers.find? (·.kind == 2)).isSome)
    (h : l.Has x g t) : (l.shift β).Has x (g.lift β) t := by
  cases t with
  | inside o s i => exact h
  | number v => trivial
  | common n => exact h
  | same n o p => exact absurd rfl (plain n o p)
  | open_ n weak =>
    unfold Layout.Has at h ⊢
    dsimp only at h ⊢
    cases is : purpose x n with
    | none => rw [is] at h; exact h
    | some p =>
      rw [is] at h
      exact ⟨lift_serves move round (fun e => have same := dynamic_name (e ▸ is); ⟨same,same ▸ dynamic weak (by rw [same])⟩) h.1,fun w => by simpa [Layout.shift] using h.2 w⟩

/-! ## The file of a program that can move -/

section
open SystemLink (View)
variable {b : ByteArray} {v : View} {moves : Bool}

/-- The program at the addresses of its file, but `β` bytes further. -/
def Image.near (b : ByteArray) (β : Nat) : Image :=
  ⟨b,fun a => match (entries b).find? fun e => e.site ≤ a && a < e.site+8 with
      | some e => some (if e.kind = 37 then .chosen e.addend (a-e.site) else .byte ((β+e.addend) / 256^(a-e.site) % 256))
      | none => (mapped b a).map .byte,
    Short.access b,Short.headers b,num b 24 8,0,fun _ _ => none,fun _ => none⟩

theorem near_lift : (Image.near b β).lift β = .moved b β := by
  -- Only memory differs. Avoid reducing both loader functions during congruence.
  refine congrArg (fun memory => { Image.moved b β with memory })
    (show (Image.near b β).memory.lift β = (Image.moved b β).memory from ?_)
  unfold Image.moved
  funext a
  show Memory.lift _ β a = if β ≤ a then _ else none
  unfold Memory.lift Image.near
  split
  · dsimp only
    cases (entries b).find? fun e => decide (e.site ≤ a-β) && decide (a-β < e.site+8) with
    | none => simp only; cases mapped b (a-β) <;> rfl
    | some e =>
      by_cases k : e.kind = 37
      · simp only [k,ite_true]; rfl
      · simp only [k,ite_false]; rfl
  · rfl

/-- A program at its own address. -/
theorem lift_zero : g.lift 0 = g := by
  unfold Image.lift Memory.lift
  have cell : ∀ c : Cell, c.lift 0 = c := fun c => by cases c <;> simp [Cell.lift]
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,Nat.zero_add,List.map_id']
  congr 1
  funext a
  cases g.memory a <;> simp [cell]

theorem shift_zero : l.shift 0 = l := by
  unfold Layout.shift
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,Nat.zero_add,Option.map_id_fun',id]

/-- The entries of a file whose startup code relocates it. -/
structure Own (b : ByteArray) (v : View) : Prop where
  map : Mappable moves b
  read : View.read b .x86 none = .ok v
  only : ∀ e ∈ v.entries, e.code = 37 ∨ e.code = 8
  apart : v.entries.Pairwise fun e f => e.site+8 ≤ f.site ∨ f.site+8 ≤ e.site

theorem Own.found (o : Own (moves := moves) b v) {e : SystemLink.Entry} (mem : e ∈ v.entries) {i : Nat} (lt : i < 8) :
    (entries b).find? (fun f => decide (f.site ≤ e.site+i) && decide (e.site+i < f.site+8)) = some (asFixup e) := by
  have same := linked_entries o.map o.read
  have apart : (entries b).Pairwise fun e f => e.site+8 ≤ f.site ∨ f.site+8 ≤ e.site :=
    (List.Perm.pairwise_iff (fun h => h.symm) same).mp (List.pairwise_map.mpr o.apart)
  have mem := same.mem_iff.mp (List.mem_map_of_mem (f := asFixup) mem)
  generalize entries b = es at apart mem
  induction es with
  | nil => cases mem
  | cons f es ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp apart
    rw [List.find?_cons]
    rcases List.mem_cons.mp mem with eq | mem
    · rw [← eq]
      simp [asFixup,lt]
    · have := first _ mem
      rw [show (decide (f.site ≤ e.site+i) && decide (e.site+i < f.site+8)) = false by simp [asFixup] at this ⊢; omega]
      exact ih rest mem

theorem near_still (o : Own (moves := moves) b v) {a n : Nat} (still : Still v a n) {i : Nat} (lt : i < n) :
    (Image.near b β).memory (a+i) = (mapped b (a+i)).map .byte := by
  have none_ : (entries b).find? (fun e => decide (e.site ≤ a+i) && decide (a+i < e.site+8)) = none := by
    rw [List.find?_eq_none]
    intro f hf
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp ((linked_entries o.map o.read).mem_iff.mpr hf)
    have := still e he
    show ¬(decide (e.site ≤ a+i) && decide (a+i < e.site+8)) = true
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold Image.near
  simp only [none_]

theorem near_chosen (o : Own (moves := moves) b v) {e : SystemLink.Entry} (mem : e ∈ v.entries) (code : e.code = 37) :
    (Image.near b β).memory.word e.site = some (.chosen e.addend) := by
  refine cells_chosen fun i lt => ?_
  unfold Image.near
  simp only [o.found mem lt]
  simp [asFixup,code,Word.cell]

theorem near_moved (o : Own (moves := moves) b v) {e : SystemLink.Entry} (mem : e ∈ v.entries) (code : e.code = 8) :
    (Image.near b β).memory.word e.site = some (.number ((β+e.addend) % 2^64)) := by
  refine cells_number fun i lt => ?_
  unfold Image.near
  simp only [o.found mem lt]
  simp [asFixup,code,Word.cell]

end

end Short
