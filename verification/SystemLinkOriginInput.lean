import Init.Internal.Order.While
import SystemLinkFrames

/-! Each relocation of a section is a row of a relocation table in the bytes of its object. -/
namespace SystemLink
open Std
open Relr.Elf.Objects (Section FileInfo)

theorem need_ok {α : Type} {b : Bool} {m : String} {f : Unit → Result α} {x : α} (ok : (require b m >>= f) = .ok x) :
    b = true ∧ f () = .ok x := by
  obtain ⟨u,h,rest⟩ := CoreLink.bind_ok.mp ok
  exact ⟨CoreLink.require_ok.mp h,rest⟩

/-- An invariant of a loop that never leaves early. -/
theorem loop_keeps {α β : Type} {xs : List α} {f : α → β → Result (ForInStep β)} {b c : β} {I : β → Prop}
    (step : ∀ x ∈ xs, ∀ b r, I b → f x b = .ok r → ∃ c, r = .yield c ∧ I c) (ok : forIn xs b f = .ok c) (start : I b) : I c := by
  induction xs generalizing b with
  | nil => cases ok; exact start
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨d,rfl,inv⟩ := step x List.mem_cons_self b r start first
    exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) ok inv

/-- The same for loops that cannot fail. -/
theorem pure_loop {α β : Type} {xs : List α} {f : α → β → Id (ForInStep β)} {b : β} {I : β → Prop}
    (step : ∀ x ∈ xs, ∀ b, I b → I ((f x b).run.value)) (start : I b) : I (forIn xs b f).run := by
  induction xs generalizing b with
  | nil => exact start
  | cons x xs ih =>
    rw [List.forIn_cons]
    have one := step x List.mem_cons_self b start
    change I (match f x b with | .done b => b | .yield b => forIn xs b f)
    change I (ForInStep.value (f x b)) at one
    cases h : f x b with
    | done c => rw [h] at one; exact one
    | yield c => rw [h] at one; exact ih (fun y hy => step y (List.mem_cons_of_mem _ hy)) one

theorem range_loop {β : Type} {xs : Std.Legacy.Range} {f : Nat → β → Id (ForInStep β)} {b : β} {I : β → Prop}
    (step : ∀ x b, I b → I ((f x b).run.value)) (start : I b) : I (forIn xs b f).run := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact pure_loop (fun x _ => step x) start

/-- An invariant that counts the steps. -/
theorem counted_loop {β : Type} {n : Nat} {f : Nat → β → Result (ForInStep β)} {b c : β} {I : Nat → β → Prop}
    (step : ∀ i < n, ∀ b r, I i b → f i b = .ok r → ∃ c, r = .yield c ∧ I (i+1) c)
    (ok : forIn [:n] b f = .ok c) (start : I 0 b) : I n c := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ok
  simp only [Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one] at ok
  suffices h : ∀ (k s : Nat) (b : β), s+k = n → I s b → forIn (List.range' s k 1) b f = .ok c → I n c from h n 0 b (by omega) start ok
  intro k
  induction k with
  | zero => intro s b eq inv ok; cases ok; exact (show s = n by omega) ▸ inv
  | succ k ih =>
    intro s b eq inv ok
    rw [List.range'_succ,List.forIn_cons] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨d,rfl,next⟩ := step s (by omega) b r inv first
    exact ih (s+1) d (by omega) next ok

/-- An invariant of a `while` loop that gets nearer to its end with each step. -/
theorem while_keeps {β : Type} {l : Lean.Loop} {f : Unit → β → Result (ForInStep β)} {b c : β} {I : β → Prop} (left : β → Nat)
    (step : ∀ b r, I b → f () b = .ok r → (∃ c, r = .done c ∧ I c) ∨ ∃ c, r = .yield c ∧ I c ∧ left c < left b)
    (ok : forIn l b f = .ok c) (start : I b) : I c := by
  induction h : left b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    change Lean.Loop.forIn l b f = _ at ok
    rw [Lean.Loop.forIn_eq_of_monadTail] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    rcases step b r start first with ⟨d,rfl,inv⟩ | ⟨d,rfl,inv,less⟩
    · cases ok; exact inv
    · exact ih (left d) (h ▸ less) ok inv rfl

/-- Row `i` of table `t` holds the relocation. SPARC numbers some types anew, and other machines keep the
addend in the field. -/
structure InputRow (m : Machine) (b : ByteArray) (t : Section) (i : Nat) (r : Reloc) : Prop where
  lt : i < t.size/m.relocation
  offset : r.offset = m.format.address b (t.start+m.relocation*i)
  symbol : r.symbol = (m.format.info (m.format.address b (t.start+m.relocation*i+m.format.word))).1
  code : m ≠ .sparc → r.code = (m.format.info (m.format.address b (t.start+m.relocation*i+m.format.word))).2
  addend : m.inPlace = false → m ≠ .sh → r.addend = m.format.signed (m.format.address b (t.start+m.relocation*i+2*m.format.word))
  plain : r.less = none ∧ r.base = none

/-- What the row of an object for x86-64 says, by its bytes. -/
theorem InputRow.x86 {b : ByteArray} {t : Section} {i : Nat} {r : Reloc} (h : InputRow .x86 b t i r) :
    let p := t.start+24*i
    i < t.size/24 ∧ r.offset = Relr.Elf.number b p 8 ∧ r.symbol = Relr.Elf.number b (p+8) 8 / 2^32 ∧
      r.code = Relr.Elf.number b (p+8) 8 % 2^32 ∧ r.addend = CoreLink.signed 8 (Relr.Elf.number b (p+16) 8) :=
  ⟨h.lt,h.offset,h.symbol,h.code (by decide),h.addend rfl (by decide)⟩

/-- A record of a compact table. `LinkCrel.decode_checked` says what those are. -/
def InCrel (m : Machine) (b : ByteArray) (t : Section) (r : Reloc) : Prop :=
  m = .x86 ∧ ∃ table, LinkCrel.decode (b.extract t.start (t.start+t.size)) = .ok table ∧ table.hasAddends = true ∧
    ∃ x ∈ table.rows, r = .ofCrel x

/-- A row of one of these tables, which all name symbols of the object. -/
def InTables (m : Machine) (b : ByteArray) (f : FileInfo) (ts : Array Section) (r : Reloc) : Prop :=
  ∃ t ∈ ts, t.link = f.table ∧ ((t.kind = (if m.inPlace then 9 else 4) ∧ t.stride = m.relocation ∧ t.size % m.relocation = 0 ∧
    ∃ i, InputRow m b t i r) ∨ t.kind = Relr.Elf.Objects.crelKind ∧ InCrel m b t r)

private theorem tables_exact (ts : List Section) (h : HashMap Nat (Array Section)) (P : Nat → Section → Prop)
    (base : ∀ n t, t ∈ h.getD n #[] → P n t) (each : ∀ t ∈ ts, P t.info t) (n : Nat) (t : Section)
    (mem : t ∈ (ts.foldl (fun m t => if t.relocations then m.alter t.info fun ts => some ((ts.getD #[]).push t) else m) h).getD n #[]) : P n t := by
  induction ts generalizing h with
  | nil => exact base n t mem
  | cons s ts ih =>
    refine ih _ (fun k u hu => ?_) (fun u hu => each u (List.mem_cons_of_mem _ hu)) mem
    dsimp only at hu
    split at hu
    · rw [HashMap.getD_alter] at hu
      split at hu
      · rename_i same
        rw [Option.getD_some] at hu
        have same := eq_of_beq same
        rcases Array.mem_push.mp hu with hu | rfl
        · exact same ▸ base s.info u (by rwa [HashMap.getD_eq_getD_getElem?])
        · exact same ▸ each _ List.mem_cons_self
      · exact base k u hu
    · exact base k u hu

theorem tables_listed {f : FileInfo} {n : Nat} {t : Section} (mem : t ∈ (relocTables f).getD n #[]) : t ∈ f.sections ∧ t.info = n := by
  unfold relocTables at mem
  rw [← Array.foldl_toList] at mem
  exact tables_exact _ _ (fun n t => t ∈ f.sections ∧ t.info = n) (by simp) (fun t ht => ⟨Array.mem_toList_iff.mp ht,rfl⟩) n t mem

private theorem list_each {α β : Type} {f : α → Result β} {xs : List α} {ys : List β} (ok : xs.mapM f = .ok ys) :
    ys.length = xs.length ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  induction xs generalizing ys with
  | nil => cases ok; simp
  | cons x xs ih =>
    rw [List.mapM_cons] at ok
    obtain ⟨y,first,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨zs,rest,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    obtain ⟨len,each⟩ := ih rest
    refine ⟨by simp [len],fun i z hz => ?_⟩
    cases i with
    | zero => simp only [List.getElem?_cons_zero,Option.some.injEq] at hz; exact ⟨x,rfl,hz ▸ first⟩
    | succ i => simpa using each i z (by simpa using hz)

theorem readCrel_rows {m : Machine} {b : ByteArray} {f : FileInfo} {t : Section} {rs : List Reloc}
    (ok : readCrel m b f t = .ok rs) : ∀ r ∈ rs, t.link = f.table ∧ InCrel m b t r := by
  unfold readCrel at ok
  obtain ⟨good,ok⟩ := need_ok ok
  obtain ⟨table,read,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨addends,ok⟩ := need_ok ok
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  intro r hr
  obtain ⟨i,at_⟩ := List.getElem?_of_mem hr
  obtain ⟨x,hx,ok⟩ := (list_each ok).2 i r at_
  obtain ⟨_,ok⟩ := need_ok ok
  cases ok
  exact ⟨good.2,good.1,table,read,addends,x,List.mem_of_getElem? hx,rfl⟩

theorem readRelocs_rows {m : Machine} {b : ByteArray} {f : FileInfo} {ts : Array Section} {s : Section} {rs : Array Reloc}
    (ok : readRelocs m b f ts s = .ok rs) : ∀ r ∈ rs, InTables m b f ts r := by
  unfold readRelocs at ok
  dsimp only at ok
  obtain ⟨out,ran,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  rw [← Array.forIn_toList] at ran
  refine loop_keeps (I := fun out => ∀ r ∈ out, InTables m b f ts r) (fun t ht out r inv ok => ?_) ran (by simp)
  split at ok
  · rename_i kind
    obtain ⟨rows,read,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    refine ⟨_,rfl,fun r hr => ?_⟩
    rcases Array.mem_append.mp hr with hr | hr
    · exact inv r hr
    · obtain ⟨link,own⟩ := readCrel_rows read r (List.mem_filter.mp (List.mem_toArray.mp hr)).1
      exact ⟨t,Array.mem_toList_iff.mp ht,link,.inr ⟨eq_of_beq kind,own⟩⟩
  obtain ⟨good,ok⟩ := need_ok ok
  obtain ⟨last,ran,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine ⟨last,rfl,?_⟩
  simp only [Bool.and_eq_true,beq_iff_eq] at good
  obtain ⟨⟨⟨kind,stride⟩,whole⟩,link⟩ := good
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at ran
  refine loop_keeps (I := fun out => ∀ r ∈ out, InTables m b f ts r) (fun i hi out r inv ok => ?_) ran inv
  have lt : i < t.size/m.relocation := by simpa [List.mem_range'_1,Std.Legacy.Range.size] using hi
  generalize code : (if (m == .sparc) = true then Sparc.canonical (m.format.info (m.format.address b (t.start+m.relocation*i+m.format.word))).2
        else (m.format.info (m.format.address b (t.start+m.relocation*i+m.format.word))).2) = kind_ at ok
  have done_ : ∀ {addend : Int}, (m.inPlace = false → m ≠ .sh → addend = m.format.signed (m.format.address b (t.start+m.relocation*i+2*m.format.word))) →
      ∀ {bad : Bool} {what : String}, (do
        require bad what
        if (kind_ != 0) = true then
          pure (ForInStep.yield (out.push ⟨m.format.address b (t.start+m.relocation*i),kind_,
            (m.format.info (m.format.address b (t.start+m.relocation*i+m.format.word))).1,addend,none,none⟩))
        else pure (ForInStep.yield out)) = Except.ok r → ∃ c, r = .yield c ∧ ∀ r ∈ c, InTables m b f ts r := by
    intro addend known bad what ok
    obtain ⟨_,ok⟩ := need_ok ok
    split at ok <;> cases ok
    · refine ⟨_,rfl,fun r hr => ?_⟩
      rcases Array.mem_push.mp hr with hr | rfl
      · exact inv r hr
      · exact ⟨t,Array.mem_toList_iff.mp ht,link,.inl ⟨kind,stride,whole,i,lt,rfl,rfl,fun no => by simp [← code,no],known,rfl,rfl⟩⟩
    · exact ⟨_,rfl,inv⟩
  split at ok
  · exact done_ (fun own _ => by simp [own]) ok
  · rename_i special
    have never : m.inPlace = false → m ≠ .sh → False := fun own no => special (by simp [own,no])
    split at ok
    · exact done_ (fun own no => (never own no).elim) ok
    · obtain ⟨_,ok⟩ := need_ok ok
      exact done_ (fun own no => (never own no).elim) ok

/-- Section `n` of the object has this contribution, with its own bytes. -/
structure InputSection (m : Machine) (b : ByteArray) (f : FileInfo) (s : Section) (c : Contribution) : Prop where
  index : c.index = s.index
  size : c.size = s.size
  kind : c.kind = s.kind
  data : c.alloc = true → s.kind ≠ 8 → c.data = b.extract s.start (s.start+s.size)
  relocs : ∀ r ∈ c.relocs, InTables m b f ((relocTables f).getD s.index #[]) r

theorem readSection_stored {m : Machine} {b : ByteArray} {f : FileInfo} {names s : Section} {c : Contribution}
    (ok : readSection m b f (relocTables f) names s = .ok c) : InputSection m b f s c := by
  unfold readSection at ok
  dsimp only at ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  split at ok
  · rename_i live
    obtain ⟨rs,rows,ok⟩ := CoreLink.bind_ok.mp ok
    obtain ⟨_,ok⟩ := need_ok ok
    cases ok
    exact ⟨rfl,rfl,rfl,fun _ solid => by simp [live,solid],readRelocs_rows rows⟩
  · rename_i dead
    obtain ⟨rs,rows,ok⟩ := CoreLink.bind_ok.mp ok
    cases rows
    obtain ⟨_,ok⟩ := need_ok ok
    cases ok
    refine ⟨rfl,rfl,rfl,fun alloc _ => absurd alloc ?_,by simp⟩
    simp only [Contribution.alloc,bne_iff_ne,ne_eq,Decidable.not_not]
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and,Nat.testBit_xor,Nat.zero_testBit]
    cases Nat.testBit s.flags k <;> cases Nat.testBit 2 k <;> rfl

/-- What reading an object establishes: its sections and symbols are those of the file, in the same order. -/
structure Reads (path : String) (b : ByteArray) (f : FileInfo) (o : ObjectFile) : Prop where
  path : o.path = path
  bytes : o.bytes = b
  info : o.machine.format.readInfo 1 o.machine.code b = .ok f
  machine : Machine.ofFile b = some o.machine
  sections : o.sections.size = f.sections.size ∧ ∀ (n : Nat) c, o.sections[n]? = some c → ∃ s, f.sections[n]? = some s ∧ InputSection o.machine b f s c
  symbols : o.symbols.size = f.symbols.size

theorem mapM_each {α β : Type} {f : α → Result β} {xs : Array α} {ys : Array β} (ok : xs.mapM f = .ok ys) :
    ys.size = xs.size ∧ ∀ (i : Nat) y, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ f x = .ok y := by
  have ok : xs.toList.mapM f = .ok ys.toList := by
    rw [← Array.toList_mapM,ok]; rfl
  simpa using list_each ok

theorem label_ok {path : String} {r : Result α} {a : α} (h : label path r = .ok a) : r = .ok a := by
  cases r <;> simp_all [label,Except.mapError]

theorem ObjectFile.read_reads {path : String} {b : ByteArray} {o : ObjectFile} (ok : ObjectFile.read path b = .ok o) :
    ∃ f, Reads path b f o := by
  have ok := label_ok ok
  cases read : decode b with
  | error => rw [read] at ok; cases ok
  | ok raw =>
  rw [read] at ok
  cases Except.ok.inj ok
  suffices h : ∃ f, Reads "" b f raw from
    let ⟨f,h⟩ := h; ⟨f,rfl,rfl,h.info,h.machine,h.sections,h.symbols⟩
  clear ok
  have ok := read
  unfold decode at ok
  dsimp only at ok
  split at ok
  case h_2 => cases ok
  rename_i m machine
  obtain ⟨f,info,ok⟩ := CoreLink.bind_ok.mp ok
  split at ok
  case h_2 => cases ok
  rename_i names _
  obtain ⟨sections,ss,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨symbols,ys,ok⟩ := CoreLink.bind_ok.mp ok
  have done_ : ∀ {α : Type} {x : Result α} {g : α → ObjectFile}, (∀ a, (g a).path = "" ∧ (g a).bytes = b ∧ (g a).machine = m ∧
      (g a).sections = sections ∧ (g a).symbols = symbols) → (x >>= fun a => pure (g a)) = .ok raw → ∃ f, Reads "" b f raw := by
    intro α x g shape ok
    obtain ⟨a,_,ok⟩ := CoreLink.bind_ok.mp ok
    cases ok
    obtain ⟨p,q,r,s,t⟩ := shape a
    refine ⟨f,p,q,by rw [r]; exact info,by rw [r]; exact machine,?_,by rw [t,(mapM_each ys).1]; simp⟩
    rw [r,s]
    obtain ⟨size,each⟩ := mapM_each ss
    exact ⟨size,fun n c hc => let ⟨s,hs,ok⟩ := each n c hc; ⟨s,hs,readSection_stored ok⟩⟩
  split at ok
  · obtain ⟨_,ok⟩ := need_ok ok
    exact done_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩) ok
  · exact done_ (fun _ => ⟨rfl,rfl,rfl,rfl,rfl⟩) ok

/-! ## Unwind records -/

/-- The relocations of each unwind record are some of its section. -/
theorem Frames.records_relocs {c : Contribution} {m : Machine} {rs : Array Record} (ok : records c m = .ok rs) :
    ∀ x ∈ rs, ∀ r ∈ x.relocs, r ∈ c.relocs := by
  unfold records at ok
  dsimp only at ok
  obtain ⟨s,ran,ok⟩ := CoreLink.bind_ok.mp ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,_,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine while_keeps (I := fun s : Array Record × Nat × Nat => ∀ x ∈ s.1, ∀ r ∈ x.relocs, r ∈ c.relocs)
    (fun s => c.data.size-s.2.1) (fun s r inv ok => ?_) ran (by simp)
  split at ok
  case isFalse => cases ok; exact .inl ⟨_,rfl,inv⟩
  rename_i more
  obtain ⟨_,ok⟩ := need_ok ok
  split at ok
  · cases ok
    exact .inr ⟨_,rfl,inv,by dsimp only; omega⟩
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨_,ok⟩ := need_ok ok
  obtain ⟨t,inner,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  refine .inr ⟨_,rfl,fun x hx => ?_,by dsimp only; omega⟩
  rcases Array.mem_push.mp hx with hx | rfl
  · exact inv x hx
  refine while_keeps (I := fun s : Nat × Array Reloc => ∀ r ∈ s.2, r ∈ c.relocs) (fun s => c.relocs.size-s.1) (fun s r inv ok => ?_) inner (by simp)
  split at ok
  case isFalse => cases ok; exact .inl ⟨_,rfl,inv⟩
  rename_i here
  simp only [Bool.and_eq_true,decide_eq_true_eq] at here
  obtain ⟨_,ok⟩ := need_ok ok
  cases ok
  refine .inr ⟨_,rfl,fun r hr => ?_,by dsimp only; omega⟩
  rcases Array.mem_push.mp hr with hr | rfl
  · exact inv r hr
  · rw [getElem!_pos c.relocs s.1 here.1]; exact Array.getElem_mem here.1

/-- The same relocation, at another place of the section. -/
def Reloc.Moved (r s : Reloc) : Prop := s = {r with offset := s.offset}

/-- Putting records together moves their relocations and changes nothing else. -/
theorem Frames.rebuild_relocs {c : Contribution} {rs : Array Record} {keep : Record → Bool} {m : Machine} :
    ∀ r ∈ (rebuild c rs keep m).relocs, ∃ x ∈ rs, ∃ s ∈ x.relocs, s.Moved r := by
  unfold rebuild
  simp only [Id.run_bind]
  rw [← Array.forIn_toList]
  refine pure_loop (I := fun s : ByteArray × Array Reloc × List (Nat × Nat) => ∀ r ∈ s.2.1, ∃ x ∈ rs, ∃ t ∈ x.relocs, t.Moved r)
    (fun x hx s inv => ?_) (by simp)
  have there := (Array.mem_filter.mp (Array.mem_toList_iff.mp hx)).1
  have next : ∀ r ∈ s.2.1 ++ x.relocs.map (fun y => {y with offset := y.offset-x.start+s.1.size}), ∃ x ∈ rs, ∃ t ∈ x.relocs, t.Moved r := by
    intro r hr
    rcases Array.mem_append.mp hr with hr | hr
    · exact inv r hr
    · obtain ⟨y,hy,rfl⟩ := Array.mem_map.mp hr
      exact ⟨x,there,y,hy,rfl⟩
  split <;> exact next

end SystemLink
