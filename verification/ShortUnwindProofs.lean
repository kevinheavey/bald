import ShortFrameProofs
import ShortConditions
import SystemLinkOriginInput

/-! The detailed description of a static program implies the short one. This part is about how an unwinder finds a record: in the list that the
startup code registers, and in the table for a search. -/
namespace Short
open SystemLink (View Key Place)
open SystemLink.Meaning
open Relr

variable {c : Case} {β : Nat} {x : Inputs} {l : Layout}

/-- Records follow each other in a file from one place to another, by their lengths. -/
inductive Chain (b : ByteArray) : Nat → List Nat → Nat → Prop where
  | nil {p : Nat} : Chain b p [] p
  | cons {p q : Nat} {us : List Nat} : num b p 4 ≠ 0 → Chain b (p+4+num b p 4) us q → Chain b p (p :: us) q

namespace Chain
variable {b : ByteArray}

theorem le {p q : Nat} {us : List Nat} (h : Chain b p us q) : p ≤ q := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => omega

theorem snoc {p q : Nat} {us : List Nat} (h : Chain b p us q) (some_ : num b q 4 ≠ 0) : Chain b p (us ++ [q]) (q+4+num b q 4) := by
  induction h with
  | nil => exact .cons some_ .nil
  | cons n _ ih => exact .cons n (ih some_)

/-- Two walks from one place go the same way. -/
theorem same {p q z : Nat} {us vs : List Nat} (h : Chain b p us q) (k : Chain b p vs z) (stop : num b z 4 = 0) : ∃ ws, vs = us ++ ws ∧ Chain b q ws z := by
  induction h generalizing vs with
  | nil => exact ⟨vs,rfl,k⟩
  | cons n _ ih =>
    cases k with
    | nil => exact absurd stop n
    | cons _ k =>
      obtain ⟨ws,rfl,rest⟩ := ih k
      exact ⟨ws,rfl,rest⟩

theorem inside {p q : Nat} {us : List Nat} (h : Chain b p us q) : ∀ u ∈ us, p ≤ u ∧ num b u 4 ≠ 0 ∧ u+4+num b u 4 ≤ q := by
  induction h with
  | nil => nofun
  | cons n k ih =>
    intro u mem
    have := k.le
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨Nat.le_refl _,n,this⟩
    · have := ih u mem; exact ⟨by omega,this.2⟩

end Chain

theorem walk_chain {b : ByteArray} : ∀ {fuel p z : Nat}, SystemLink.Unwind.walk .x86 b fuel p = some z → ∃ us, Chain b p us z ∧ num b z 4 = 0
  | 0, _, _, ok => by cases ok
  | fuel+1, p, z, ok => by
    unfold SystemLink.Unwind.walk at ok
    split at ok
    · cases ok
    · dsimp only at ok
      rw [show SystemLink.Machine.read .x86 b p 4 = num b p 4 from machine_read _ _ _] at ok
      split at ok
      · rename_i zero
        cases ok
        exact ⟨[],.nil,beq_iff_eq.mp zero⟩
      · rename_i some_
        obtain ⟨us,k,stop⟩ := walk_chain ok
        exact ⟨p :: us,.cons (by simpa using some_) k,stop⟩

/-- A `while` loop that gets nearer to its end, with what holds in between and what holds at its end. -/
theorem while_ends {β : Type} {l : Lean.Loop} {f : Unit → β → SystemLink.Result (ForInStep β)} {b c : β} {I Q : β → Prop} (left : β → Nat)
    (step : ∀ b r, I b → f () b = .ok r → (∃ c, r = .done c ∧ Q c) ∨ ∃ c, r = .yield c ∧ I c ∧ left c < left b)
    (ok : forIn l b f = .ok c) (start : I b) : Q c := by
  induction h : left b using Nat.strongRecOn generalizing b with
  | _ n ih =>
    change Lean.Loop.forIn l b f = _ at ok
    rw [Lean.Loop.forIn_eq_of_monadTail] at ok
    obtain ⟨r,first,ok⟩ := CoreLink.bind_ok.mp ok
    rcases step b r start first with ⟨d,rfl,done⟩ | ⟨d,rfl,inv,less⟩
    · cases ok; exact done
    · exact ih (left d) (h ▸ less) ok inv rfl

/-- What `Frames.index` finds: a row for each record of a function. -/
theorem index_spec {b : ByteArray} {off addr size : Nat} {out : Array SystemLink.Frames.Row} (ok : SystemLink.Frames.index b off addr size = .ok out) :
    ∃ us q, Chain b off us q ∧ (off+size < q+8 ∨ num b q 4 = 0) ∧
      (∀ u ∈ us, num b (u+4) 4 ≠ 0 → ∃ enc code ext, SystemLink.Frames.encoding b (u+4-num b (u+4) 4) = .ok enc ∧
        SystemLink.Frames.address b enc (u+8) (addr+(u+8-off)) = .ok code ∧ SystemLink.Frames.extent b enc (u+8) = .ok ext ∧ ⟨code,ext,addr+(u-off)⟩ ∈ out) ∧
      ∀ row ∈ out, ∃ u ∈ us, num b (u+4) 4 ≠ 0 ∧ row.record = addr+(u-off) := by
  unfold SystemLink.Frames.index at ok
  dsimp only at ok
  obtain ⟨s,loop,ok⟩ := CoreLink.bind_ok.mp ok
  cases ok
  let Known := fun (s : Array SystemLink.Frames.Row × Nat) (us : List Nat) => Chain b off us s.2 ∧
      (∀ u ∈ us, num b (u+4) 4 ≠ 0 → ∃ enc code ext, SystemLink.Frames.encoding b (u+4-num b (u+4) 4) = .ok enc ∧
        SystemLink.Frames.address b enc (u+8) (addr+(u+8-off)) = .ok code ∧ SystemLink.Frames.extent b enc (u+8) = .ok ext ∧ ⟨code,ext,addr+(u-off)⟩ ∈ s.1) ∧
      ∀ row ∈ s.1, ∃ u ∈ us, num b (u+4) 4 ≠ 0 ∧ row.record = addr+(u-off)
  have := while_ends (I := fun s => ∃ us, Known s us) (Q := fun s => ∃ us, Known s us ∧ (off+size < s.2+8 ∨ num b s.2 4 = 0)) (fun s => off+size-s.2) ?_ loop
    ⟨[],.nil,nofun,by simp⟩
  · obtain ⟨us,⟨k,a,z⟩,stop⟩ := this
    exact ⟨us,s.2,k,stop,a,z⟩
  intro ⟨out,p⟩ r ⟨us,k,rows,back⟩ body
  simp only [machine_read] at body
  dsimp only at k rows back
  split at body
  · rename_i room
    split at body
    · rename_i zero
      cases body
      exact .inl ⟨_,rfl,us,⟨k,rows,back⟩,.inr (beq_iff_eq.mp zero)⟩
    · rename_i some_
      have some_ : num b p 4 ≠ 0 := by simpa using some_
      right
      split at body
      · rename_i own
        obtain ⟨enc,e1,body⟩ := CoreLink.bind_ok.mp body
        obtain ⟨code,e2,body⟩ := CoreLink.bind_ok.mp body
        obtain ⟨ext,e3,body⟩ := CoreLink.bind_ok.mp body
        cases body
        refine ⟨_,rfl,⟨us ++ [p],k.snoc some_,fun u mem nz => ?_,fun row mem => ?_⟩,by dsimp only; omega⟩
        · rcases List.mem_append.mp mem with mem | mem
          · obtain ⟨enc',code',ext',f1,f2,f3,f4⟩ := rows u mem nz
            exact ⟨enc',code',ext',f1,f2,f3,Array.mem_push_of_mem _ f4⟩
          · obtain rfl := List.mem_singleton.mp mem
            exact ⟨enc,code,ext,e1,e2,e3,Array.mem_push_self⟩
        · rcases Array.mem_push.mp mem with mem | rfl
          · obtain ⟨u,mu,z⟩ := back row mem
            exact ⟨u,List.mem_append_left _ mu,z⟩
          · exact ⟨p,List.mem_append_right _ List.mem_cons_self,by simpa using own,rfl⟩
      · rename_i shared
        cases body
        refine ⟨_,rfl,⟨us ++ [p],k.snoc some_,fun u mem nz => ?_,fun row mem => ?_⟩,by dsimp only; omega⟩
        · rcases List.mem_append.mp mem with mem | mem
          · exact rows u mem nz
          · obtain rfl := List.mem_singleton.mp mem
            exact absurd nz (by simpa using shared)
        · obtain ⟨u,mu,z⟩ := back row mem
          exact ⟨u,List.mem_append_left _ mu,z⟩
  · rename_i full
    cases body
    exact .inl ⟨_,rfl,us,⟨k,rows,back⟩,.inl (by dsimp only; omega)⟩

/-! ## The list of records that a program registers -/

/-- What `Case.listing` says about the records from `start` on. `us` are their places in the file, where the list starts at `p` and ends at `z`. -/
structure Listed (c : Case) (start : Nat) (rows : Array SystemLink.Unwind.Row) (p z : Nat) (us : List Nat) : Prop where
  chain : Chain c.bytes p us z
  stop : num c.bytes z 4 = 0
  near : ∃ room, c.near start room = some p ∧ z+4 ≤ p+room
  found : ∀ u ∈ us, num c.bytes (u+4) 4 ≠ 0 → ∃ enc code ext, SystemLink.Frames.encoding c.bytes (u+4-num c.bytes (u+4) 4) = .ok enc ∧
    SystemLink.Frames.address c.bytes enc (u+8) (start+(u+8-p)) = .ok code ∧ SystemLink.Frames.extent c.bytes enc (u+8) = .ok ext ∧
    (ext ≠ 0 → (code,start+(u-p)) ∈ rows ∧ ∀ row ∈ rows, row = (code,start+(u-p)) ∨ row.1 < code ∨ code+ext ≤ row.1)
  back : ∀ row ∈ rows, ∃ u ∈ us, num c.bytes (u+4) 4 ≠ 0 ∧ row.2 = start+(u-p)

theorem listing_spec {start : Nat} {rows : Array SystemLink.Unwind.Row} (ok : c.listing start = some rows) : ∃ p z us, Listed c start rows p z us := by
  unfold Case.listing at ok
  dsimp only at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨room,_,p,near,z,walk,_,fits,out,read,_,apart,rfl⟩ := ok
  obtain ⟨us,chain,stop⟩ := walk_chain walk
  have read : SystemLink.Frames.index c.bytes p start room = .ok out := by
    cases e : SystemLink.Frames.index c.bytes p start room with
    | error => rw [e] at read; cases read
    | ok o => rw [e] at read; cases read; rfl
  obtain ⟨vs,q,chain',ends,found,back⟩ := index_spec read
  -- Both walks see the whole list.
  obtain ⟨ws,rfl,rest⟩ := chain'.same chain stop
  have none_ : ws = [] := by
    cases rest with
    | nil => rfl
    | cons n k =>
      have := k.le
      rcases ends with e | e
      · omega
      · exact absurd e n
  subst none_
  simp only [List.append_nil] at chain
  generalize sorted : (out.filter (·.size != 0)).toList.mergeSort (fun s t => decide (s.code ≤ t.code)) = rs at apart ⊢
  have mem : ∀ {row}, row ∈ rs ↔ row ∈ out ∧ row.size ≠ 0 := by
    intro row
    rw [← sorted,List.mem_mergeSort,Array.toList_filter,List.mem_filter,Array.mem_toList_iff,bne_iff_ne]
  have next : ∀ i, i+1 < rs.length → rs[i]!.code+rs[i]!.size ≤ rs[i+1]!.code := by
    intro i lt
    have := List.all_eq_true.mp apart i (List.mem_range.mpr (by simp only [List.size_toArray]; omega))
    simpa using this
  have before : ∀ n i, i+n+1 < rs.length → rs[i]!.code+rs[i]!.size ≤ rs[i+n+1]!.code := by
    intro n i
    induction n with
    | zero => exact next i
    | succ n ih =>
      intro lt
      have := ih (by omega)
      have := next (i+n+1) (by omega)
      rw [show i+(n+1)+1 = i+n+1+1 by omega]
      omega
  refine ⟨p,z,vs,chain,stop,⟨room,near,fits⟩,fun u mu nz => ?_,fun row mr => ?_⟩
  · obtain ⟨enc,code,ext,e1,e2,e3,mo⟩ := found u mu nz
    refine ⟨enc,code,ext,e1,e2,e3,fun some_ => ?_⟩
    have here := mem.mpr ⟨mo,some_⟩
    refine ⟨Array.mem_map.mpr ⟨_,List.mem_toArray.mpr here,rfl⟩,fun row mr => ?_⟩
    obtain ⟨row',mr',rfl⟩ := Array.mem_map.mp mr
    obtain ⟨i,hi,ei⟩ := List.getElem_of_mem here
    obtain ⟨j,hj,ej⟩ := List.getElem_of_mem (List.mem_toArray.mp mr')
    have vi : rs[i]! = ⟨code,ext,start+(u-p)⟩ := by rw [getElem!_pos rs i hi,ei]
    have vj : rs[j]! = row' := by rw [getElem!_pos rs j hj,ej]
    rcases Nat.lt_trichotomy i j with lt | rfl | lt
    · have := before (j-i-1) i (by omega)
      rw [show i+(j-i-1)+1 = j by omega,vi,vj] at this
      exact .inr (.inr this)
    · rw [vi] at vj; subst vj; exact .inl rfl
    · have := before (i-j-1) j (by omega)
      rw [show j+(i-j-1)+1 = i by omega,vi,vj] at this
      have some_ := (mem.mp (List.mem_toArray.mp mr')).2
      dsimp only at this ⊢
      exact .inr (.inl (by omega))
  · obtain ⟨row',mr',rfl⟩ := Array.mem_map.mp mr
    obtain ⟨u,mu,nz,e⟩ := back row' (mem.mp (List.mem_toArray.mp mr')).1
    exact ⟨u,mu,nz,e⟩

/-! ## The code of a record -/

/-- The record at an address is whole and has a header that is written as usual: the code is a distance of 4 or 8 bytes, and the
last byte of the header's data says so. Nothing changes them at startup. -/
structure Usual (c : Case) (r p n : Nat) : Prop where
  near : c.near r (8+2*n) = some p
  back : num c.bytes (p+4) 4 ≠ 0 ∧ num c.bytes (p+4) 4 ≤ p+4 ∧ num c.bytes (p+4) 4 ≤ r+4
  still : Still c.view r (8+2*n)
  low : less ((r+8 : Nat)+Case.signed n (num c.bytes (p+8) n)) 0 < 2^63
  header : ∃ size letters, let h := p+4-num c.bytes (p+4) 4
    c.near (r+4-num c.bytes (p+4) 4) size = some h ∧ Still c.view (r+4-num c.bytes (p+4) 4) size ∧
      letters < 8 ∧ (∀ i < letters, num c.bytes (h+9+i) 1 ≠ 0) ∧ num c.bytes (h+9+letters) 1 = 0 ∧ 14+letters+num c.bytes (h+13+letters) 1 ≤ size ∧
      let form := num c.bytes (h+13+letters+num c.bytes (h+13+letters) 1) 1
      SystemLink.Frames.encoding c.bytes h = .ok form ∧ (form = 0x1b ∧ n = 4 ∨ form = 0x1c ∧ n = 8)

/-- The code of the record at `p` in the file, which is at `r` in memory. -/
def codeAt (b : ByteArray) (r p n : Nat) : Nat × Nat := (less ((r+8 : Nat)+Case.signed n (num b (p+8) n)) 0,num b (p+8+n) n)

theorem Usual.width {r p n : Nat} (u : Usual c r p n) : n = 4 ∨ n = 8 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,h⟩ := u.header
  omega

theorem address_usual {b : ByteArray} {form n p a : Nat} (is : form = 0x1b ∧ n = 4 ∨ form = 0x1c ∧ n = 8) :
    SystemLink.Frames.address b form p a = .ok (less (a+Case.signed n (num b p n)) 0) := by
  have space : SystemLink.Machine.space .x86 = 2^64 := rfl
  unfold SystemLink.Frames.address
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have small : num b p 4 < 2^32 := by have := View.number_small b p 4; rwa [num_eq] at this
    simp only [show SystemLink.Frames.pointerSize .x86 27 = some 4 from rfl,machine_read]
    generalize num b p 4 = raw at small ⊢
    rw [space]
    dsimp only [pure,Except.pure]
    congr 1
    unfold less Case.signed
    simp
    split <;> split <;> omega
  · have small : num b p 8 < 2^64 := by have := View.number_small b p 8; rwa [num_eq] at this
    simp only [show SystemLink.Frames.pointerSize .x86 28 = some 8 from rfl,machine_read]
    generalize num b p 8 = raw at small ⊢
    rw [space]
    dsimp only [pure,Except.pure]
    congr 1
    unfold less Case.signed
    simp
    split <;> omega

theorem extent_usual {b : ByteArray} {form n p : Nat} (is : form = 0x1b ∧ n = 4 ∨ form = 0x1c ∧ n = 8) :
    SystemLink.Frames.extent b form p = .ok (num b (p+n) n) := by
  unfold SystemLink.Frames.extent
  rcases is with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · simp only [show SystemLink.Frames.pointerSize .x86 27 = some 4 from rfl,machine_read]; rfl
  · simp only [show SystemLink.Frames.pointerSize .x86 28 = some 8 from rfl,machine_read]; rfl

theorem number_part (h : Alone c β) {a n p d m : Nat} (near : c.near a n = some p) (still : Still c.view a n) (fits : d+m ≤ n) (some_ : 0 < m) :
    (image c β).memory.number (a+d) m = some (num c.bytes (p+d) m) := by
  refine h.number ?_ (Alone.still_part still fits)
  unfold Case.number
  rw [near_part near fits some_,Option.map_some,num_eq]

theorem Usual.code (h : Alone c β) {r p n : Nat} (u : Usual c r p n) : (image c β).memory.code r = some (codeAt c.bytes r p n) := by
  have width := u.width
  obtain ⟨size,letters,near,still,few,some_,zero,fits,_,form⟩ := u.header
  have byte_ : ∀ d, d+1 ≤ size → (image c β).memory.number (r+4-num c.bytes (p+4) 4+d) 1 = some (num c.bytes (p+4-num c.bytes (p+4) 4+d) 1) :=
    fun d le => number_part h near still le (by omega)
  have found : ((List.range 8).find? fun i => (image c β).memory.number (r+4-num c.bytes (p+4) 4+9+i) 1 == some 0) = some letters := by
    rw [List.find?_range_eq_some]
    refine ⟨?_,List.mem_range.mpr few,fun i lt => ?_⟩
    · rw [Nat.add_assoc _ 9,byte_ _ (by omega),← Nat.add_assoc,zero]; rfl
    · rw [Nat.add_assoc _ 9,byte_ _ (by omega),← Nat.add_assoc]
      simpa using some_ i lt
  unfold Memory.code
  rw [number_part h u.near u.still (d := 4) (m := 4) (by omega) (by omega)]
  simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def]
  rw [found]
  simp only [Option.bind_some]
  rw [Nat.add_assoc _ 13,byte_ _ (by omega),← Nat.add_assoc]
  simp only [Option.bind_some]
  have last : (image c β).memory.number (r+4-num c.bytes (p+4) 4+(13+letters)+num c.bytes (p+4-num c.bytes (p+4) 4+13+letters) 1) 1 =
      some (num c.bytes (p+4-num c.bytes (p+4) 4+13+letters+num c.bytes (p+4-num c.bytes (p+4) 4+13+letters) 1) 1) := by
    rw [Nat.add_assoc,byte_ _ (by omega)]
    rw [← Nat.add_assoc,← Nat.add_assoc]
  rw [last]
  simp only [Option.bind_some]
  have ended : ((image c β).memory.names (r+8) n 0).bind (fun a => ((image c β).memory.number (r+8+n) n).bind fun b => some (a,b)) = some (codeAt c.bytes r p n) := by
    rw [names_there (number_part h u.near u.still (d := 8) (m := n) (by omega) (by omega)) width,Nat.add_assoc r 8,
      number_part h u.near u.still (d := 8+n) (m := n) (by omega) (by omega),← Nat.add_assoc]
    rfl
  rcases form with ⟨e,rfl⟩ | ⟨e,rfl⟩ <;> rw [e] <;> exact ended

/-- Such a record moves with the program. -/
theorem Usual.within (h : Alone c β) {r p n : Nat} (u : Usual c r p n) : Within (image c β).memory r ∧ r < 2^63 := by
  refine ⟨⟨fun m at_ => ?_,fun d at_ => ?_⟩,?_⟩
  · rw [number_part h u.near u.still (d := 4) (m := 4) (by omega) (by omega)] at at_
    cases at_
    exact u.back.2.2
  · rw [u.code h] at at_
    cases at_
    exact u.low
  · obtain ⟨g,mem,_,high,_⟩ := offset_header h.reads u.near
    have := (h.loads.fits g mem).2.2.2.2
    have := (h.loads.fits g mem).2.1
    omega

theorem Usual.subject {r p n code : Nat} (u : Usual c r p n) (ok : c.subject r = some code) : code = (codeAt c.bytes r p n).1 := by
  obtain ⟨size,letters,near',_,_,_,_,fits,enc',form⟩ := u.header
  have width := u.width
  unfold Case.subject at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,guard_some] at ok
  obtain ⟨m,read,_,_,h,near,enc,e1,q,there,e2⟩ := ok
  cases near_number u.near (d := 4) (by omega) (by omega) read
  have := near_part (d := 0) near' (show 0+4 ≤ size by omega) (by omega)
  simp only [Nat.add_zero] at this
  cases this.symm.trans near
  rw [enc'] at e1
  cases e1
  cases (near_part u.near (d := 8) (m := 8) (by omega) (by omega)).symm.trans there
  rw [address_usual form] at e2
  exact (Option.some.inj e2).symm

/-! ## The registered list in memory -/

theorem chain_stream (h : Alone c β) {start p z n : Nat} (near : c.near start n = some p) (fits : z+4 ≤ p+n) (still : Still c.view start (z+4-p))
    (stop : num c.bytes z 4 = 0) {u : Nat} {us : List Nat} (k : Chain c.bytes u us z) (low : p ≤ u) :
    Stream (image c β).memory (start+(u-p)) (us.map fun u => start+(u-p)) := by
  have read : ∀ u, p ≤ u → u ≤ z → (image c β).memory.number (start+(u-p)) 4 = some (num c.bytes u 4) := by
    intro u low high
    have := number_part h (near_part (d := 0) near (show 0+(z+4-p) ≤ n by omega) (by omega)) still (d := u-p) (m := 4) (by omega) (by omega)
    rw [show p+0+(u-p) = u by omega] at this
    exact this
  induction k with
  | nil => exact (read _ low (Nat.le_refl _)).trans (congrArg some stop)
  | @cons u q us some_ k ih =>
    have := k.le
    refine ⟨rfl,_,read u low (by omega),some_,?_⟩
    have := ih fits still stop (by omega) read
    rwa [show start+(u+4+num c.bytes u 4-p) = start+(u-p)+4+num c.bytes u 4 by omega] at this

/-- An unwinder that walks through the registered list finds the record of a function, and no other one contains its code. -/
theorem listed_alone (h : Alone c β) {start p z : Nat} {rows : Array SystemLink.Unwind.Row} {us : List Nat} (k : Listed c start rows p z us)
    (still : Still c.view start (z+4-p)) (usual : ∀ u ∈ us, num c.bytes (u+4) 4 ≠ 0 → ∃ n, Usual c (start+(u-p)) u n) {row : SystemLink.Unwind.Row} (mem : row ∈ rows)
    {size : Nat} (alone : ∀ r ∈ rows, r.1 ≤ row.1 ∨ row.1+size ≤ r.1) :
    ∀ r ∈ us.map fun u => start+(u-p), r = row.2 ∨ (image c β).memory.number (r+4) 4 = some 0 ∨
      ∃ d ∈ (image c β).memory.code r, row.1+size ≤ d.1 ∨ d.1+d.2 ≤ row.1 ∨ d.2 = 0 := by
  intro r mr
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mr
  obtain ⟨room,near,fits⟩ := k.near
  have in_ := k.chain.inside u mu
  by_cases zero : num c.bytes (u+4) 4 = 0
  · right; left
    have := number_part h (near_part (d := 0) near (show 0+(z+4-p) ≤ room by omega) (by omega)) still (d := u+4-p) (m := 4) (by omega) (by omega)
    rw [show p+0+(u+4-p) = u+4 by omega,zero,show start+0+(u+4-p) = start+(u-p)+4 by omega] at this
    exact this
  · obtain ⟨n,us_⟩ := usual u mu zero
    obtain ⟨_,_,_,_,_,_,_,_,enc',form⟩ := us_.header
    obtain ⟨enc,code,ext,e1,e2,e3,found⟩ := k.found u mu zero
    rw [enc'] at e1
    cases e1
    rw [address_usual form] at e2
    rw [extent_usual form] at e3
    cases e2; cases e3
    have read := us_.code h
    unfold codeAt at read
    rw [show start+(u+8-p) = start+(u-p)+8 by omega] at found
    by_cases empty : num c.bytes (u+8+n) n = 0
    · exact .inr (.inr ⟨_,read,.inr (.inr empty)⟩)
    · obtain ⟨here,apart⟩ := found empty
      rcases apart row mem with same | less_ | more
      · left; rw [same]
      · rcases alone _ here with low | high
        · dsimp only at low; omega
        · exact .inr (.inr ⟨_,read,.inl high⟩)
      · exact .inr (.inr ⟨_,read,.inr (.inl more)⟩)

/-! ## The table for a search -/

/-- What `View.unwind` reads. -/
theorem table_spec (h : Alone c β) {a : Nat} {rows : Array SystemLink.Unwind.Row} (ok : c.view.unwind c.bytes = some (a,rows)) :
    ∃ g ∈ headers c.bytes, g.kind = 0x6474e550 ∧ ∃ p, c.near g.address g.stored = some p ∧ num c.bytes p 4 = 0x3b031b01 ∧ num c.bytes (p+8) 4 = rows.size ∧
      12+8*rows.size ≤ g.stored ∧ ∀ i < rows.size, rows[i]! =
        ((g.address+num c.bytes (p+12+8*i) 4+if num c.bytes (p+12+8*i) 4 < 2^31 then 0 else 2^64-2^32) % 2^64,
         (g.address+num c.bytes (p+16+8*i) 4+if num c.bytes (p+16+8*i) 4 < 2^31 then 0 else 2^64-2^32) % 2^64) := by
  unfold View.unwind at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,h.reads.machine] at ok
  obtain ⟨s,found,p,near,ok⟩ := ok
  split at ok
  · cases ok
  rename_i good
  obtain ⟨_,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
  have kind := List.find?_some found
  have mem := List.mem_of_find?_eq_some found
  rw [h.reads.segments,List.mem_map] at mem
  obtain ⟨g,mg,rfl⟩ := mem
  simp only [num_eq,machine_read,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,not_or,Decidable.not_not] at good
  refine ⟨g,mg,by simpa [Header.segment] using kind,p,near,good.1.2,?_,?_,fun i lt => ?_⟩
  · simp only [Array.size_map,Array.size_range,machine_read]
  · have := good.2
    simp only [Header.segment] at this
    simp only [Array.size_map,Array.size_range,machine_read]
    omega
  · rw [getElem!_pos _ i lt]
    rw [Array.getElem_map,Array.getElem_range]
    simp only [machine_read]
    rfl

theorem ascending {rows : Array SystemLink.Unwind.Row} (up : ((List.range (rows.size-1)).all fun i => decide (rows[i]!.1 < rows[i+1]!.1)) = true) :
    ∀ n i, i+n+1 < rows.size → rows[i]!.1 < rows[i+n+1]!.1 := by
  have next : ∀ i, i+1 < rows.size → rows[i]!.1 < rows[i+1]!.1 := fun i lt => by
    simpa using List.all_eq_true.mp up i (List.mem_range.mpr (by omega))
  intro n i
  induction n with
  | zero => exact next i
  | succ n ih =>
    intro lt
    exact Nat.lt_trans (ih (by omega)) (next (i+n+1) (by omega))

/-- The table in memory. -/
theorem table_indexed (h : Alone c β) {rows : Array SystemLink.Unwind.Row} {g : Header} {p : Nat} (near : c.near g.address g.stored = some p)
    (still : Still c.view g.address g.stored) (magic : num c.bytes p 4 = 0x3b031b01) (count : num c.bytes (p+8) 4 = rows.size) (fits : 12+8*rows.size ≤ g.stored)
    (each : ∀ i < rows.size, rows[i]! =
        ((g.address+num c.bytes (p+12+8*i) 4+if num c.bytes (p+12+8*i) 4 < 2^31 then 0 else 2^64-2^32) % 2^64,
         (g.address+num c.bytes (p+16+8*i) 4+if num c.bytes (p+16+8*i) 4 < 2^31 then 0 else 2^64-2^32) % 2^64))
    (up : ((List.range (rows.size-1)).all fun i => decide (rows[i]!.1 < rows[i+1]!.1)) = true)
    (code : ∀ row ∈ rows, ∃ n, (image c β).memory.code row.2 = some (row.1,n)) :
    Indexed (image c β).memory g.address (rows.toList.map (·.2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · have := number_part h near still (d := 0) (m := 4) (by omega) (by omega)
    rwa [Nat.add_zero,Nat.add_zero,magic] at this
  · rw [number_part h near still (d := 8) (m := 4) (by omega) (by omega),count,List.length_map,Array.length_toList]
  · rw [List.map_map,List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.length_map,Array.length_toList] at hi hj
    simp only [List.getElem_map,Function.comp_apply,Array.getElem_toList]
    obtain ⟨n,e⟩ := code _ (Array.getElem_mem hi)
    obtain ⟨m,f⟩ := code _ (Array.getElem_mem hj)
    refine ⟨_,e,_,f,?_⟩
    have := ascending up (j-i-1) i (by omega)
    rwa [show i+(j-i-1)+1 = j by omega,getElem!_pos rows i hi,getElem!_pos rows j hj] at this
  · intro r mr
    obtain ⟨r,i⟩ := r
    obtain ⟨lt,e⟩ := List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp mr)
    simp only [List.length_map,Array.length_toList] at lt
    simp only [List.getElem_map,Array.getElem_toList] at e
    obtain ⟨n,f⟩ := code _ (Array.getElem_mem lt)
    have row := each i lt
    rw [getElem!_pos rows i lt] at row
    have one := number_part h near still (d := 12+8*i) (m := 4) (by omega) (by omega)
    have two := number_part h near still (d := 16+8*i) (m := 4) (by omega) (by omega)
    dsimp only
    rw [← Nat.add_assoc,← Nat.add_assoc] at one two
    have first := congrArg Prod.fst row
    have second := congrArg Prod.snd row
    rw [← e]
    exact ⟨_,one,_,two,_,f,first,second⟩

/-- A search of the table finds the record of a function, and the next row starts behind it. -/
theorem table_alone {rows : Array SystemLink.Unwind.Row} (up : ((List.range (rows.size-1)).all fun i => decide (rows[i]!.1 < rows[i+1]!.1)) = true)
    (code : ∀ row ∈ rows, ∃ n, (image c β).memory.code row.2 = some (row.1,n)) {row : SystemLink.Unwind.Row} (mem : row ∈ rows) {size : Nat}
    (alone : ∀ r ∈ rows, r.1 ≤ row.1 ∨ row.1+size ≤ r.1) :
    ∀ r ∈ rows.toList.map (·.2), r = row.2 ∨ (image c β).memory.number (r+4) 4 = some 0 ∨
      ∃ d ∈ (image c β).memory.code r, row.1+size ≤ d.1 ∨ d.1 < row.1 := by
  intro r mr
  obtain ⟨r',mr',rfl⟩ := List.mem_map.mp mr
  rw [Array.mem_toList_iff] at mr'
  obtain ⟨n,e⟩ := code r' mr'
  rcases alone r' mr' with low | high
  · by_cases same : r'.1 = row.1
    · left
      obtain ⟨i,hi,ei⟩ := Array.getElem_of_mem mem
      obtain ⟨j,hj,ej⟩ := Array.getElem_of_mem mr'
      rcases Nat.lt_trichotomy i j with lt | rfl | lt
      · have := ascending up (j-i-1) i (by omega)
        rw [show i+(j-i-1)+1 = j by omega,getElem!_pos rows i hi,getElem!_pos rows j hj,ei,ej] at this
        omega
      · rw [← ei,← ej]
      · have := ascending up (i-j-1) j (by omega)
        rw [show j+(i-j-1)+1 = i by omega,getElem!_pos rows i hi,getElem!_pos rows j hj,ei,ej] at this
        omega
    · exact .inr (.inr ⟨_,e,.inr (by dsimp only; omega)⟩)
  · exact .inr (.inr ⟨_,e,.inl high⟩)

/-! ## The address of each record -/

/-- The rows by which an unwinder finds records: those of the table, if there is one, and those of a list. -/
inductive Lists (c : Case) : Array SystemLink.Unwind.Row → Prop where
  | none : Lists c #[]
  | table {a : Nat} {rows : Array SystemLink.Unwind.Row} : c.view.unwind c.bytes = some (a,rows) → Lists c rows
  | listed {start : Nat} {rows : Array SystemLink.Unwind.Row} : start ∈ c.lists → c.listing start = some rows → Lists c rows

/-- The detailed description finds record `r` of atom `i` from its code. -/
structure Seen (c : Case) (rows : Array SystemLink.Unwind.Row) (i : Nat) (r header : SystemLink.Frames.Record) (code size : Nat) : Prop where
  list : Lists c rows
  atom : i < c.program.atoms.size ∧ SystemLink.Frames.named c.program.atoms[i]!.data = true
  read : ∃ rs, recordsOf c i = some rs ∧ r ∈ rs ∧ header ∈ rs
  cie : r.cie = some header.start ∧ header.cie = none
  covers : For c i r header code size ∧ size ≠ 0
  hit : Hit c rows i r header code size

/-- The record of atom `i` that starts at an offset is at this address: a record for code, or the header of one. -/
inductive Shown (c : Case) (i : Nat) : Nat → Nat → Prop where
  | own {rows : Array SystemLink.Unwind.Row} {r header : SystemLink.Frames.Record} {code size : Nat} :
      Seen c rows i r header code size → Shown c i r.start (SystemLink.Unwind.lookup rows code).2
  | header {rows : Array SystemLink.Unwind.Row} {r header : SystemLink.Frames.Record} {code size n : Nat} :
      Seen c rows i r header code size → c.number ((SystemLink.Unwind.lookup rows code).2+4) 4 = some n →
      Shown c i header.start ((SystemLink.Unwind.lookup rows code).2+4-n)

/-- No record of the inputs is in the file twice. -/
def Once (c : Case) : Prop := ∀ i s a b, Shown c i s a → Shown c i s b → a = b

open Classical in
noncomputable def placeOf (c : Case) (i s : Nat) : Option Nat := if h : ∃ a, Shown c i s a then some h.choose else none

theorem placeOf_some (once : Once c) {i s a : Nat} (is : Shown c i s a) : placeOf c i s = some a := by
  unfold placeOf
  rw [dite_eq_left ⟨a,is⟩]
  exact congrArg some (once i s _ _ (Exists.choose_spec (⟨a,is⟩ : ∃ a, Shown c i s a)) is)

theorem placeOf_shown {i s a : Nat} (at_ : placeOf c i s = some a) : Shown c i s a := by
  unfold placeOf at at_
  split at at_
  · rename_i h
    cases at_
    exact h.choose_spec
  · cases at_

theorem good (once : Once c) {o : Object} {s i : Nat} {rs : Array SystemLink.Frames.Record} (read : recordsOf c i = some rs) (same : Alike o s (c.data i) rs) :
    ∀ r ∈ rs, ∀ a, placeOf c i r.start = some a → ∃ size p cs, Recorded c i r a size p cs ∧ match r.cie with
      | none => c.number (a+4) 4 = some 0
      | some s => ∃ n, c.number (a+4) 4 = some n ∧ n ≤ a+4 ∧ placeOf c i s = some (a+4-n) := by
  have one : ∀ r ∈ rs, ∀ r' ∈ rs, r.start = r'.start → r = r' := by
    intro r mr r' mr' e
    have := (same.long r mr).1
    have := (same.long r' mr').1
    rcases same.apart r mr r' mr' with e | e | e
    · exact e
    · omega
    · omega
  intro r mr a at_
  have is := placeOf_shown at_
  generalize e : r.start = s at is
  cases is with
  | @own rows r' header code size seen =>
    obtain ⟨rs',read',mr',mh⟩ := seen.read
    cases read.symm.trans read'
    cases one r mr r' mr' e
    obtain ⟨first,rec_⟩ := seen.hit.record
    obtain ⟨size,p,cs,rec_⟩ := recorded_spec rec_
    obtain ⟨n,num_,low,_⟩ := seen.hit.back
    refine ⟨size,p,cs,rec_,?_⟩
    rw [seen.cie.1]
    exact ⟨n,num_,low,placeOf_some once (.header seen num_)⟩
  | @header rows r' header code size n seen num_ =>
    obtain ⟨rs',read',mr',mh⟩ := seen.read
    cases read.symm.trans read'
    cases one r mr header mh e
    obtain ⟨n',num',low,zero,first,rec_⟩ := seen.hit.back
    cases num_.symm.trans num'
    obtain ⟨size,p,cs,rec_⟩ := recorded_spec rec_
    refine ⟨size,p,cs,rec_,?_⟩
    rw [seen.cie.2]
    exact zero

/-! ## An unwinder finds the records -/

/-- What the short description says about the code of a record, as the detailed one finds it. This is about how both read the inputs. -/
def Covered (x : Inputs) (l : Layout) (c : Case) : Prop :=
  ∀ q, q.1 < x.size → q.2 < x[q.1]!.sections.size → dropped x q.1 q.2 = false → ∀ f ∈ (x.at_ q).records x[q.1]!, ∀ code size,
    l.covers x q.1 q.2 f code size → size ≠ 0 → q ∈ l.kept ∧ ∃ i < c.program.atoms.size, c.program.atoms[i]!.file = q.1 ∧
      SystemLink.Frames.named c.program.atoms[i]!.data = true ∧ ∃ rs, recordsOf c i = some rs ∧ Laid x l c q i rs (placeOf c i) ∧
      ∃ r ∈ rs, Matches r f ∧ ∀ header ∈ rs, r.cie = some header.start → For c i r header code size

theorem unwinds (once : Once c) (covered : Covered x l c) {rows : Array SystemLink.Unwind.Row} {from_ : Nat} {records : List Nat} {sorted : Bool}
    (list : Lists c rows) (ok : c.frames rows from_ = true) (there : ∀ row ∈ rows, row.2 ∈ records)
    (others : ∀ row ∈ rows, ∀ size, (∀ r ∈ rows, r.1 ≤ row.1 ∨ row.1+size ≤ r.1) → ∀ r ∈ records, r = row.2 ∨ (image c β).memory.number (r+4) 4 = some 0 ∨
      ∃ d ∈ (image c β).memory.code r, row.1+size ≤ d.1 ∨ if sorted then d.1 < row.1 else d.1+d.2 ≤ row.1 ∨ d.2 = 0) :
    Unwinds x (image c β) l sorted from_ records := by
  intro q low hq hs alive f mf code size covers some_
  obtain ⟨kept,i,hi,file,named,rs,read,laid,r,mr,same,for_⟩ := covered q hq hs alive f mf code size covers some_
  obtain ⟨up,_,frames⟩ := frames_spec ok
  obtain ⟨rs',read',each⟩ := frames i hi named (by rw [file]; exact low)
  cases read.symm.trans read'
  obtain ⟨start,cie⟩ := Option.isSome_iff_exists.mp (same.2.2 ▸ covers.1)
  obtain ⟨header,mh,rfl,none_,found⟩ := each r mr start cie
  have for_ := for_ header mh cie
  have hit := found code size for_ some_
  have at_ := placeOf_some once (.own ⟨list,⟨hi,named⟩,⟨rs,read,mr,mh⟩,⟨cie,none_⟩,⟨for_,some_⟩,hit⟩)
  have long := (laid.alike.long r mr).1
  have mem : SystemLink.Unwind.lookup rows code ∈ rows := by
    unfold SystemLink.Unwind.lookup
    have lt := SystemLink.Unwind.search_lt code rows.size 0 rows.size (Nat.le_refl _) (Nat.pos_of_ne_zero hit.row.1)
    rw [getElem!_pos rows _ lt]
    exact Array.getElem_mem lt
  have weak : SystemLink.Unwind.sorted rows = true := by
    unfold SystemLink.Unwind.sorted
    refine List.all_eq_true.mpr fun j mj => ?_
    have := List.all_eq_true.mp up j mj
    simp only [decide_eq_true_eq] at this ⊢
    exact Nat.le_of_lt this
  have alone := SystemLink.Compare.alone_spec weak hit.row.2 hit.alone
  have place := laid.place r mr 0 (by omega)
  have omits := laid.omits r mr 0 (by omega)
  rw [at_,Option.getD_some,Nat.add_zero,Nat.add_zero] at place
  obtain ⟨_,rec_⟩ := hit.record
  obtain ⟨n,p,cs,rec_⟩ := recorded_spec rec_
  rw [at_,Option.any_some,rec_.length,Option.any_some,Nat.add_zero] at omits
  dsimp only
  rw [same.1,place]
  refine ⟨kept,by rw [omits]; simp only [Bool.not_eq_false',decide_eq_true_eq]; omega,there _ mem,?_⟩
  have := others _ mem size (by rw [hit.row.2]; exact alone)
  rwa [hit.row.2] at this

/-- Nothing at startup changes the unwind records and their table, and all records say where their code is in the same way. -/
structure Calm (c : Case) : Prop where
  list : ∀ start ∈ c.lists, ∀ rows p z us, Listed c start rows p z us → Still c.view start (z+4-p) ∧ ∀ u ∈ us, num c.bytes (u+4) 4 ≠ 0 → ∃ n, Usual c (start+(u-p)) u n
  table : ∀ a rows, c.view.unwind c.bytes = some (a,rows) → (∀ g ∈ headers c.bytes, g.kind = 0x6474e550 → Still c.view g.address g.stored) ∧
    ∀ row ∈ rows, ∃ p n, Usual c row.2 p n

theorem registered (h : Alone c β) (once : Once c) (covered : Covered x l c) (calm : Calm c) {start from_ : Nat}
    (mem : start ∈ c.lists) (ok : (c.listing start).any (c.frames · from_) = true) :
    ∃ records, Stream (running c β).memory (β+start) records ∧ Unwinds x (running c β) (l.shift β) false from_ records := by
  obtain ⟨rows,list,ok⟩ := any_some ok
  obtain ⟨p,z,us,k⟩ := listing_spec list
  obtain ⟨still,usual⟩ := calm.list _ mem _ _ _ _ k
  obtain ⟨room,near,fits⟩ := k.near
  have stream := chain_stream h near fits still k.stop k.chain (Nat.le_refl _)
  rw [Nat.sub_self,Nat.add_zero] at stream
  have found : Unwinds x (image c β) l false from_ (us.map fun u => start+(u-p)) :=
    unwinds once covered (.listed mem list) ok (fun row inside => by
      obtain ⟨u,mu,_,e⟩ := k.back row inside
      exact List.mem_map.mpr ⟨u,mu,e.symm⟩) fun row mem size alone => listed_alone h k still usual mem alone
  refine ⟨_,lift_stream stream,lift_unwinds h.small (fun r mr => ?_) found⟩
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mr
  by_cases zero : num c.bytes (u+4) 4 = 0
  · left
    have in_ := k.chain.inside u mu
    have := number_part h (near_part (d := 0) near (show 0+(z+4-p) ≤ room by omega) (by omega)) still (d := u+4-p) (m := 4) (by omega) (by omega)
    rw [show p+0+(u+4-p) = u+4 by omega,zero,show start+0+(u+4-p) = start+(u-p)+4 by omega] at this
    exact this
  · obtain ⟨n,usual⟩ := usual u mu zero
    exact .inr (usual.within h).1

theorem indexed (h : Alone c β) (once : Once c) (covered : Covered x l c) (calm : Calm c)
    (ok : (match c.view.unwind c.bytes with | some (_,rows) => c.frames rows | none => c.frames #[]) = true) :
    Unwinds x (running c β) (l.shift β) true 0 [] ∨ ∃ g ∈ (running c β).headers, g.kind = 0x6474e550 ∧ ∃ records, Indexed (running c β).memory g.address records ∧
      Unwinds x (running c β) (l.shift β) true 0 records := by
  cases table : c.view.unwind c.bytes with
  | none =>
    rw [table] at ok
    exact .inl (lift_unwinds (records := []) h.small (by simp) (unwinds (β := β) once covered .none ok (by simp) (by simp)))
  | some t =>
    obtain ⟨a,rows⟩ := t
    rw [table] at ok
    dsimp only at ok
    obtain ⟨still,each⟩ := calm.table a rows table
    obtain ⟨g,mg,kind,p,near,magic,count,fits,all⟩ := table_spec h table
    obtain ⟨up,subject,_⟩ := frames_spec ok
    have code : ∀ row ∈ rows, ∃ n, (image c β).memory.code row.2 = some (row.1,n) := by
      intro row mem
      obtain ⟨p,n,usual⟩ := each row mem
      exact ⟨_,by rw [usual.subject (subject row mem)]; exact usual.code h⟩
    have within : ∀ r ∈ rows.toList.map (·.2), Within (image c β).memory r ∧ r < 2^63 := by
      intro r mr
      obtain ⟨row,mem,rfl⟩ := List.mem_map.mp mr
      obtain ⟨_,_,usual⟩ := each row (Array.mem_toList_iff.mp mem)
      exact usual.within h
    refine .inr ⟨{g with address := β+g.address},?_,kind,_,
      lift_indexed h.small (fun r mr => (within r mr).1) (fun r mr => (within r mr).2) (table_indexed h near (still g mg kind) magic count fits all up code),
      lift_unwinds h.small (fun r mr => .inr (within r mr).1) (unwinds once covered (.table table) ok (fun row mem => List.mem_map.mpr ⟨row,Array.mem_toList_iff.mpr mem,rfl⟩)
        fun row mem size alone => table_alone up code mem alone)⟩
    show _ ∈ (image c β).headers.map _
    rw [image_headers]
    exact List.mem_map_of_mem (f := fun h : Header => {h with address := β+h.address}) mg

end Short
