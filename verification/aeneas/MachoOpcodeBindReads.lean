import MachoOpcodeReads
import MachoOpcodeWeak

/-! The reference's reading of the opcodes that Bald writes for the pointers to bind. -/
open Aeneas Aeneas.Std Result bald_macho_dyld bald_macho_dyld.bald_macho_opcodes SharedTypes.bald_macho_opcodes LinkBytes MachoOpcodeWrite MachoOpcodeRebase MachoOpcodeBinds MachoOpcodeReads
open CoreLink (At single putUnsigned putSigned)
open MachoLink (View Pointer)
open MachoLink.Image (Cursor Binder Bindings Stream bindFrom byte uleb sleb string letters seek finished origin)
namespace MachoOpcodeBindReads
set_option linter.unusedSimpArgs false

theorem sleb_reads {b : ByteArray} {p stop : Nat} {n : Std.I64} (h : At b p (putSigned n.val))
    (room : p + (putSigned n.val).size ≤ stop) : sleb b stop p = .ok (n.val,p+(putSigned n.val).size) := by
  have := CoreLink.reads_signed 64 n.val (by have := n.hBounds; scalar_tac) b p h
  simp [sleb,CoreLink.Get.within,this,CoreLink.require,room]

theorem string_go {b : ByteArray} : ∀ (l : List Std.U8) (n p : Nat) (out : List UInt8), At b p (bytes l ++ single 0) → 0#u8 ∉ l →
    l.length < n → string.go b n p out = .ok (out.reverse ++ l.map raw,p+l.length+1)
  | [], n+1, p, out, h, _, _ => by
    have ⟨fit,is⟩ := get_reads h 0 (by simp)
    have zero : (bytes [] ++ single 0)[0]'(by simp) = 0 := by simp [bytes,single]; rfl
    rw [zero] at is
    simp only [Nat.add_zero] at fit is
    simp [string.go,fit,is]
  | c :: l, n+1, p, out, h, clean, room => by
    rw [bytes_cons,ByteArray.append_assoc] at h
    have ⟨fit,is⟩ := get_reads h.left 0 (by simp)
    have first : (single (raw c))[0]'(by simp) = raw c := by simp [single,List.getElem_toByteArray]
    rw [first] at is
    simp only [Nat.add_zero] at fit is
    have rest := h.right
    rw [CoreLink.size_single] at rest
    have clear : raw c ≠ 0 := fun e => clean (by
      have : c = 0#u8 := by
        apply UScalar.eq_of_val_eq
        have := congrArg UInt8.toNat e
        simpa [raw] using this
      simp [this])
    have go := string_go l n (p+1) (raw c :: out) rest (fun m => clean (List.mem_cons_of_mem _ m)) (by simpa using room)
    rw [string.go]
    simp only [fit,ite_true,is,beq_iff_eq,clear,ite_false,go,List.reverse_cons,List.append_assoc,List.map_cons,List.length_cons]
    simp [Nat.add_assoc,Nat.add_comm 1]

/-- The name that the reference makes of the bytes. -/
def spell (text : List Std.U8) : String := letters (text.map raw)

theorem string_reads {b : ByteArray} {p stop : Nat} {l : List Std.U8} (h : At b p (bytes l ++ single 0)) (clean : 0#u8 ∉ l)
    (room : p + (l.length+1) ≤ stop) : string b stop p = .ok (l.map raw,p+(l.length+1)) := by
  rw [string,string_go l _ p [] h clean (by omega)]; rfl

/-- What a stream names: pointers, and definitions of this image. -/
def join (a b : Bindings) : Bindings := (a.1 ++ b.1,a.2 ++ b.2)

theorem join_assoc (a b c : Bindings) : join (join a b) c = join a (join b c) := by simp [join]

/-- Reading `s` finds `l` and leaves the registers as `r'`. -/
def Finds (v : View) (k : Stream) (s : ByteArray) (r : Binder) (l : Bindings) (r' : Binder) : Prop :=
  ∀ b p start stop, At b p s → p + s.size ≤ stop → ∃ n ≤ s.size, ∀ fuel,
    bindFrom b v k start stop (fuel+n) p r = (bindFrom b v k start stop fuel (p+s.size) r').map (join l)

theorem Finds.trans {v k s t c d e l m} (h : Finds v k s c l d) (g : Finds v k t d m e) : Finds v k (s ++ t) c (join l m) e := by
  intro b p start stop at_ room
  rw [ByteArray.size_append] at room ⊢
  obtain ⟨i,i1,i2⟩ := h b p start stop at_.left (by omega)
  obtain ⟨j,j1,j2⟩ := g b _ start stop at_.right (by omega)
  refine ⟨j+i,by omega,fun fuel => ?_⟩
  rw [← Nat.add_assoc,i2,j2,Nat.add_assoc]
  cases bindFrom b v k start stop fuel (p+(s.size+t.size)) e <;> simp [Except.map,join_assoc]

theorem Finds.none {v k r} : Finds v k .empty r ([],[]) r := by
  intro b p start stop _ _
  refine ⟨0,Nat.le_refl _,fun fuel => ?_⟩
  simp only [ByteArray.size_empty,Nat.add_zero]
  cases bindFrom b v k start stop fuel p r <;> rfl

/-- An opcode without effect. -/
theorem kind_finds {v k r} : Finds v k (op 5 1) r ([],[]) r := by
  intro b p start stop at_ room
  rw [op_size] at room ⊢
  refine ⟨1,Nat.le_refl _,fun fuel => ?_⟩
  rw [bindFrom]
  simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_ (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceDiv,Nat.reduceMod,CoreLink.require,ite_true]
  cases bindFrom b v k start stop fuel (p+1) r <;> rfl

theorem place_finds {v : View} {k segment offset} {s} (r : Binder) (few : segment ≤ 15) (small : offset < 2 ^ 64)
    (is : v.segments[segment]? = some s) : Finds v k (place 7 segment offset) r ([],[]) { r with cursor := ⟨some s,offset⟩ } := by
  intro b p start stop at_ room
  rw [place,ByteArray.size_append,op_size] at room
  rw [place] at at_
  have num := at_.right
  rw [op_size] at num
  have operand := uleb_reads (stop := stop) num small (by omega)
  refine ⟨1,by simp [place],fun fuel => ?_⟩
  have pos : ¬ p ≥ stop := by omega
  have high : (16*7+segment)/16 = 7 := by omega
  have low : (16*7+segment)%16 = segment := by omega
  rw [bindFrom]
  simp only [pos,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go]
  rw [high]
  simp only [low,operand,go,fine,seek,is,place,ByteArray.size_append,op_size,← Nat.add_assoc]
  cases bindFrom b v k start stop fuel (p+1+(putUnsigned offset).size) { r with cursor := ⟨some s,offset⟩ } <;> rfl

theorem addend_finds {v k} (r : Binder) (n : Std.I64) : Finds v k (op 6 0 ++ putSigned n.val) r ([],[]) { r with addend := n.val } := by
  intro b p start stop at_ room
  rw [ByteArray.size_append,op_size] at room ⊢
  have num := at_.right
  rw [op_size] at num
  have operand := sleb_reads (stop := stop) num (by omega)
  refine ⟨1,by omega,fun fuel => ?_⟩
  rw [bindFrom]
  simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
    Nat.reduceDiv,operand,← Nat.add_assoc]
  cases bindFrom b v k start stop fuel (p+1+(putSigned n.val).size) { r with addend := n.val } <;> rfl

/-- Setting a name. Flag 1 allows it to be missing, and flag 8 says that this image defines it. -/
theorem symbol_finds {v k} (r : Binder) {text : List Std.U8} {flags : Nat} (clean : 0#u8 ∉ text)
    (known : flags = 0 ∨ flags = 1 ∨ flags = 8 ∧ k = .weak) : Finds v k (symbol text flags) r
      ([],if flags = 8 then [spell text] else []) { r with symbol := some (spell text,flags = 1) } := by
  intro b p start stop at_ room
  have size : (symbol text flags).size = 1 + (text.length + 1) := by simp [symbol]
  rw [size] at room ⊢
  have text_ := at_.right
  rw [op_size] at text_
  have operand := string_reads (stop := stop) text_ clean (by omega)
  refine ⟨1,by omega,fun fuel => ?_⟩
  rw [bindFrom]
  rcases known with rfl | rfl | ⟨rfl,rfl⟩ <;>
  · simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod,operand,← Nat.add_assoc,CoreLink.require]
    simp only [spell]
    generalize letters (text.map raw) = name_
    simp [go]
    generalize bindFrom _ _ _ _ _ _ _ _ = x
    cases x <;> rfl

/-- The library that an ordinal stands for. -/
def owner : Int → MachoLink.Origin
  | .ofNat 0 => .self
  | .ofNat (n+1) => .library n
  | .negSucc 0 => .main
  | .negSucc 1 => .flat
  | .negSucc _ => .weak

theorem origin_owner {n : Int} (h : -3 ≤ n) : origin n = .ok (owner n) := by
  match n with
  | .ofNat 0 => rfl
  | .ofNat (n+1) => rfl
  | .negSucc 0 => rfl
  | .negSucc 1 => rfl
  | .negSucc 2 => rfl
  | .negSucc (n+3) => omega

theorem library_finds {v k} (r : Binder) {n : Int} (plain : k ≠ .weak) (low : -3 ≤ n) (high : n < 2 ^ 64) :
    Finds v k (library n) r ([],[]) { r with origin := some (owner n) } := by
  intro b p start stop at_ room
  unfold library at at_ room ⊢
  by_cases up : 0 ≤ n
  · rw [ite_eq_left up] at at_ room ⊢
    rw [ByteArray.size_append,op_size] at room ⊢
    have num := at_.right
    rw [op_size] at num
    have operand := uleb_reads (stop := stop) num (by omega) (by omega)
    refine ⟨1,by omega,fun fuel => ?_⟩
    rw [bindFrom]
    simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_.left (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceDiv,operand,← Nat.add_assoc,CoreLink.require,plain,ne_eq,not_false_eq_true,decide_true,ite_true,
      show ((n.toNat : Nat) : Int) = n by omega,origin_owner low]
    generalize bindFrom _ _ _ _ _ _ _ _ = x
    cases x <;> rfl
  · rw [ite_eq_right up] at at_ room ⊢
    rw [op_size] at room ⊢
    refine ⟨1,Nat.le_refl _,fun fuel => ?_⟩
    have a : (16*3+(n+16).toNat)/16 = 3 := by omega
    have c : (16*3+(n+16).toNat)%16 = (n+16).toNat := by omega
    rw [bindFrom]
    simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_ (by omega) (by omega : p < stop),go]
    rw [a]
    simp only [c,CoreLink.require,plain,ne_eq,not_false_eq_true,decide_true,ite_true,show (n+16).toNat ≠ 0 by omega,
      show 13 ≤ (n+16).toNat by omega,or_true,go,ite_false,show (((n+16).toNat : Nat) : Int) - 16 = n by omega,origin_owner low]
    generalize bindFrom _ _ _ _ _ _ _ _ = x
    cases x <;> rfl

/-- One pointer, with its place and perhaps another addend. -/
theorem pointer_finds {v : View} {k} (r : Binder) {segment offset : Nat} {old new : Std.I64} {q : Pointer} (few : segment ≤ 15)
    (fits : Fits v segment offset) (small : offset + 8 ≤ 2 ^ 64) (was : r.addend = old.val)
    (is : ({ r with addend := new.val } : Binder).pointer k (address v segment offset) = .ok q) :
    ∃ c, Finds v k (pointer segment offset old.val new.val) r ([q],[]) { r with addend := new.val, cursor := c } := by
  obtain ⟨s,seg,fit⟩ := fits
  have first : Finds v k (if new.val = old.val then .empty else op 6 0 ++ putSigned new.val) r ([],[]) { r with addend := new.val } := by
    split
    · next e =>
      rw [e,← was]; exact Finds.none
    · exact addend_finds r new
  have less : offset < 2 ^ 64 := by omega
  have second := place_finds (k := k) { r with addend := new.val } few less seg
  have here : (Cursor.mk (some s) offset).address = .ok (address v segment offset) := by
    simp only [Cursor.address,CoreLink.require,fit,decide_true,ite_true,address,seg]; rfl
  have run : (Cursor.mk (some s) offset).run 1 0 = .ok ([address v segment offset],(Cursor.mk (some s) offset).move (8+0)) := by
    simp only [Cursor.run,CoreLink.require,show 1*8 ≤ s.region.size by omega,decide_true,ite_true,go,Cursor.run.go,here]
    rfl
  have third : Finds v k (op 9 0) { r with addend := new.val, cursor := ⟨some s,offset⟩ } ([q],[])
      { r with addend := new.val, cursor := (Cursor.mk (some s) offset).move (8+0) } := by
    intro b p start stop at_ room
    rw [op_size] at room ⊢
    refine ⟨1,Nat.le_refl _,fun fuel => ?_⟩
    have one : ({ r with addend := new.val, cursor := ⟨some s,offset⟩ } : Binder).pointer k (address v segment offset) = .ok q := is
    rw [bindFrom]
    simp only [show ¬ p ≥ stop by omega,ite_false,byte_reads at_ (by omega) (by omega : p < stop),go,Nat.reduceMul,Nat.reduceAdd,
      Nat.reduceDiv,run,List.mapM_cons,List.mapM_nil,one,fine]
    generalize bindFrom _ _ _ _ _ _ _ _ = x
    cases x <;> rfl
  exact ⟨_,by simpa [pointer,join] using first.trans (second.trans third)⟩

/-- What the reference should find for a pointer. -/
def wanted (v : View) (b : Bind) : Pointer :=
  { address := address v b.seg.val b.seg_off.val,
    word := .bind (owner b.dylib_ordinal.val) (spell b.name.val) b.addend.val b.weak }

/-- What the opcodes can say, and the image can hold. -/
structure Sound (v : View) (b : Bind) : Prop where
  few : b.seg.val ≤ 15
  known : -3 ≤ b.dylib_ordinal.val
  clean : 0#u8 ∉ b.name.val
  fits : Fits v b.seg.val b.seg_off.val
  small : b.seg_off.val + 8 ≤ 2 ^ 64

theorem binds_find {v : View} : ∀ (l : List Bind) (lib : Option Int) (old : Std.I64) (r : Binder), (∀ b ∈ l, Sound v b) →
    r.origin = lib.map owner → r.addend = old.val → ∃ r', Finds v .plain (binds l lib old.val) r (l.map (wanted v),[]) r'
  | [], _, _, r, _, _, _ => ⟨r,Finds.none⟩
  | b :: l, lib, old, r, ok, from_, was => by
    have h := ok b (List.mem_cons_self ..)
    have one : Finds v .plain (if lib = some b.dylib_ordinal.val then .empty else library b.dylib_ordinal.val) r ([],[])
        { r with origin := some (owner b.dylib_ordinal.val) } := by
      split
      · next e =>
        have : r = { r with origin := some (owner b.dylib_ordinal.val) } := by rw [e] at from_; rw [← show _ = some (owner _) from from_]
        rw [← this]; exact Finds.none
      · exact library_finds r (by simp) h.known (by have := b.dylib_ordinal.hBounds; scalar_tac)
    have two := symbol_finds (v := v) (k := .plain) { r with origin := some (owner b.dylib_ordinal.val) } (flags := if b.weak then 1 else 0)
      h.clean (by cases b.weak <;> simp)
    let named : Binder := { r with
      origin := some (owner b.dylib_ordinal.val)
      symbol := some (spell b.name.val,decide ((if b.weak then 1 else 0) = 1)) }
    obtain ⟨c,three⟩ := pointer_finds (v := v) (k := .plain) (new := b.addend) (old := old) (q := wanted v b) named
      h.few h.fits h.small was (by cases e : b.weak <;> simp [Binder.pointer,wanted,named,e,fine])
    obtain ⟨r',rest⟩ := binds_find l (some b.dylib_ordinal.val) b.addend { named with addend := b.addend.val, cursor := c }
      (fun b m => ok b (List.mem_cons_of_mem _ m)) rfl rfl
    refine ⟨r',?_⟩
    have all := one.trans (two.trans (three.trans rest))
    cases e : b.weak <;> simpa [binds,join,e] using all

/-- Nothing but padding follows the end. -/
theorem end_finds {b : ByteArray} {v : View} {k p n fuel start} (r : Binder) (eager : k ≠ .lazy) (h : At b p (op 0 0 ++ zeros n)) :
    bindFrom b v k start (p+1+n) (fuel+1) p r = .ok ([],[]) := by
  have rest := h.right
  rw [op_size] at rest
  rw [bindFrom]
  simp only [show ¬ p ≥ p+1+n by omega,ite_false,byte_reads h.left (by omega) (by omega : p < p+1+n),go,Nat.mul_zero,Nat.add_zero,
    Nat.zero_div,eager,padding rest]
  rfl

/-- A stream that ends, in its table. -/
theorem whole {b : ByteArray} {v : View} {t : MachoLink.Table} {k n body} {l : Bindings} {r : Binder} (eager : k ≠ .lazy)
    (reads : Finds v k body {} l r) (h : At b t.offset (body ++ op 0 0 ++ zeros n)) (size : t.size = (body ++ op 0 0).size + n) :
    MachoLink.Image.bindings b v k t = .ok l := by
  have room := h.bound
  rw [ByteArray.size_append,zeros_size,← size] at room
  rw [ByteArray.append_assoc] at h
  rw [ByteArray.size_append,op_size] at size
  obtain ⟨i,i1,i2⟩ := reads b t.offset t.offset (t.offset+t.size) h.left (by omega)
  unfold MachoLink.Image.bindings
  simp only [CoreLink.require,room,decide_true,ite_true,go]
  rw [show t.size+1 = (body.size+n-i)+1+1+i by omega,i2]
  have last := end_finds (v := v) (k := k) (start := t.offset) (fuel := body.size+n-i+1) r eager h.right
  rw [show t.offset+body.size+1+n = t.offset+t.size by omega] at last
  rw [last]
  simp [Except.map,join]

/-- The reference finds exactly the pointers that `put_binds` was given. -/
theorem binds_read {b : ByteArray} {v : View} {t : MachoLink.Table} {n : Nat} {l : List Bind} (ok : ∀ b ∈ l, Sound v b)
    (h : At b t.offset (MachoOpcodeBinds.stream l ++ zeros n)) (size : t.size = (MachoOpcodeBinds.stream l).size + n) :
    MachoLink.Image.bindings b v .plain t = .ok (l.map (wanted v),[]) := by
  obtain ⟨r,reads⟩ := binds_find l none 0#i64 {} ok rfl rfl
  have reads := kind_finds.trans reads
  have split : MachoOpcodeBinds.stream l = op 5 1 ++ binds l none (0#i64).val ++ op 0 0 := by
    rw [MachoOpcodeBinds.stream,ByteArray.append_assoc]; rfl
  rw [split] at h size
  simpa [join] using whole (by simp) reads h size

/-- What the reference should find for a pointer that all images share. -/
def shared (v : View) (b : WeakBind) : Pointer :=
  { address := address v b.seg.val b.seg_off.val, word := .bind .weak (spell b.name.val) b.addend.val false, stage := .shared }

/-- What the opcodes can say, and the image can hold. -/
structure Weak (v : View) (b : WeakBind) : Prop where
  few : b.seg.val ≤ 15
  clean : 0#u8 ∉ b.name.val
  fits : Fits v b.seg.val b.seg_off.val
  small : b.seg_off.val + 8 ≤ 2 ^ 64

open MachoOpcodeWeak (Text Step own written written_append naming steps before)

theorem own_find {v : View} : ∀ (l : List Text) (r : Binder), (∀ x ∈ l, 0#u8 ∉ x) → ∃ r' : Binder, r'.addend = r.addend ∧
    (l = [] → r' = r) ∧ Finds v .weak (written (own l)) r ([],l.map spell) r'
  | [], r, _ => ⟨r,rfl,fun _ => rfl,Finds.none⟩
  | x :: l, r, ok => by
    have one := symbol_finds (v := v) (k := .weak) (flags := 8) r (ok x (List.mem_cons_self ..)) (by simp)
    obtain ⟨r',was,_,rest⟩ := own_find (v := v) l { r with symbol := some (spell x,decide (8 = 1)) } fun y m => ok y (List.mem_cons_of_mem _ m)
    exact ⟨r',was,by simp,by simpa [join,MachoOpcodeWeak.bytes_own] using one.trans rest⟩

/-- A name that is still set has no more definitions before it. -/
def Settled (last : Option Text) (strong : List Text) (r : Binder) : Prop :=
  ∀ x, last = some x → r.symbol = some (spell x,false) ∧ ∀ y, strong.head? = some y → before y x = false

theorem steps_find {v : View} : ∀ (l : List WeakBind) (last : Option Text) (strong : List Text) (old : Std.I64) (r : Binder),
    (∀ b ∈ l, Weak v b) → (∀ x ∈ strong, 0#u8 ∉ x) → strong.Pairwise (fun x y => before y x = false) →
    Settled last strong r → r.addend = old.val →
    ∃ r', Finds v .weak (written (steps l last strong old.val)) r (l.map (shared v),strong.map spell) r'
  | [], _, strong, _, r, _, clean, _, _, _ => by
    obtain ⟨r',_,_,h⟩ := own_find strong r clean
    exact ⟨r',h⟩
  | b :: l, last, strong, old, r, ok, clean, sorted, settled, was => by
    have h := ok b (List.mem_cons_self ..)
    have tail (left : List Text) (r : Binder) (set : r.symbol = some (spell b.name.val,false)) (was : r.addend = old.val)
        (next : ∀ y, left.head? = some y → before y b.name.val = false) (clean : ∀ x ∈ left, 0#u8 ∉ x)
        (sorted : left.Pairwise (fun x y => before y x = false)) :
        ∃ r', Finds v .weak (written (.pointer b old.val :: steps l (some b.name.val) left b.addend.val)) r
          (shared v b :: l.map (shared v),left.map spell) r' := by
      obtain ⟨c,one⟩ := pointer_finds (v := v) (k := .weak) (new := b.addend) (old := old) (q := shared v b) r h.few h.fits h.small was
        (by simp [Binder.pointer,set,shared,fine])
      obtain ⟨r',rest⟩ := steps_find l (some b.name.val) left b.addend { r with addend := b.addend.val, cursor := c }
        (fun b m => ok b (List.mem_cons_of_mem _ m)) clean sorted
        (fun x e => by obtain rfl : b.name.val = x := by simpa using e
                       exact ⟨set,next⟩) rfl
      exact ⟨r',by simpa [join,written,Step.bytes] using one.trans rest⟩
    generalize e1 : strong.takeWhile (before · b.name.val) = early
    generalize e2 : strong.dropWhile (before · b.name.val) = left
    have all : early ++ left = strong := by rw [← e1,← e2]; exact List.takeWhile_append_dropWhile
    have clean1 : ∀ x ∈ early, 0#u8 ∉ x := fun x m => clean x (by rw [← all]; exact List.mem_append_left _ m)
    have clean2 : ∀ x ∈ left, 0#u8 ∉ x := fun x m => clean x (by rw [← all]; exact List.mem_append_right _ m)
    have sorted2 : left.Pairwise (fun x y => before y x = false) := by rw [← all] at sorted; exact (List.pairwise_append.mp sorted).2.1
    have next : ∀ y, left.head? = some y → before y b.name.val = false := by
      intro y m
      have := List.head?_dropWhile_not (before · b.name.val) strong
      rw [e2,m] at this
      simpa using this
    obtain ⟨r1,was1,stay,first⟩ := own_find (v := v) early r clean1
    simp only [steps,e1,e2]
    rw [written_append,written_append]
    unfold naming
    by_cases same : last = some b.name.val
    · have ⟨set,front⟩ := settled _ same
      have empty : early = [] := by
        rw [← e1]
        cases strong with
        | nil => rfl
        | cons x t => simp [front x rfl]
      obtain ⟨r',rest⟩ := tail left r set was next clean2 sorted2
      obtain rfl : left = strong := by simpa [empty] using all
      refine ⟨r',?_⟩
      simpa [empty,same,own,written] using rest
    · by_cases both : left.head? = some b.name.val
      · cases left with
        | nil => simp at both
        | cons x t =>
          obtain rfl : x = b.name.val := by simpa using both
          have two := symbol_finds (v := v) (k := .weak) (flags := 8) r1 h.clean (by simp)
          have ⟨front,sorted3⟩ := List.pairwise_cons.mp sorted2
          obtain ⟨r',rest⟩ := tail t { r1 with symbol := some (spell b.name.val,decide (8 = 1)) } rfl (was1.trans was)
            (fun y m => front y (List.mem_of_mem_head? m)) (fun x m => clean2 x (List.mem_cons_of_mem _ m)) sorted3
          refine ⟨r',?_⟩
          rw [← all]
          simpa [same,join,written,Step.bytes] using first.trans (two.trans rest)
      · have two := symbol_finds (v := v) (k := .weak) (flags := 0) r1 h.clean (by simp)
        obtain ⟨r',rest⟩ := tail left { r1 with symbol := some (spell b.name.val,decide (0 = 1)) } rfl (was1.trans was) next clean2 sorted2
        refine ⟨r',?_⟩
        rw [← all]
        simpa [same,both,join,written,Step.bytes] using first.trans (two.trans rest)

/-- The reference finds exactly the pointers and the definitions that `put_weak_binds` was given. -/
theorem weak_binds_read {b : ByteArray} {v : View} {t : MachoLink.Table} {n : Nat} {l : List WeakBind} {strong : List Text}
    (ok : ∀ b ∈ l, Weak v b) (clean : ∀ x ∈ strong, 0#u8 ∉ x) (sorted : strong.Pairwise fun x y => before y x = false)
    (h : At b t.offset (MachoOpcodeWeak.stream l strong ++ zeros n)) (size : t.size = (MachoOpcodeWeak.stream l strong).size + n) :
    MachoLink.Image.bindings b v .weak t = .ok (l.map (shared v),strong.map spell) := by
  obtain ⟨r,reads⟩ := steps_find l none strong 0#i64 {} ok clean sorted (by simp [Settled]) rfl
  have start : Finds v .weak (if l = [] then .empty else op 5 1) {} ([],[]) {} := by
    split
    · exact Finds.none
    · exact kind_finds
  have reads := start.trans reads
  have split : MachoOpcodeWeak.stream l strong = (if l = [] then .empty else op 5 1) ++ written (steps l none strong (0#i64).val) ++ op 0 0 := by
    rw [MachoOpcodeWeak.stream,ByteArray.append_assoc]; rfl
  rw [split] at h size
  simpa [join] using whole (by simp) reads h size

#print axioms binds_read
#print axioms weak_binds_read

end MachoOpcodeBindReads
