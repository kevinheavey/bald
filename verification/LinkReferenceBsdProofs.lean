import LinkReferenceBsdOrderProofs

/-! BSD archive extraction skips a name only when it is inline. Recover the
physical header chain, file slots and complete ranlib correspondence. -/
namespace LinkReference.Bsd
open LinkObjects Relr.Elf
set_option maxRecDepth 4096

def NameWidth (b : ByteArray) (pos width : Nat) :=
  (extended b pos ∧ Ar.decimal b (pos+3) 13 = .ok width ∧ 0 < width) ∨
  (¬extended b pos ∧ short b pos ∧ width = 0)

private theorem name_width {b pos width} (ok : nameWidth b pos = .ok width) :
    NameWidth b pos width := by
  unfold nameWidth at ok
  split at ok
  · rename_i ext
    obtain ⟨n,read,rest⟩ := bind_read ok
    obtain ⟨_,pos,eq⟩ := bind_read rest
    cases eq
    exact .inl ⟨ext,read,of_decide_eq_true (checked pos)⟩
  · rename_i ext
    obtain ⟨_,name,eq⟩ := bind_read ok
    cases eq
    exact .inr ⟨ext,checked name,rfl⟩

def Span (b : ByteArray) (pos : Nat) (h : Header) :=
  h.offset = pos ∧ pos+60 ≤ b.size ∧
    bytes b (pos+58) = 96 ∧ bytes b (pos+59) = 10 ∧
    ∃ width n, NameWidth b pos width ∧ Ar.decimal b (pos+48) 10 = .ok n ∧
      width < n ∧ pos+60+n ≤ b.size ∧
      h.data = b.extract (pos+60+width) (pos+60+n) ∧
      h.next = pos+60+n+n%2 ∧ h.next ≤ b.size ∧ (n%2 ≠ 0 → bytes b (pos+60+n) = 10)

theorem header_span {b pos h} (ok : header b pos = .ok h) : Span b pos h := by
  obtain ⟨_,head,rest⟩ := bind_read ok
  obtain ⟨width,name,rest⟩ := bind_read rest
  obtain ⟨n,size,rest⟩ := bind_read rest
  obtain ⟨_,extent,rest⟩ := bind_read rest
  obtain ⟨_,_,eq⟩ := bind_read rest
  cases eq
  have hd := checked head
  have span := checked extent
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at hd span
  refine ⟨rfl,hd.1.1,hd.1.2,hd.2,width,n,name_width name,size,
    span.1.1,span.1.2,rfl,rfl,?_,?_⟩
  · change pos+60+n+n%2 ≤ _
    omega
  exact fun odd => (span.2.resolve_left odd).2

inductive Chain (b : ByteArray) : Nat → List Header → Prop
  | done : Chain b b.size []
  | step {pos h hs} : Span b pos h → Chain b h.next hs → Chain b pos (h::hs)

theorem chain {b fuel pos hs} (ok : scan b fuel pos = .ok hs) : Chain b pos hs := by
  induction fuel generalizing pos hs with
  | zero =>
    rw [scan] at ok
    obtain ⟨_,last,eq⟩ := bind_read ok
    cases eq
    rw [eq_of_beq (checked last)]
    exact .done
  | succ fuel ih =>
    rw [scan] at ok
    split at ok
    · rename_i endPos
      cases ok
      rw [eq_of_beq endPos]
      exact .done
    obtain ⟨h,read,rest⟩ := bind_read ok
    obtain ⟨xs,tail,eq⟩ := bind_read rest
    cases eq
    exact .step (header_span read) (ih tail)

/-- Each ranlib row uses two little-endian words. The first locates
the next complete name and the second gives the member header offset. -/
inductive Rows (b : ByteArray) (w strings stop : Nat) :
    Nat → Nat → Nat → List Ar.Entry → Prop
  | done {pos} : Rows b w strings stop 0 pos stop []
  | step {n pos cursor name rest} :
      cursor < stop → strings + number b pos w = cursor →
      Relr.Elf.Objects.stringAt b cursor stop = .ok name → name ≠ [] →
      Rows b w strings stop n (pos+2*w) (cursor+name.length+1) rest →
      Rows b w strings stop (n+1) pos cursor (⟨number b (pos+w) w,key name⟩::rest)

private theorem pairs {b w strings stop n p cursor acc es}
    (ok : ranlib b w strings stop n p cursor acc = .ok es) :
    ∃ xs, es = acc.reverse ++ xs ∧ Rows b w strings stop n p cursor xs := by
  induction n generalizing p cursor acc with
  | zero =>
    rw [ranlib] at ok
    obtain ⟨_,endPos,eq⟩ := bind_read ok
    cases eq
    rw [eq_of_beq (checked endPos)]
    exact ⟨[],(List.append_nil _).symm,.done⟩
  | succ n ih =>
    rw [ranlib] at ok
    obtain ⟨_,start,rest⟩ := bind_read ok
    obtain ⟨name,raw,rest⟩ := bind_read rest
    obtain ⟨_,valid,more⟩ := bind_read rest
    obtain ⟨xs,eq,rows⟩ := ih more
    obtain ⟨bound,off⟩ := (Bool.and_eq_true ..).mp (checked start)
    refine ⟨_,?_,.step (of_decide_eq_true bound) (eq_of_beq off) raw ?_ rows⟩
    · simpa using eq
    simpa using checked valid

theorem raw_map {b wide es} (ok : readIndex b .physical wide = .ok es) :
    let w := if wide then 8 else 4
    let extent := number b 0 w
    let strings := 2*w+extent
    let stop := strings + number b (w+extent) w
    extent % (2*w) = 0 ∧ strings ≤ b.size ∧ stop ≤ b.size ∧
      Rows b w strings stop (extent/(2*w)) w strings es := by
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨_,sizes,rest⟩ := bind_read rest
  obtain ⟨_,bounds,read⟩ := bind_read rest
  obtain ⟨xs,eq,rows⟩ := pairs read
  change es = xs at eq
  subst es
  have lengths := checked sizes
  have limit := checked bounds
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at lengths limit
  exact ⟨lengths.1,lengths.2,limit.1.1,rows⟩

/-- The first physical header can be a ranlib record. A whole archive
is the only case in which this header may be an ELF member instead. -/
theorem directory_index {b whole d} (ok : directory b whole = .ok d) :
    (whole ∧ d.entries = none ∧ d.start = 8) ∨
    ∃ h es wide, Span b 8 h ∧ indexKind h.label = some (d.order,wide) ∧
      readIndex h.data d.order wide = .ok es ∧
      d.entries = some es ∧ d.start = h.next := by
  obtain ⟨_,_,rest⟩ := bind_read ok
  obtain ⟨h,read,rest⟩ := bind_read rest
  split at rest
  · rename_i kind
    obtain ⟨es,index,eq⟩ := bind_read rest
    cases eq
    exact .inr ⟨_,_,_,header_span read,kind,index,rfl,rfl⟩
  obtain ⟨_,forced,eq⟩ := bind_read rest
  cases eq
  exact .inl ⟨checked forced,rfl,rfl⟩

def Physical (b : ByteArray) (whole : Bool) (i : Nat) (data : ByteArray) :=
  ∃ d hs h, directory b whole = .ok d ∧ Chain b d.start hs ∧ hs[i]? = some h ∧ h.data = data

/-- The exact index includes providers in every dormant member. The
same list of physical slots is handed to the ELF decoder. -/
theorem table {b base whole mode decode hs ms}
    (ok : indexedMembers b base whole mode decode = .ok (hs,ms)) :
    ∃ d, directory b whole = .ok d ∧ Chain b d.start hs ∧
      hs.indexed.mapM (member decode mode base) = .ok ms ∧
      ((∃ es, d.entries = some es ∧ Matches es ms) ∨ (whole ∧ d.entries = none)) := by
  obtain ⟨d,head,rest⟩ := bind_read ok
  obtain ⟨hs,rows,rest⟩ := bind_read rest
  obtain ⟨ms,read,rest⟩ := bind_read rest
  obtain ⟨_,test,eq⟩ := bind_read rest
  simp only [pure,Except.pure,Except.ok.injEq,Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  refine ⟨d,head,chain rows,read,?_⟩
  rcases directory_index head with ⟨forced,no,_⟩|⟨_,es,_,_,_,_,index,_⟩
  · exact .inr ⟨forced,no⟩
  have same := checked test
  simp only [index,Option.all_some,decide_eq_true_eq] at same
  exact .inl ⟨es,index,providers same⟩

theorem indexed {b base whole mode decode files} (ok : members b base whole mode decode = .ok files) :
    ∃ d hs ms, directory b whole = .ok d ∧ Chain b d.start hs ∧
      hs.indexed.mapM (member decode mode base) = .ok ms ∧ files = hs.map Header.data ∧
      ((∃ es, d.entries = some es ∧ Matches es ms) ∨ (whole ∧ d.entries = none)) := by
  obtain ⟨⟨hs,ms⟩,read,last⟩ := bind_read ok
  cases last
  obtain ⟨d,head,layout,rows,index⟩ := table read
  exact ⟨d,hs,ms,head,layout,rows,rfl,index⟩

theorem occurrence {b base whole mode decode files i data}
    (read : members b base whole mode decode = .ok files) (slot : files[i]? = some data) :
    Physical b whole i data ∧ ∃ u, decode (base+i) data mode = .ok u := by
  obtain ⟨d,hs,_,head,layout,parsed,eq,_⟩ := indexed read
  rw [eq,List.getElem?_map] at slot
  obtain ⟨h,row,rfl⟩ := Option.map_eq_some_iff.mp slot
  obtain ⟨_,_,pass⟩ := read_all parsed (i,h) (List.mk_mem_indexed_iff_getElem?.mpr row)
  obtain ⟨u,ok,_⟩ := bind_read pass
  exact ⟨⟨d,hs,h,head,layout,row,rfl⟩,u,ok⟩

end LinkReference.Bsd
