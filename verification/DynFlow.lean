import IndexedList
import DynFlowMir
import DynEmitRuntime

/-! Normal x86-64 control for allocation decisions, TLS records and publication.
A target is represented by its linked GOT offset, resolved symbol/value, and
the flag byte at its global index. An At entry also carries the result of the
addends map lookup. The writer chooses the relocation requests. -/
namespace Relr.Dynamic.Flow
open Emit Store Elf Relr.Dynamic.Runtime

def external (e : Entry) := e.globalTarget && ((e.flags &&& 1) != 0)
def needsId (c : Cfg) := c.loader && (!c.lld || c.shared)

def one (x : Emit.Request) : Trace := ⟨[x],false⟩

def spec (c : Cfg) (e : Entry) : Trace :=
  let annotated := e.kind == .tpAt || e.kind == .dtpAt
  let add := if annotated then e.addend else 0
  if c.plt && e.kind != .desc then done
  else if annotated && !(e.addends && e.found) then missing
  else match e.kind with
  | .addr | .addrAt => done
  | .tp | .tpAt =>
    if external e then one (.tp c.got e.slot e.sym add)
    else if c.shared then one (.tpLocal c.got e.slot e.value c.base add) else done
  | .dtp | .dtpAt => if external e then one (.dtp c.got e.slot e.sym add) else done
  | .gd =>
    if external e then ⟨[.moduleId c.got e.slot e.sym,.moduleOff c.got e.slot e.sym],false⟩
    else if needsId c then one (.own c.got e.slot) else done
  | .ld => if needsId c then one (.ld c.got e.slot) else done
  | .desc =>
    if c.plt || !c.lazyDesc then
      if external e then one (.desc c.got e.slot e.sym)
      else one (.descLocal c.got e.slot e.value c.base)
    else done

theorem target (e : Entry) : CfgMir.symbol e = external e ∧ CfgMir.bound e = external e := by
  cases h : e.globalTarget <;> cases f : ((e.flags &&& 1) != 0) <;>
    simp only [CfgMir.symbol,CfgMir.bound,external,h,f] <;> decide

theorem modulePolicy (c : Cfg) : CfgMir.own c = (!c.lld || c.shared) := by
  cases h : c.shared <;> simp [CfgMir.own,h]

theorem onlyAddresses (fixed present empty : Bool) (mode : Nat) :
    CfgMir.indexed fixed present empty mode = (fixed && present && empty && decide (mode < 2)) := by
  match mode with
  | 0 | 1 | _+2 => cases fixed <;> cases present <;> simp [CfgMir.indexed]

set_option maxHeartbeats 500000 in
theorem selected (c : Cfg) (e : Entry) : CfgMir.slot c e = spec c e := by
  cases h : e.kind <;> cases hp : c.plt <;>
    simp [CfgMir.slot,spec,h,hp,(target e).1,modulePolicy,needsId,one,put,done]
  all_goals first | rfl | (repeat' first | split | rfl)
  all_goals simp_all

def append (a b : Trace) : Trace :=
  if a.failed then a else ⟨a.rows ++ b.rows,b.failed⟩

def loop (c : Cfg) : List Entry → Trace
  | [] => done
  | e :: es => append (CfgMir.slot c e) (loop c es)

def plan (c : Cfg) : List Entry → Trace
  | [] => done
  | e :: es =>
    let t := spec c e
    if t.failed then t else ⟨t.rows ++ (plan c es).rows,(plan c es).failed⟩

/-- All finite input lists, including the exact prefix retained on a missing target. -/
theorem stream (c : Cfg) (xs : List Entry) : loop c xs = plan c xs := by
  induction xs with
  | nil => rfl
  | cons e es ih => rw [loop,selected,ih]; rfl

theorem span_exact (word : Nat) (xs : List Entry) :
    CfgMir.span word xs = true ↔
    word = 8 ∧ xs ≠ [] ∧ ∀ i e, xs[i]? = some e →
      e.kind = .tp ∧ external e = true ∧ e.slot = ((xs.headD e).slot + i*8) % 2^64 := by
  have gate (q : Bool) : (if q then false else true) = true ↔ q = false := by cases q <;> decide
  by_cases good : word = 8
  · subst word
    unfold CfgMir.span
    rw [ite_eq_right (by decide),gate,← List.indexed_eq_zip_range]
    simp [List.all_eq_true,Prod.forall,List.mem_indexed_iff_getElem?,CfgMir.spanSlot,
      (target _).2]
  · simp [CfgMir.span,good]

def fastRows (c : Cfg) (xs : List Entry) : List Emit.Request :=
  xs.map fun e => .fast c.got e.slot e.sym

private theorem fast_same (c : Cfg) (xs : List Entry) (p : Nat)
    (data : c.plt = false)
    (eligible : ∀ e ∈ xs, e.kind = .tp ∧ external e = true)
    (fits : ∀ e ∈ xs, c.got + e.slot < 2^64) :
    (plan c xs).failed = false ∧
    Mir.stores p (fastRows c xs) = Mir.stores p (plan c xs).rows := by
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨k,ext⟩ := eligible e (by simp)
    obtain ⟨ok,stores⟩ := ih (p+24) (fun x hx => eligible x (by simp [hx]))
      (fun x hx => fits x (by simp [hx]))
    have head : spec c e = one (.tp c.got e.slot e.sym 0) := by simp [spec,data,k,ext]
    simp only [plan,head,one,Bool.false_eq_true,ite_false,ok,List.singleton_append]
    refine ⟨trivial,?_⟩
    change Mir.stores p (.fast c.got e.slot e.sym :: fastRows c es) = _
    rw [Mir.stores,Mir.stores,stores]
    simp [Mir.fields,Nat.mod_eq_of_lt (fits e (by simp))]

theorem fast_exact (c : Cfg) (word p : Nat) (xs : List Entry)
    (data : c.plt = false) (span : CfgMir.span word xs = true)
    (fits : ∀ e ∈ xs, c.got + e.slot < 2^64) :
    (loop c xs).failed = false ∧
    Mir.stores p (fastRows c xs) = Mir.stores p (loop c xs).rows := by
  rw [stream]
  apply fast_same _ _ _ data _ fits
  intro e h
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨k,t,_⟩ := ((span_exact ..).mp span).2.2 i e hi
  exact ⟨k,t⟩

theorem ipltPartition (sec empty sections inDyn standalone nobits : Bool) :
    CfgMir.iplt sec empty sections inDyn standalone nobits =
      (sec && !empty && sections && !inDyn && !standalone && !nobits) ∧
    CfgMir.dyn empty sections inDyn = (!empty && sections && inDyn) ∧
    !(CfgMir.iplt sec empty sections inDyn standalone nobits && CfgMir.dyn empty sections inDyn) = true := by
  cases sec <;> cases empty <;> cases sections <;> cases inDyn <;> cases standalone <;>
    cases nobits <;> decide

theorem markedSlot (ibt marked : Bool) (got i sym base : Nat) :
    expected (CfgMir.plt ibt marked got i sym base) =
      ⟨got + 24 + i*8,sym,7,if marked then base + (if ibt then 36 else 16) + i*16 else 0⟩ := by
  cases ibt <;> cases marked <;> rfl

theorem hookOrder (h : Hooks) : CfgMir.hooks h = (Mir.hooks h).map Prod.fst := by
  rcases h with ⟨a,b,c,d,e⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> rfl

def run (c : Cfg) (onlyAddr : Bool) (word p cap : Nat) (xs : List Entry) : Trace :=
  match CfgMir.route c onlyAddr word p cap xs with
  | .skip => done
  | .ordinary => loop c xs
  | .fast => ⟨fastRows c xs,false⟩
  | .sizeError | .offsetError | .boundsError => missing

theorem routing (c : Cfg) (onlyAddr : Bool) (word p cap : Nat) (xs : List Entry) :
    CfgMir.route c onlyAddr word p cap xs =
      if onlyAddr then .skip
      else if !c.plt && decide (64 ≤ xs.length) && CfgMir.span word xs then
        if 2^64 ≤ xs.length*24 then .sizeError
        else if 2^64 ≤ p + xs.length*24 then .offsetError
        else if cap < p + xs.length*24 then .boundsError else .fast
      else .ordinary := by
  cases onlyAddr <;> cases hp : c.plt <;> by_cases h : xs.length ≥ 64 <;>
    simp [CfgMir.route,hp,h,ge_iff_le]
  all_goals cases hs : CfgMir.span word xs <;> simp_all

theorem preflight (c : Cfg) (word p cap : Nat) (xs : List Entry)
    (data : c.plt = false) (large : 64 ≤ xs.length) (span : CfgMir.span word xs = true)
    (bad : 2^64 ≤ p + xs.length*24 ∨ cap < p + xs.length*24) :
    run c false word p cap xs = missing := by
  unfold run
  rw [routing]
  by_cases size : 2^64 ≤ xs.length*24
  · simp only [data,large,span,size,decide_eq_true (show True from trivial),Bool.not_false,Bool.and_self,ite_eq_left,
      Bool.false_eq_true,ite_false]
  by_cases offset : 2^64 ≤ p + xs.length*24
  · simp only [data,large,span,size,offset,decide_eq_true (show True from trivial),Bool.not_false,Bool.and_self,ite_eq_left,
      Bool.false_eq_true,ite_false]
  simp only [data,large,span,size,offset,bad.resolve_left offset,decide_eq_true (show True from trivial),Bool.not_false,
    Bool.and_self,ite_eq_left,Bool.false_eq_true,ite_false]

private theorem noTLS (c : Cfg) (xs : List Entry)
    (h : ∀ e ∈ xs, e.kind = .addr ∨ e.kind = .addrAt) :
    plan c xs = done := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have head : spec c e = done := by
      rcases h e (by simp) with k | k <;> simp [spec,k]
    rw [plan,head,ih (fun x hx => h x (by simp [hx]))]
    rfl

/-- On successful return, the actual path and the per-entry policy have
identical stores. The indexed-GOT optimization needs the table invariant
that indexed-only tables contain no TLS entries. -/
theorem refines (c : Cfg) (onlyAddr : Bool) (word p cap : Nat) (xs : List Entry)
    (indexed : onlyAddr = true → ∀ e ∈ xs, e.kind = .addr ∨ e.kind = .addrAt)
    (fits : ∀ e ∈ xs, c.got + e.slot < 2^64)
    (ok : (run c onlyAddr word p cap xs).failed = false) :
    (plan c xs).failed = false ∧
      ∀ q, Mir.stores q (run c onlyAddr word p cap xs).rows = Mir.stores q (plan c xs).rows := by
  unfold run at ok ⊢
  rw [routing] at ok ⊢
  by_cases h : onlyAddr = true
  · rw [ite_eq_left h,noTLS c xs (indexed h)]
    exact ⟨rfl,fun _ => rfl⟩
  rw [ite_eq_right h] at ok ⊢
  by_cases test : (!c.plt && decide (64 ≤ xs.length) && CfgMir.span word xs) = true
  · rw [ite_eq_left test] at ok ⊢
    by_cases size : 2^64 ≤ xs.length*24
    · rw [ite_eq_left size] at ok
      contradiction
    rw [ite_eq_right size] at ok ⊢
    by_cases offset : 2^64 ≤ p + xs.length*24
    · rw [ite_eq_left offset] at ok
      contradiction
    rw [ite_eq_right offset] at ok ⊢
    by_cases bounds : cap < p + xs.length*24
    · rw [ite_eq_left bounds] at ok
      contradiction
    rw [ite_eq_right bounds]
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at test
    have selectedFast (q : Nat) := fast_exact c word q xs test.1.1 test.2 fits
    simp only [stream] at selectedFast
    exact ⟨(selectedFast p).1,fun q => (selectedFast q).2⟩
  · simp only [ite_eq_right test,stream] at ok ⊢
    exact ⟨ok,fun _ => trivial⟩

/-- Start at the chosen Rust control path and finish at every lowered loader
action. The physical file equality allows surrounding disjoint writer jobs. -/
theorem publication {cfg : Config} {root : Mixed.Image} {files : List Mixed.Image}
    (g : Group cfg root files) (o : Mixed.Image) (member : o ∈ g.os)
    (t : Table) (first : Nat) (c : Cfg) (source : directoryTable o c.plt = .ok (some t))
    (onlyAddr : Bool) (word cap : Nat) (entries : List Entry)
    (indexed : onlyAddr = true → ∀ e ∈ entries, e.kind = .addr ∨ e.kind = .addrAt)
    (fits : ∀ e ∈ entries, c.got + e.slot < 2^64)
    (ok : (run c onlyAddr word (t.offset + 24*first) cap entries).failed = false)
    (extent : 24*(first+(plan c entries).rows.length) ≤ t.size)
    (f : File) (after : List Write)
    (apart : ∀ w ∈ after, w.offset + w.bytes.length ≤ (t.offset + 24*first) ∨
      (t.offset + 24*first) + 24*(plan c entries).rows.length ≤ w.offset)
    (written : read (bytes o.src.bytes) (t.offset + 24*first) (24*(plan c entries).rows.length) =
      read (queue f (Writer.stores (Mir.stores (t.offset + 24*first)
        (run c onlyAddr word (t.offset + 24*first) cap entries).rows) ++ after))
        (t.offset + 24*first) (24*(plan c entries).rows.length))
    (fit : ∀ x ∈ (plan c entries).rows, (expected x).valid) :
    ∃ (base : Nat) (cs : List Cell), cs ∈ g.batches ∧
      ∀ (i : Nat) x, (plan c entries).rows[i]? = some x → ∃ cell, cs[base+i]? = some cell ∧
      lower cfg g.os g.tlsRows.reduceOption o (requested x c.plt) = .ok cell.action ∧
      cell.site = o.src.bias + (expected x).site ∧
      ∀ h, read (g.mem h) cell.site cell.size = content (relocated (mapped g.os) g.batches.flatten)
        (if cfg.policy == .noCache then [] else h) cell := by
  have same := (refines c onlyAddr word _ cap entries indexed fits ok).2 (t.offset + 24*first)
  rw [same] at written
  exact emittedEffects g o member c.plt t source first _ extent f after apart written fit

theorem dispatch (sec nobits inputOnly importError tlsError : Bool) :
    CfgMir.dispatch sec nobits inputOnly importError tlsError =
      if !sec || nobits || inputOnly then []
      else if importError then [.imports,.fail]
      else if tlsError then [.imports,.tls,.fail]
      else [.imports,.tls] := by
  cases sec <;> cases nobits <;> cases inputOnly <;> cases importError <;> cases tlsError <;> rfl

theorem pltStart (sec nobits : Bool) (offset count : Nat) :
    CfgMir.pltStart sec nobits offset count =
      if nobits || !sec then none else some (offset + 24*count) := by
  rw [Nat.mul_comm 24]
  cases sec <;> cases nobits <;> rfl

theorem importPolicy (present addends auth atSlot found globalTarget member : Bool) :
    CfgMir.importAction present addends auth =
      (if present then .emit else if addends || auth then .skip else .error) ∧
    CfgMir.importAt atSlot found globalTarget member =
      (atSlot && found && globalTarget && member) := by
  constructor
  · cases present <;> cases addends <;> cases auth <;> rfl
  · cases atSlot <;> cases found <;> cases globalTarget <;> cases member <;> rfl

theorem indexChoice (id : Nat) (bias symbol : Option Nat) :
    CfgMir.dynamicIndex id bias symbol =
      if id = 4294967295 then some 0 else if id = 4294967294 then bias else symbol := by
  cases bias <;> cases symbol <;> simp [CfgMir.dynamicIndex] <;>
    (repeat' first | split | rfl | intro) <;> omega

theorem importFields (got slot site sym kind add : Nat) (small : kind < 2^32) :
    CfgMir.glob got slot sym add = [got+slot,sym*2^32+6,add] ∧
    CfgMir.symbolic site sym kind add = [site,sym*2^32+kind,add] := by
  unfold CfgMir.glob CfgMir.symbolic
  rw [Nat.shiftLeft_eq,Nat.mul_comm sym,← Nat.two_pow_add_eq_or_of_lt small,
    ← Nat.two_pow_add_eq_or_of_lt (show 6 < 2^32 by decide)]
  exact ⟨rfl,rfl⟩

def copyRows (ps : List Primary) (aliases : List (Alias ps)) : List Emit.Request :=
  ps.flatMap CfgMir.primary ++ aliases.flatMap (CfgMir.aliasRow ps)

private theorem filterMap {α : Type} (xs : List α) (accept : α → Bool) (f : α → Emit.Request) :
    xs.flatMap (fun x => if accept x then [f x] else []) = (xs.filter accept).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => unfold List.flatMap at ih; cases h : accept x <;> simp [List.flatMap,h,ih]

theorem copyOrder (ps : List Primary) (aliases : List (Alias ps)) :
    copyRows ps aliases =
      ((ps.filter fun p => !p.duplicate).map fun p => .copy p.address p.sym) ++
      ((aliases.filter Alias.copyRecord).map fun a => .copy (ps.get a.index).address a.sym) := by
  unfold copyRows
  rw [← (filterMap ps (fun p => !p.duplicate) (fun p => .copy p.address p.sym)),
    ← (filterMap aliases Alias.copyRecord (fun a => .copy (ps.get a.index).address a.sym))]
  rfl

/-- Offers to GotTable::add in allocation order. The indexed namespace stays
fixed throughout the pass. Lookup results (occupied/vacant) may be arbitrary. -/
def allocated (mode : Nat) (offers : List Offer) : List Entry :=
  (offers.filter fun o => CfgMir.insert mode o != .duplicate).map Offer.entry

def shortcut (fixed present : Bool) (mode : Nat) (offers : List Offer) : Bool :=
  let empty := offers.all fun o => CfgMir.insert mode o != .sparse
  CfgMir.indexed fixed present empty mode

theorem indexedSafe (fixed present : Bool) (mode : Nat) (offers : List Offer)
    (yes : shortcut fixed present mode offers = true) :
    ∀ e ∈ allocated mode offers, e.kind = .addr ∨ e.kind = .addrAt := by
  simp [shortcut,onlyAddresses,List.all_eq_true] at yes
  obtain ⟨⟨⟨_,_⟩,empty⟩,address⟩ := yes
  intro e he
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
  obtain ⟨present,added⟩ := List.mem_filter.mp ho
  have nonsparse := empty o present
  have dense : CfgMir.insert mode o = .dense := by
    cases h : CfgMir.insert mode o <;> simp [h] at nonsparse added ⊢
  have ne : mode ≠ 2 := by omega
  cases k : o.entry.kind <;> simp [CfgMir.insert,k,ne] at dense ⊢
  all_goals split at dense <;> contradiction

theorem allocatedRefines (c : Cfg) (fixed present : Bool) (mode : Nat) (offers : List Offer)
    (word p cap : Nat)
    (fits : ∀ e ∈ allocated mode offers, c.got + e.slot < 2^64)
    (ok : (run c (shortcut fixed present mode offers) word p cap (allocated mode offers)).failed = false) :
    (plan c (allocated mode offers)).failed = false ∧
      ∀ q, Mir.stores q (run c (shortcut fixed present mode offers) word p cap (allocated mode offers)).rows =
        Mir.stores q (plan c (allocated mode offers)).rows :=
  refines c _ _ _ _ _ (indexedSafe fixed present mode offers) fits ok

theorem valueSelection (globalTarget : Bool) (globalValue localValue : Nat) :
    CfgMir.value globalTarget globalValue localValue =
      if globalTarget then globalValue else localValue := by
  cases globalTarget <;> rfl

/-- Complete records copied before a slice bound or cursor assertion fails. -/
def copied (cap : Nat) : Nat → List Emit.Request → List Emit.Request
  | _, [] => []
  | p, x :: xs =>
    match CfgMir.nextOffset p cap with
    | none => []
    | some q => x :: copied cap q xs

theorem destination (cap p : Nat) (xs : List Emit.Request) (size : cap < 2^64) :
    copied cap p xs = xs.take ((cap-p)/24) := by
  induction xs generalizing p with
  | nil => simp [copied]
  | cons x xs ih =>
    by_cases space : p+24 ≤ cap
    · have width : (cap-p)/24 = (cap-(p+24))/24 + 1 := by omega
      have fits : ¬ 2^64 ≤ p+24 := by omega
      rw [copied,CfgMir.nextOffset,ite_eq_right fits,ite_eq_left space,width]
      simp [ih]
    · have width : (cap-p)/24 = 0 := by omega
      simp [copied,CfgMir.nextOffset,space,width]

theorem fullStores (cap p : Nat) (xs : List Emit.Request)
    (size : cap < 2^64) (room : p + 24*xs.length ≤ cap) :
    Mir.stores p (copied cap p xs) = Mir.stores p xs := by
  rw [destination cap p xs size,List.take_of_length_le (by omega)]

end Relr.Dynamic.Flow
