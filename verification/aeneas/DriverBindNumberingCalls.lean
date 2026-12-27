import DriverBindNumbering

/-! Erase the write trace. Every successful observed call gives a call
of the translated number_names with the three unmodified ShardSymbols
methods, the same table and the same count. No row correspondence needed. -/
open Aeneas Aeneas.Std Result ControlFlow PartialLoop
open bald_resolve_shards (ShardSymbols)
open bald_resolve_names
namespace DriverBindNumbering

def methods : number.Symbols ShardSymbols where
  enter := ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter
  identity := ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.identity
  number := ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.number

private theorem preserve {X Y A B : Type} {body : X → Result (ControlFlow X Y)}
    {plain : A → Result (ControlFlow A B)} (before : X → A) (after : Y → B)
    (step : ∀ x r, body x = ok r → plain (before x) =
      ok (match r with | cont y => cont (before y) | done y => done (after y)))
    {x y} (run : loop body x = ok y) : loop plain (before x) = ok (after y) := by
  refine returns (fun a => loop plain (before x) = loop plain (before a))
    (fun b => loop plain (before x) = ok (after b)) ?_ rfl run
  intro a r ih next
  rw [ih]
  cases r with
  | cont v => exact LoopRounds.more (step a _ next)
  | done v => exact LoopRounds.last (step a _ next)

variable {N : Type} {num : number.Numbers N} {seed : ShardSymbols}
  {w w' : Walk} {t t' : N} {k n n' : Std.U32}

private theorem entered {f r}
    (h : (callbacks seed).enter w f = ok (r,w')) :
    methods.enter (view seed w) f = ok (r,view seed w') := by
  simp only [callbacks] at h
  obtain ⟨⟨z,v⟩,call,last⟩ := bound h
  simp only [uncurry,ok.injEq,Prod.mk.injEq] at last
  obtain ⟨rfl,rfl⟩ := last
  change ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter _ _ = _
  rw [call]
  unfold ShardSymbols.Insts.Bald_resolve_namesNumberSymbols.enter at call
  obtain ⟨_,_,call⟩ := bound call
  obtain ⟨_,_,call⟩ := bound call
  obtain ⟨_,_,call⟩ := bound call
  obtain ⟨_,_,call⟩ := bound call
  split at call
  · cases ok_injective call
    rfl
  · obtain ⟨⟨_,_⟩,_,call⟩ := bound call
    simp only [uncurry] at call
    obtain ⟨_,_,call⟩ := bound call
    obtain ⟨_,_,call⟩ := bound call
    obtain ⟨_,_,call⟩ := bound call
    obtain ⟨_,_,call⟩ := bound call
    obtain ⟨_,_,call⟩ := bound call
    obtain ⟨_,_,call⟩ := bound call
    cases ok_injective call
    rfl

private theorem assigned {a}
    (h : number.number_name (callbacks seed) num w t a k n = ok (w',t',n')) :
    number.number_name methods num (view seed w) t a k n = ok (view seed w',t',n') := by
  unfold number.number_name at *
  obtain ⟨o,id_,h⟩ := bound h
  simp only [callbacks] at id_
  split at id_
  · simp only [methods,id_,bind_ok]
    cases o with
    | none =>
      cases ok_injective h
      rfl
    | some pair =>
      obtain ⟨⟨l,u,m⟩,find,h⟩ := bound h
      simp only [uncurry] at h
      obtain ⟨_,write,last⟩ := bound h
      simp only [callbacks] at write
      obtain ⟨v,call,record⟩ := bound write
      cases ok_injective record
      cases ok_injective last
      rw [same_cursor call] at call
      simp only [find,bind_ok,uncurry,call]
      rfl
  · simp at id_

private theorem inner {it}
    (h : number.number_names_loop0_loop0 (callbacks seed) num it w t k n = ok (w',t',n')) :
    number.number_names_loop0_loop0 methods num it (view seed w) t k n = ok (view seed w',t',n') := by
  unfold number.number_names_loop0_loop0 at *
  refine preserve (fun x => (x.1,view seed x.2.1,x.2.2)) (fun y => (view seed y.1,y.2)) ?_ h
  rintro ⟨i,u,v,m⟩ r run
  simp only [number.number_names_loop0_loop0.body] at run ⊢
  obtain ⟨⟨o,j⟩,next,run⟩ := bound run
  simp only [next,bind_ok,uncurry]
  cases o with
  | none =>
    cases ok_injective run
    rfl
  | some a =>
    obtain ⟨⟨_,_,_⟩,call,last⟩ := bound run
    cases ok_injective last
    simp only [assigned call,bind_ok,uncurry]

theorem number_names {files}
    (h : number.number_names (callbacks seed) num w t files k = ok (n',w',t')) :
    number.number_names methods num (view seed w) t files k = ok (n',view seed w',t') := by
  unfold number.number_names number.number_names_loop0 at *
  refine preserve (fun x => (x.1,view seed x.2.1,x.2.2)) (fun y => (y.1,view seed y.2.1,y.2.2)) ?_ h
  rintro ⟨i,u,v,m⟩ r run
  simp only [number.number_names_loop0.body] at run ⊢
  obtain ⟨⟨o,j⟩,next,run⟩ := bound run
  simp only [next,bind_ok,uncurry]
  cases o with
  | none =>
    cases ok_injective run
    rfl
  | some f =>
    obtain ⟨⟨⟨_,_⟩,_⟩,visit,run⟩ := bound run
    simp only [uncurry] at run
    obtain ⟨⟨_,_,_⟩,call,last⟩ := bound run
    cases ok_injective last
    simp only [entered visit,inner call,bind_ok,uncurry]

theorem actual {H A : Type} (storage : H) (files : Slice A) (p : Phase1) (ahead : Nat → Bool)
    (keyless : p.keyed = none) {rows} (run : numbered 1 storage files p ahead = some rows) :
    rows.length = 16 ∧ ∀ s < 16, ∃ cap n t w,
      reserve p s = some cap ∧
      number.number_names methods shardNames (symbols p s (ahead s))
        (with_capacity_in cap storage) files.len 0#u32 =
        ok (n,view (symbols p s (ahead s)) w,t) ∧
      n.val ≤ 2^28 ∧ rows[s]? = some ((0#u32,n,t),w) := by
  obtain ⟨size,each⟩ := ordered storage files p ahead keyless run
  refine ⟨size,fun s hs => ?_⟩
  obtain ⟨cap,n,t,w,get,call,fit,pos⟩ := each s hs
  exact ⟨cap,n,t,w,get,number_names call,fit,pos⟩

#print axioms number_names
#print axioms actual
end DriverBindNumbering
