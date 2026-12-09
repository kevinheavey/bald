; One trailing regular archive with a unique indexed provider per resolved
; strong name. Direct objects are eager. Each archive member is one Owner.
(set-logic UF)
(declare-sort Owner 0)
(declare-sort Name 0)
(declare-fun eager (Owner) Bool)
(declare-fun request (Owner Name) Bool)
(declare-fun provider (Name) Owner)
(declare-fun selected (Owner) Bool)
(declare-fun closed (Owner) Bool)
(declare-const member Owner)
(declare-const source Owner)
(declare-const name Name)
(declare-const x Owner)
(declare-const y Name)

; An arbitrary candidate containing every eager input and satisfying every
; demand from one of its owners. The fresh archive scan starts with eager
; inputs and adds only what an already selected input strongly requests.
(assert (forall ((a Owner)) (=> (eager a) (closed a))))
(assert (forall ((a Owner) (n Name)) (=> (and (closed a) (request a n)) (closed (provider n)))))
(push)
(assert (forall ((a Owner)) (= (selected a) (eager a))))
(assert (and (selected x) (not (closed x))))
(check-sat)
(pop)
; One extraction in a fresh left-to-right pass preserves minimality.
(push)
(assert (forall ((a Owner)) (=> (selected a) (closed a))))
(assert (and (selected source) (request source name) (= member (provider name))))
(assert (or (selected x) (= x member)))
(assert (not (closed x)))
(check-sat)
(pop)
; On the final pass the selected set stayed constant. Every unselected member
; was inspected once and had no outstanding request when inspected. Thus
; every requested provider is selected. Earlier passes that changed the set
; selected at least one previously absent member, so finite input terminates.
(push)
(assert (forall ((a Owner) (b Owner) (n Name))
  (=> (and (not (selected b)) (selected a) (= (provider n) b)) (not (request a n)))))
(assert (and (selected x) (request x y) (not (selected (provider y)))))
(check-sat)
(pop)
; static-section-gc.smt2 establishes the analogous least-closed result for
; the worklist instantiated with the source -> provider edges above. Two
; least closed sets must agree. Instantiate each minimality result with
; the other closed set.
(declare-fun fresh (Owner) Bool)
(declare-fun walked (Owner) Bool)
(push)
(assert (forall ((a Owner)) (=> (fresh a) (walked a))))
(assert (forall ((a Owner)) (=> (walked a) (fresh a))))
(assert (distinct (fresh x) (walked x)))
(check-sat)
(pop)
; Projection of the production Add/Retire/Keep delta on any single owner.
; An exact previous ledger is the base case. Implementing each requested
; change to the stored membership gives an exact ledger at the next edit,
; independently of the contents, order or length of earlier edit histories.
(declare-fun before (Owner) Bool)
(define-fun add ((a Owner)) Bool (and (not (before a)) (walked a)))
(define-fun retire ((a Owner)) Bool (and (before a) (not (walked a))))
(define-fun after ((a Owner)) Bool (or (add a) (and (before a) (not (retire a)))))
(assert (= (fresh x) (walked x)))
(assert (or (distinct (after x) (fresh x)) (and (retire x) (add x))))
(check-sat)
