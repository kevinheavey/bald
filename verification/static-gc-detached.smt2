; Reachability is unchanged inside a disconnected, unedited input.
; Use an arbitrary partition, including any number of mutually recursive
; local sections. Both images start from the least root-and-edge closure.
(set-logic UF)
(declare-sort S 0)
(declare-fun inside (S) Bool)
(declare-fun old_edge (S S) Bool)
(declare-fun new_edge (S S) Bool)
(declare-fun old_root (S) Bool)
(declare-fun new_root (S) Bool)
(declare-fun old_live (S) Bool)
(declare-fun new_live (S) Bool)
(declare-const x S)
(declare-const y S)
(assert (forall ((a S) (b S)) (=> (distinct (inside a) (inside b))
  (and (not (old_edge a b)) (not (new_edge a b))))))
(assert (forall ((a S) (b S)) (=> (and (inside a) (inside b)) (= (old_edge a b) (new_edge a b)))))
(assert (forall ((a S)) (=> (inside a) (= (old_root a) (new_root a)))))
(assert (forall ((a S)) (and (=> (old_root a) (old_live a)) (=> (new_root a) (new_live a)))))
(assert (forall ((a S) (b S)) (and (=> (and (old_live a) (old_edge a b)) (old_live b))
                                   (=> (and (new_live a) (new_edge a b)) (new_live b)))))
; Replace just the internal part of each candidate set with the other's.
(define-fun for_old ((s S)) Bool (ite (inside s) (new_live s) (old_live s)))
(define-fun for_new ((s S)) Bool (ite (inside s) (old_live s) (new_live s)))
(push)
(assert (or (and (old_root x) (not (for_old x)))
            (and (for_old x) (old_edge x y) (not (for_old y)))
            (and (new_root x) (not (for_new x)))
            (and (for_new x) (new_edge x y) (not (for_new y)))))
(check-sat)
(pop)
; Consequently each of these hybrids is a closed superset of the roots.
; Instantiate minimality (static-section-gc.smt2) on those two sets.
(assert (forall ((s S)) (and (=> (old_live s) (for_old s)) (=> (new_live s) (for_new s)))))
(assert (and (inside x) (distinct (old_live x) (new_live x))))
(check-sat)

; The archive scan may omit a direct owner with no requests and one private
; definition. Prior cache/state and the current archive payloads establish
; that no other input mentions its name, including members not yet selected.
; Compare the two scan states at an arbitrary command position. They agree
; on all names another input can observe.
(declare-sort Name 0)
(declare-const private Name)
(declare-const observed Name)
(declare-fun full_defined (Name) Bool)
(declare-fun scan_defined (Name) Bool)
(declare-fun full_pending (Name) Bool)
(declare-fun scan_pending (Name) Bool)
(declare-fun defines (Name) Bool)
(declare-fun asks (Name) Bool)
(assert (forall ((n Name)) (=> (distinct n private)
    (and (= (full_defined n) (scan_defined n)) (= (full_pending n) (scan_pending n))))))
(assert (not (asks private)))
(assert (not (defines private)))

; Every member has the same extraction trigger under the two populations.
(push)
(assert (distinct (exists ((n Name)) (and (defines n) (full_pending n)))
                  (exists ((n Name)) (and (defines n) (scan_pending n)))))
(check-sat)
(pop)

; An extracted member publishes definitions and then adds its outstanding
; requests. This preserves agreement on every observable name. Loading the
; omitted private owner only publishes that private name and adds no request.
(push)
(assert (distinct observed private))
(define-fun full_next_defined ((n Name)) Bool (or (full_defined n) (defines n)))
(define-fun scan_next_defined ((n Name)) Bool (or (scan_defined n) (defines n)))
(define-fun full_next_pending ((n Name)) Bool
    (and (not (full_next_defined n)) (or (full_pending n) (asks n))))
(define-fun scan_next_pending ((n Name)) Bool
    (and (not (scan_next_defined n)) (or (scan_pending n) (asks n))))
(assert (or (distinct (full_next_defined observed) (scan_next_defined observed))
            (distinct (full_next_pending observed) (scan_next_pending observed))))
(check-sat)
(pop)
