; Bridge the constructor and accessor contracts in regular_window_geometry.
; Mathematical integers model the results of successful checked arithmetic.
; max is arbitrary, so the implication is independent of usize width.
(set-logic QF_NIA)
(declare-const first Int)
(declare-const stride Int)
(declare-const count Int)
(declare-const width Int)
(declare-const len Int)
(declare-const max Int)
(declare-const i Int)
(define-fun start ((j Int)) Int (+ first (* j stride)))
(define-fun end ((j Int)) Int (+ (start j) width))
(assert (and (>= first 0) (> width 0) (>= stride width) (> count 0)
             (<= (end (- count 1)) len) (<= len max) (<= 0 i) (< i count)))
; Is there an index for which a local checked operation can overflow, a
; window extends past len, or a successor overlaps its predecessor?
(assert (not (and (<= 0 (* i stride)) (<= (* i stride) max)
                  (<= 0 (start i)) (<= (start i) max)
                  (<= 0 (end i)) (<= (end i) len)
                  (=> (< (+ i 1) count) (<= (end i) (start (+ i 1)))))))
(check-sat)
