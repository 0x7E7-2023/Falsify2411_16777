; Query 5b: is there a circle through all five distinct zeros -1, r1, conj r1, r2, conj r2 of the model of query 5a?
; unsat: no, in the x = exp(-2K) plane.
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun a2 () Real)
(declare-fun a1 () Real)
(declare-fun b2 () Real)
(declare-fun b1 () Real)
(declare-fun R2 () Real)
(declare-fun y0 () Real)
(declare-fun x0 () Real)
(assert
 (= (+ a1 a2) 1.0))
(assert
 (= (+ b1 b2) 1.0))
(assert
 (= (- (* a1 a2) (* b1 b2)) 1.0))
(assert
 (= (+ (* a1 b2) (* a2 b1)) 0.0))
(assert
 (let ((?x3707 (+ (* (- (- 1.0) x0) (- (- 1.0) x0)) (* (- 0.0 y0) (- 0.0 y0)))))
 (= ?x3707 R2)))
(assert
 (let ((?x3747 (- a1 x0)))
 (let ((?x3797 (* ?x3747 ?x3747)))
 (= (+ ?x3797 (* (- b1 y0) (- b1 y0))) R2))))
(assert
 (let ((?x3747 (- a1 x0)))
 (let ((?x3797 (* ?x3747 ?x3747)))
 (= (+ ?x3797 (* (- (- b1) y0) (- (- b1) y0))) R2))))
(assert
 (let ((?x3676 (- a2 x0)))
 (let ((?x3705 (* ?x3676 ?x3676)))
 (= (+ ?x3705 (* (- b2 y0) (- b2 y0))) R2))))
(assert
 (let ((?x3676 (- a2 x0)))
(let ((?x3705 (* ?x3676 ?x3676)))
(= (+ ?x3705 (* (- (- b2) y0) (- (- b2) y0))) R2))))
(check-sat)
