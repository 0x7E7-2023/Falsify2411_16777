; Query 6b: the same with two independent column bonds in {2, 0} (mean 1).
; Asserts x in (0, 1) with Z(2,2) Z(2,0)^2 Z(0,0) <= Z(1,1)^4.
; unsat. Z(2,0) = Z(1,1) on this lattice, and after cancelling that
; positive factor the inequality is the one of query 6a.
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Real)
(assert
 (> x 0.0))
(assert
 (< x 1.0))
(assert
 (let ((?x4183 (* 2.0 (* (* (* x x) (* x x)) (* (* x x) (* x x))))))
(let ((?x4173 (+ (+ 2.0 (* 12.0 (* (* x x) (* x x)))) ?x4183)))
(let ((?x4158 (* ?x4173 ?x4173)))
(let ((?x4187 (+ (+ 4.0 (* 8.0 (* x x))) (* 4.0 (* (* x x) (* x x))))))
(let ((?x4165 (* x x)))
(let ((?x4198 (* ?x4165 x)))
(let ((?x4208 (* ?x4198 ?x4198)))
(let ((?x4202 (+ (+ (+ (+ 2.0 (* 2.0 (* ?x4165 ?x4165))) (* 8.0 ?x4208)) ?x4183) (* 2.0 (* ?x4208 ?x4208)))))
(<= (* (* ?x4202 ?x4158) ?x4187) (* ?x4158 ?x4158)))))))))))
(check-sat)
