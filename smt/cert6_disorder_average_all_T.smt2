; Query 6a: replacing the random bond by its mean inside ln Z (p. 31-32, Eq. (40)).
; 2x2 torus, J1 = 1, J2 = 2 or 0 with probability 1/2 (mean 1), x = exp(-2/(k_B T)).
; Asserts x in (0, 1) with Z(1,2) Z(1,0) <= Z(1,1)^2.
; unsat: E[ln Z] > ln Z(mean) at every real temperature.
; The Lean theorem disorder_avg_gt_mean_bond covers every finite graph and every symmetric distribution.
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
(let ((?x4187 (+ (+ 4.0 (* 8.0 (* x x))) (* 4.0 (* (* x x) (* x x))))))
(let ((?x4165 (* x x)))
(let ((?x4198 (* ?x4165 x)))
(let ((?x4208 (* ?x4198 ?x4198)))
(let ((?x4202 (+ (+ (+ (+ 2.0 (* 2.0 (* ?x4165 ?x4165))) (* 8.0 ?x4208)) ?x4183) (* 2.0 (* ?x4208 ?x4208)))))
(<= (* ?x4202 ?x4187) (* ?x4173 ?x4173))))))))))
(check-sat)
