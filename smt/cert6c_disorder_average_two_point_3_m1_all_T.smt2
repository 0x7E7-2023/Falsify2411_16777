; Query 6c: the same with J2 = 3 or -1 with probability 1/2 (mean 1).
; Asserts x in (0, 1) with Z(1,3) Z(1,-1) <= Z(1,1)^2.
; unsat. By symmetry Z(1,-1) = Z(1,1), so the content is Z(1,3) > Z(1,1).
(set-logic QF_NRA)
; benchmark generated from python API
(set-info :status unknown)
(declare-fun x () Real)
(assert
 (> x 0.0))
(assert
 (< x 1.0))
(assert
 (let ((?x4165 (* x x)))
(let ((?x4180 (* ?x4165 ?x4165)))
(let ((?x4210 (* ?x4180 ?x4180)))
(let ((?x4183 (* 2.0 ?x4210)))
(let ((?x4173 (+ (+ 2.0 (* 12.0 ?x4180)) ?x4183)))
(let ((?x4201 (* 2.0 (* (* (* ?x4165 x) (* ?x4165 x)) (* (* ?x4165 x) (* ?x4165 x))))))
(let ((?x4301 (+ (+ (+ (+ 2.0 (* 2.0 ?x4180)) (* 8.0 ?x4210)) ?x4201) (* 2.0 (* ?x4210 ?x4210)))))
(<= (* ?x4301 ?x4173) (* (* ?x4180 ?x4173) ?x4173))))))))))
(check-sat)
