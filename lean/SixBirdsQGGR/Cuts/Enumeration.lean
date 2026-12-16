import SixBirdsQGGR.Cuts.PartitionPolynomial

/-! Full assignment enumeration interface for T8.

The definitions and proofs live together in PartitionPolynomial: `vertexSetsEquiv`
identifies every compatible Boolean assignment with its vertex subset when A ⊆ T;
`assignment_count` counts every free coordinate; `coefficient_count` includes
every assignment and combines equal costs. This import exposes those declarations
without constructing a second assignment carrier or a second polynomial.

P269 qualified source preparation; this module is not yet compiled.
-/
