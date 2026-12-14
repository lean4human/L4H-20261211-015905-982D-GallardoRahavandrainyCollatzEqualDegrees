import Target

open Polynomial
open scoped CharTwo

namespace Collatz32

abbrev BinaryPoly := (ZMod 2)[X]

private noncomputable def testA : BinaryPoly := X ^ 32 + X + 1
private noncomputable def testM : BinaryPoly := X ^ 2 + X + 1
private noncomputable def testOddPart (S : BinaryPoly) : BinaryPoly :=
  S /ₘ (X ^ S.rootMultiplicity 0 * (X - C 1) ^ S.rootMultiplicity 1)
private noncomputable def testStep (F : BinaryPoly) : BinaryPoly := testOddPart (1 + testM * F)
noncomputable def testSeq : ℕ → BinaryPoly := Nat.rec (testOddPart testA) (fun _ F => testStep F)

private theorem testA_root0 : testA.rootMultiplicity (0 : ZMod 2) = 0 := by
  apply rootMultiplicity_eq_zero
  norm_num [IsRoot, testA]

private theorem testA_root1 : testA.rootMultiplicity (1 : ZMod 2) = 0 := by
  apply rootMultiplicity_eq_zero
  norm_num [IsRoot, testA]

private theorem seq0 : testSeq 0 = testA := by
  simp [testSeq, testOddPart, testA_root0, testA_root1]

private theorem oddPart_factor (S Q : BinaryPoly) (a b : ℕ)
    (hS : S = X ^ a * (X - C 1) ^ b * Q)
    (hQ0 : Q.eval 0 ≠ 0) (hQ1 : Q.eval 1 ≠ 0) :
    testOddPart S = Q := by
  have hleft0 : (((X - C 1) ^ b * Q).eval 0) ≠ 0 := by
    simpa using hQ0
  have hleft1 : ((X ^ a * Q).eval 1) ≠ 0 := by
    simpa using hQ1
  have hne0 : (X - C 1) ^ b * Q ≠ 0 := by
    intro heq
    exact hleft0 (by rw [heq, eval_zero])
  have hne1 : X ^ a * Q ≠ 0 := by
    intro heq
    exact hleft1 (by rw [heq, eval_zero])
  have hroot0 : S.rootMultiplicity (0 : ZMod 2) = a := by
    rw [hS, show X ^ a * (X - C 1) ^ b * Q = ((X - C 1) ^ b * Q) * (X - C 0) ^ a by simp only [map_zero, sub_zero]; ring]
    rw [rootMultiplicity_mul_X_sub_C_pow hne0]
    have hnot : ¬IsRoot ((X - C 1) ^ b * Q) (0 : ZMod 2) := by
      simpa [IsRoot] using hleft0
    rw [rootMultiplicity_eq_zero hnot]
    simp
  have hroot1 : S.rootMultiplicity (1 : ZMod 2) = b := by
    rw [hS, show X ^ a * (X - C 1) ^ b * Q = (X ^ a * Q) * (X - C 1) ^ b by ring]
    rw [rootMultiplicity_mul_X_sub_C_pow hne1]
    have hnot : ¬IsRoot (X ^ a * Q) (1 : ZMod 2) := by
      simpa [IsRoot] using hleft1
    rw [rootMultiplicity_eq_zero hnot]
    simp
  unfold testOddPart
  rw [hroot0, hroot1, hS]
  exact mul_divByMonic_cancel_left Q ((monic_X.pow a).mul ((monic_X_sub_C (1 : ZMod 2)).pow b))

private noncomputable def poly1 : BinaryPoly :=
  X ^ 28 + X ^ 25 + X ^ 24 + X ^ 21 + X ^ 20 + X ^ 17 + X ^ 16 +
    X ^ 13 + X ^ 12 + X ^ 9 + X ^ 8 + X ^ 5 + X ^ 4 + X + 1

private theorem step0 : testStep testA = poly1 := by
  unfold testStep
  apply oddPart_factor (a := 3) (b := 3)
  · unfold testM testA poly1
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly1]
  · norm_num [poly1]

private theorem seq1 : testSeq 1 = poly1 := by
  change testStep (testOddPart testA) = poly1
  rw [show testOddPart testA = testA by simpa [testSeq] using seq0]
  exact step0

private noncomputable def poly2 : BinaryPoly :=
  X ^ 24 + X ^ 18 + X ^ 16 + X ^ 10 + X ^ 8 + X ^ 2 + 1

private noncomputable def poly3 : BinaryPoly :=
  X ^ 24 + X ^ 22 + X ^ 21 + X ^ 20 + X ^ 19 + X ^ 17 + X ^ 16 +
    X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 9 + X ^ 8 +
    X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X + 1

private noncomputable def poly4 : BinaryPoly := X ^ 16 + X ^ 4 + 1

private noncomputable def poly5 : BinaryPoly :=
  X ^ 16 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 +
    X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 3 + 1

private noncomputable def poly6 : BinaryPoly :=
  X ^ 16 + X ^ 12 + X ^ 10 + X ^ 8 + X ^ 6 + X ^ 2 + 1

private noncomputable def poly7 : BinaryPoly :=
  X ^ 16 + X ^ 14 + X ^ 13 + X ^ 11 + X ^ 10 + X ^ 7 + X ^ 6 +
    X ^ 4 + X ^ 3 + X + 1

private theorem step1 : testStep poly1 = poly2 := by
  unfold testStep
  apply oddPart_factor (a := 3) (b := 3)
  · unfold testM poly1 poly2
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly2]
  · norm_num [poly2]

private theorem step2 : testStep poly2 = poly3 := by
  unfold testStep
  apply oddPart_factor (a := 1) (b := 1)
  · unfold testM poly2 poly3
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly3]
  · norm_num [poly3]

private theorem step3 : testStep poly3 = poly4 := by
  unfold testStep
  apply oddPart_factor (a := 5) (b := 5)
  · unfold testM poly3 poly4
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly4]
  · norm_num [poly4]

private theorem step4 : testStep poly4 = poly5 := by
  unfold testStep
  apply oddPart_factor (a := 1) (b := 1)
  · unfold testM poly4 poly5
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly5]
  · norm_num [poly5]

private theorem step5 : testStep poly5 = poly6 := by
  unfold testStep
  apply oddPart_factor (a := 1) (b := 1)
  · unfold testM poly5 poly6
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly6]
  · norm_num [poly6]

private theorem step6 : testStep poly6 = poly7 := by
  unfold testStep
  apply oddPart_factor (a := 1) (b := 1)
  · unfold testM poly6 poly7
    simp only [map_one]
    ring_nf
    simp
  · norm_num [poly7]
  · norm_num [poly7]

private theorem step7 : testStep poly7 = 1 := by
  unfold testStep
  apply oddPart_factor (a := 9) (b := 9)
  · unfold testM poly7
    simp only [map_one]
    ring_nf
    simp
  · norm_num
  · norm_num

private theorem seq2 : testSeq 2 = poly2 := by
  change testStep (testSeq 1) = poly2
  rw [seq1]
  exact step1

private theorem seq3 : testSeq 3 = poly3 := by
  change testStep (testSeq 2) = poly3
  rw [seq2]
  exact step2

private theorem seq4 : testSeq 4 = poly4 := by
  change testStep (testSeq 3) = poly4
  rw [seq3]
  exact step3

private theorem seq5 : testSeq 5 = poly5 := by
  change testStep (testSeq 4) = poly5
  rw [seq4]
  exact step4

private theorem seq6 : testSeq 6 = poly6 := by
  change testStep (testSeq 5) = poly6
  rw [seq5]
  exact step5

private theorem seq7 : testSeq 7 = poly7 := by
  change testStep (testSeq 6) = poly7
  rw [seq6]
  exact step6

theorem seq8 : testSeq 8 = 1 := by
  change testStep (testSeq 7) = 1
  rw [seq7]
  exact step7

theorem degree0 : (testSeq 0).natDegree = 32 := by
  rw [seq0]
  unfold testA
  compute_degree; norm_num

theorem degree1 : (testSeq 1).natDegree = 28 := by
  rw [seq1]
  unfold poly1
  compute_degree <;> norm_num

theorem degree7 : (testSeq 7).natDegree = 16 := by
  rw [seq7]
  unfold poly7
  compute_degree <;> norm_num

theorem degree8 : (testSeq 8).natDegree = 0 := by
  rw [seq8]
  simp

end Collatz32
