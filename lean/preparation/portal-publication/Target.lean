import Mathlib

open Polynomial

def wishpool_target_prop : Prop :=
  let M : (ZMod 2)[X] := X ^ 2 + X + 1
  let oddPart := fun S : (ZMod 2)[X] =>
    S /ₘ (X ^ S.rootMultiplicity 0 * (X - C 1) ^ S.rootMultiplicity 1)
  let step := fun F : (ZMod 2)[X] => oddPart (1 + M * F)
  ∀ n : ℕ, 4 ≤ n →
    let A : (ZMod 2)[X] := X ^ n + X + 1
    let oddSeq := fun k : ℕ =>
      Nat.rec (motive := fun _ => (ZMod 2)[X]) (oddPart A) (fun _ F => step F) k
    ∀ t : ℕ, 1 ≤ t → 2 ^ (t + 2) ≤ n →
      ∃ h : ℕ, oddSeq h = 1 ∧ (∀ i : ℕ, i < h → oddSeq i ≠ 1) ∧
        ∃ index : Fin (2 ^ t) → ℕ, StrictMono index ∧
          (t = 1 → ∀ j, index j = 2 + j.val) ∧
          (t = 2 → ∀ j, index j = 4 + j.val) ∧
          ∃ d : ℕ, ∀ j, index j ≤ h ∧ (oddSeq (index j)).natDegree = d
